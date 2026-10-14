#!/usr/bin/env python3
"""Run a desktop.run command and persist only its structured, sanitized result.

Raw stdout/stderr are captured in memory so command diagnostics can be reduced
to allowlisted Apple error domain/code pairs. They are never written or echoed.
The CLI's Observation.steps are the execution record; the top-level commands
list is retained only as an available-command inventory.
"""

from __future__ import annotations

import argparse
import json
import math
import os
import re
import signal
import subprocess
import sys
import tempfile
import time
from dataclasses import dataclass
from pathlib import Path
from typing import Any


_SAFE_STEP_FIELDS = (
    "name",
    "command",
    "started_at",
    "finished_at",
    "duration_ms",
    "timeout_seconds",
    "status",
    "exit_code",
    "failure_kind",
)
_SAFE_IDENTITY_FIELDS = (
    "bundle_identifier",
    "executable",
    "executable_mode",
    "executable_sha256",
    "debug_dylib_sha256",
    "app_zip_sha256",
    "tree_sha256",
)
_APPLE_ERROR_DOMAINS = frozenset(
    {
        "CoreSimulatorErrorDomain",
        "FBSOpenApplicationServiceErrorDomain",
        "IXErrorDomain",
        "IXUserPresentableErrorDomain",
        "LaunchServicesErrorDomain",
        "LSApplicationWorkspaceErrorDomain",
        "MIInstallerErrorDomain",
        "NSCocoaErrorDomain",
        "NSPOSIXErrorDomain",
        "SimulatorTrampolineErrorDomain",
    }
)
_APPLE_ERROR_PATTERN = re.compile(
    r"(?:Error\s+)?Domain\s*[=:]\s*([A-Za-z0-9_.-]+)"
    r"(?:\s*,?\s*|\s+)Code\s*[=:]\s*(-?\d{1,9})"
)
_SECRET_ASSIGNMENT = re.compile(
    r"(--?(?:cookie|token|password|passwd|secret|api[_-]?key|authorization|auth)\s*=\s*)([^\s,;]+)",
    re.IGNORECASE,
)
_SECRET_TEXT_ASSIGNMENT = re.compile(
    r"\b(cookie|token|password|passwd|secret|api[_-]?key|authorization|auth)\s*[:=]\s*([^\s,;]+)",
    re.IGNORECASE,
)
_SAFE_NAME = re.compile(r"\A[A-Za-z0-9_.-]{1,96}\Z")
_SAFE_HASH = re.compile(r"\A[0-9a-f]{64}\Z")
_MAX_OUTPUT_BYTES_PER_STREAM = 1_048_576
_DEFAULT_TIMEOUT_SECONDS = 300
_CHILD_TERMINATION_GRACE_SECONDS = 2
_STEP_COMMAND_KINDS = {
    "artifact_identity": "artifact_identity_preflight",
    "artifact_integrity": "artifact_integrity_check",
    "artifact_integrity_after_install": "artifact_integrity_check_after_install",
    "device": "device_preflight",
    "install": "install",
    "launch": "launch",
}


@dataclass(frozen=True)
class CommandCapture:
    stdout: str
    stderr: str
    returncode: int
    limits: dict[str, Any]
    timed_out: bool = False


def _safe_text(value: Any) -> str | None:
    if not isinstance(value, str) or len(value) > 4096:
        return None
    value = _SECRET_ASSIGNMENT.sub(r"\1<redacted>", value)
    return _SECRET_TEXT_ASSIGNMENT.sub(r"\1=<redacted>", value)


def _terminate_process_tree(process: subprocess.Popen[bytes]) -> None:
    """Stop the command and its children after a timeout or capture failure."""

    try:
        if os.name == "posix":
            os.killpg(process.pid, signal.SIGTERM)
        else:
            process.terminate()
    except ProcessLookupError:
        return

    try:
        process.wait(timeout=_CHILD_TERMINATION_GRACE_SECONDS)
    except subprocess.TimeoutExpired:
        pass

    # The direct child can exit on SIGTERM while one of its children ignores it
    # and keeps a captured pipe open. Kill the original process group as well.
    try:
        if os.name == "posix":
            os.killpg(process.pid, signal.SIGKILL)
        elif process.poll() is None:
            process.kill()
    except ProcessLookupError:
        pass
    if process.poll() is None:
        process.wait()


def _run_bounded(
    command: list[str],
    max_bytes_per_stream: int = _MAX_OUTPUT_BYTES_PER_STREAM,
    timeout_seconds: float = _DEFAULT_TIMEOUT_SECONDS,
    *,
    cwd: str | None = None,
    env: dict[str, str] | None = None,
) -> CommandCapture:
    """Run without a shell, with bounded output tails and a process-tree timeout."""

    if max_bytes_per_stream <= 0:
        raise ValueError("output capture limit must be positive")
    if not math.isfinite(timeout_seconds) or timeout_seconds <= 0:
        raise ValueError("command timeout must be positive")
    process = subprocess.Popen(
        command,
        cwd=cwd,
        env=env,
        stdout=subprocess.PIPE,
        stderr=subprocess.PIPE,
        bufsize=0,
        start_new_session=os.name == "posix",
    )
    if process.stdout is None or process.stderr is None:
        _terminate_process_tree(process)
        raise OSError("command pipes unavailable")

    import selectors

    buffers = {"stdout": bytearray(), "stderr": bytearray()}
    bytes_seen = {"stdout": 0, "stderr": 0}
    truncated = {"stdout": False, "stderr": False}
    timed_out = False
    deadline = time.monotonic() + timeout_seconds
    selector = selectors.DefaultSelector()
    streams = {process.stdout: "stdout", process.stderr: "stderr"}
    try:
        for stream, name in streams.items():
            selector.register(stream, selectors.EVENT_READ, name)

        while selector.get_map():
            remaining = deadline - time.monotonic()
            if remaining <= 0:
                if not timed_out:
                    timed_out = True
                    _terminate_process_tree(process)
                    deadline = time.monotonic() + _CHILD_TERMINATION_GRACE_SECONDS
                    remaining = _CHILD_TERMINATION_GRACE_SECONDS
                else:
                    for key in list(selector.get_map().values()):
                        selector.unregister(key.fileobj)
                    break

            events = selector.select(min(max(remaining, 0), 0.1))
            if not events and process.poll() is not None and remaining <= 0:
                # A process outside the command's process group may have inherited a
                # pipe. Close it after the bounded drain window instead of hanging.
                for key in list(selector.get_map().values()):
                    selector.unregister(key.fileobj)
                break

            for key, _ in events:
                name = key.data
                chunk = os.read(key.fileobj.fileno(), 65_536)
                if not chunk:
                    selector.unregister(key.fileobj)
                    continue
                bytes_seen[name] += len(chunk)
                buffer = buffers[name]
                if len(chunk) >= max_bytes_per_stream:
                    buffer[:] = chunk[-max_bytes_per_stream:]
                    truncated[name] = True
                    continue
                overflow = max(len(buffer) + len(chunk) - max_bytes_per_stream, 0)
                if overflow:
                    del buffer[:overflow]
                    truncated[name] = True
                buffer.extend(chunk)
    except BaseException:
        _terminate_process_tree(process)
        raise
    finally:
        selector.close()
        process.stdout.close()
        process.stderr.close()

    if process.poll() is None:
        _terminate_process_tree(process)
    returncode = process.wait()
    limits = {
        "max_bytes_per_stream": max_bytes_per_stream,
        "stdout_bytes_seen": bytes_seen["stdout"],
        "stdout_bytes_kept": len(buffers["stdout"]),
        "stdout_truncated": truncated["stdout"],
        "stderr_bytes_seen": bytes_seen["stderr"],
        "stderr_bytes_kept": len(buffers["stderr"]),
        "stderr_truncated": truncated["stderr"],
    }
    return CommandCapture(
        bytes(buffers["stdout"]).decode("utf-8", errors="replace"),
        bytes(buffers["stderr"]).decode("utf-8", errors="replace"),
        returncode,
        limits,
        timed_out,
    )


def _json_run_result(stdout: str, stderr: str) -> tuple[str, dict[str, Any] | None]:
    candidates: list[dict[str, Any]] = []
    for line in (stdout + "\n" + stderr).splitlines():
        stripped = line.strip()
        if not stripped.startswith("{"):
            continue
        try:
            value = json.loads(stripped)
        except json.JSONDecodeError:
            continue
        if isinstance(value, dict) and value.get("operation") == "run":
            candidates.append(value)
    if not candidates:
        return "missing_structured_result", None
    if len(candidates) != 1:
        return "ambiguous_structured_result", None
    return "unique", candidates[0]


def _safe_steps(result: dict[str, Any]) -> list[dict[str, Any]]:
    observation = result.get("observation")
    if not isinstance(observation, dict) or observation.get("operation") != "run":
        return []

    steps = observation.get("steps")
    if not isinstance(steps, list):
        return []

    safe_steps = []
    for step in steps:
        if not isinstance(step, dict):
            continue
        safe_step: dict[str, Any] = {}
        name = step.get("name")
        if isinstance(name, str) and name in _STEP_COMMAND_KINDS:
            safe_step["name"] = name
            safe_step["command_kind"] = _STEP_COMMAND_KINDS[name]
        status = step.get("status")
        if isinstance(status, str) and status in {
            "success",
            "failure",
            "blocked",
            "unsupported",
            "not_run",
        }:
            safe_step["status"] = status
        for key in ("started_at", "finished_at"):
            value = _safe_text(step.get(key))
            if value is not None:
                safe_step[key] = value
        for key in ("duration_ms", "timeout_seconds", "exit_code"):
            value = step.get(key)
            if isinstance(value, (int, float)) and not isinstance(value, bool):
                safe_step[key] = value
        failure_kind = step.get("failure_kind")
        if isinstance(failure_kind, str) and failure_kind in {
            "timeout",
            "artifact_hash",
            "artifact_integrity",
        }:
            safe_step["failure_kind"] = failure_kind
        safe_steps.append(safe_step)
    return safe_steps


def _failed_step(steps: list[dict[str, Any]]) -> str | None:
    for step in reversed(steps):
        status = step.get("status")
        exit_code = step.get("exit_code")
        if isinstance(status, str) and status in {
            "failure",
            "failed",
            "blocked",
            "unsupported",
            "timed_out",
        }:
            return step.get("name")
        if isinstance(exit_code, int) and not isinstance(exit_code, bool) and exit_code != 0:
            return step.get("name")
    return None


def _available_commands(result: dict[str, Any]) -> list[str]:
    commands = result.get("commands")
    if not isinstance(commands, list):
        return []
    return [
        command["name"]
        for command in commands
        if isinstance(command, dict)
        and isinstance(command.get("name"), str)
        and command["name"] in _STEP_COMMAND_KINDS
    ]


def _safe_artifact_ref(result: dict[str, Any]) -> dict[str, Any] | None:
    artifact = result.get("artifact_ref")
    if not isinstance(artifact, dict):
        return None

    safe: dict[str, Any] = {}
    for key in (
        "path",
        "install_path",
        "stage_root",
        "install_attempted",
        "identity_status",
        "stage_cleanup",
        "install_staging_mode",
        "install_integrity_status",
    ):
        if key in artifact:
            value = artifact[key]
            if key in {"path", "install_path", "stage_root"}:
                safe_value = _safe_text(value)
                if safe_value is not None:
                    safe[key] = safe_value
            elif key == "install_attempted" and isinstance(value, bool):
                safe[key] = value
            elif key == "identity_status" and isinstance(value, str) and value in {
                "pinned_at_plan",
                "staging_failed",
                "verified_before_install",
                "changed_before_install",
                "not_checked",
            }:
                safe[key] = value
            elif key == "stage_cleanup" and isinstance(value, str) and value in {
                "removed",
                "unverified",
                "failed",
                "not_created",
                "not_applicable",
            }:
                safe[key] = value
            elif key == "install_staging_mode" and isinstance(value, str) and value in {
                "readonly",
                "product-compatible",
            }:
                safe[key] = value
            elif key == "install_integrity_status" and isinstance(value, str) and value in {
                "not_checked",
                "verified_after_install",
                "changed_during_install",
            }:
                safe[key] = value

    for key in ("selected_identity", "expected_install_identity", "staged_identity", "install_identity"):
        identity = artifact.get(key)
        if isinstance(identity, dict):
            safe_identity = {}
            for field in _SAFE_IDENTITY_FIELDS:
                value = identity.get(field)
                if field.endswith("_sha256"):
                    if isinstance(value, str) and _SAFE_HASH.fullmatch(value):
                        safe_identity[field] = value
                    elif value is None:
                        safe_identity[field] = None
                elif field == "executable_mode":
                    if isinstance(value, int) and not isinstance(value, bool):
                        safe_identity[field] = value
                else:
                    safe_value = _safe_text(value)
                    if safe_value is not None and _SAFE_NAME.fullmatch(safe_value):
                        safe_identity[field] = safe_value
            safe[key] = safe_identity
    return safe


def _apple_diagnostics(
    stdout: str,
    stderr: str,
    failed_step: str | None,
    result: dict[str, Any],
) -> list[dict[str, Any]]:
    if failed_step is None:
        return []

    context_terms = []
    artifact = result.get("artifact_ref")
    if isinstance(artifact, dict):
        for key in ("path", "install_path", "stage_root"):
            value = artifact.get(key)
            if isinstance(value, str) and value:
                context_terms.append(value)
        identity = artifact.get("selected_identity")
        if isinstance(identity, dict):
            bundle_id = identity.get("bundle_identifier")
            if isinstance(bundle_id, str) and bundle_id:
                context_terms.append(bundle_id)
    target = result.get("target")
    if isinstance(target, dict):
        device = target.get("device")
        if isinstance(device, str) and device:
            context_terms.append(device)

    diagnostics: list[dict[str, Any]] = []
    seen: set[tuple[str, int]] = set()
    for line in (stdout + "\n" + stderr).splitlines():
        if not any(term.casefold() in line.casefold() for term in context_terms):
            continue
        for domain, raw_code in _APPLE_ERROR_PATTERN.findall(line):
            code = int(raw_code)
            pair = (domain, code)
            if domain in _APPLE_ERROR_DOMAINS and pair not in seen:
                seen.add(pair)
                diagnostics.append({"stage": failed_step, "domain": domain, "code": code})
    return diagnostics


def sanitize_run_output(
    stdout: str,
    stderr: str,
    mix_process_exit_code: int,
    capture_limits: dict[str, Any] | None = None,
) -> dict[str, Any]:
    """Return a JSON-safe run record without retaining raw output or errors."""

    result_status, result = _json_run_result(stdout, stderr)
    if result is None:
        return {
            "schema_version": 1,
            "operation": "run",
            "record_status": result_status,
            "mix_process_exit_code": mix_process_exit_code,
            "task_status": None,
            "task_json_exit_code": None,
            "available_commands": [],
            "executed_steps": [],
            "failed_step": None,
            "apple_diagnostics": [],
            "capture_limits": _safe_capture_limits(capture_limits),
            "raw_output_persisted": False,
        }

    observation_value = result.get("observation")
    if observation_value is None:
        observation_capture_status = "missing"
    elif (
        not isinstance(observation_value, dict)
        or observation_value.get("operation") != "run"
    ):
        observation_capture_status = "invalid"
    elif "steps" not in observation_value:
        observation_capture_status = "steps_missing"
    elif not isinstance(observation_value["steps"], list):
        observation_capture_status = "steps_invalid"
    elif not observation_value["steps"]:
        observation_capture_status = "steps_empty"
    elif any(
        not isinstance(step, dict)
        or not isinstance(step.get("name"), str)
        or step.get("name") not in _STEP_COMMAND_KINDS
        for step in observation_value["steps"]
    ):
        observation_capture_status = "steps_invalid"
    else:
        observation_capture_status = "captured"
    observation = observation_value if isinstance(observation_value, dict) else {}
    steps = _safe_steps(result)
    failed_step = _failed_step(steps)
    target = _safe_target(observation.get("target") or result.get("target"))

    return {
        "schema_version": 1,
        "operation": "run",
        "record_status": (
            "captured" if observation_capture_status == "captured" else f"observation_{observation_capture_status}"
        ),
        "mix_process_exit_code": mix_process_exit_code,
        "task_status": (
            result.get("status")
            if isinstance(result.get("status"), str)
            and result.get("status") in {"succeeded", "failed", "blocked"}
            else None
        ),
        "task_json_exit_code": _safe_integer(result.get("exit_code")),
        "observation_capture_status": observation_capture_status,
        "observation_status": (
            observation.get("status")
            if isinstance(observation.get("status"), str)
            and observation.get("status") in {"success", "failure", "blocked"}
            else None
        ),
        "observation_exit_code": _safe_integer(observation.get("exit_code")),
        "target": target,
        "available_commands": _available_commands(result),
        "executed_steps": steps,
        "failed_step": failed_step if observation_capture_status == "captured" else None,
        "artifact_ref": _safe_artifact_ref(result),
        "apple_diagnostics": _apple_diagnostics(stdout, stderr, failed_step, result),
        "capture_limits": _safe_capture_limits(capture_limits),
        "raw_output_persisted": False,
    }


def _safe_target(value: Any) -> dict[str, str] | None:
    if (
        not isinstance(value, dict)
        or not isinstance(value.get("os"), str)
        or value.get("os") not in {"ios", "android"}
    ):
        return None
    device = _safe_text(value.get("device"))
    return {"os": value["os"], "device": device} if device is not None else None


def _safe_integer(value: Any) -> int | None:
    return value if isinstance(value, int) and not isinstance(value, bool) else None


def _safe_capture_limits(value: Any) -> dict[str, Any] | None:
    if not isinstance(value, dict):
        return None
    safe = {}
    for key in (
        "max_bytes_per_stream",
        "stdout_bytes_seen",
        "stdout_bytes_kept",
        "stderr_bytes_seen",
        "stderr_bytes_kept",
    ):
        number = value.get(key)
        if isinstance(number, int) and not isinstance(number, bool) and number >= 0:
            safe[key] = number
    for key in ("stdout_truncated", "stderr_truncated"):
        flag = value.get(key)
        if isinstance(flag, bool):
            safe[key] = flag
    return safe


def _write_temporary_record(path: Path, record: dict[str, Any]) -> Path:
    descriptor, temporary_path = tempfile.mkstemp(
        prefix=f".{path.name}.", suffix=".tmp", dir=path.parent
    )
    temporary = Path(temporary_path)
    try:
        os.fchmod(descriptor, 0o600)
        with os.fdopen(descriptor, "w", encoding="utf-8") as output:
            json.dump(record, output, ensure_ascii=False, indent=2)
            output.write("\n")
            output.flush()
            os.fsync(output.fileno())
        return temporary
    except BaseException:
        try:
            temporary.unlink()
        except FileNotFoundError:
            pass
        raise


def _fsync_parent(path: Path) -> None:
    parent_fd = os.open(path.parent, os.O_RDONLY)
    try:
        os.fsync(parent_fd)
    finally:
        os.close(parent_fd)


def _create_private_record(path: Path, record: dict[str, Any]) -> None:
    """Atomically create a complete private record without replacing any file."""

    temporary = _write_temporary_record(path, record)
    try:
        os.link(temporary, path, follow_symlinks=False)
        _fsync_parent(path)
    finally:
        try:
            temporary.unlink()
        except FileNotFoundError:
            pass


def _write_record(path: Path, record: dict[str, Any]) -> None:
    """Atomically replace the in-progress record with a fully fsynced result."""

    temporary = _write_temporary_record(path, record)
    try:
        os.replace(temporary, path)
        _fsync_parent(path)
    finally:
        try:
            temporary.unlink()
        except FileNotFoundError:
            pass


def main(argv: list[str] | None = None) -> int:
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--output", required=True, help="new private JSON record path")
    parser.add_argument(
        "--timeout-seconds",
        type=float,
        default=_DEFAULT_TIMEOUT_SECONDS,
        help="stop the command and its children after this many seconds",
    )
    parser.add_argument("command", nargs=argparse.REMAINDER, help="command after --")
    args = parser.parse_args(argv)
    command = args.command[1:] if args.command[:1] == ["--"] else args.command
    if not command:
        parser.error("provide a command after --")
    if not math.isfinite(args.timeout_seconds) or args.timeout_seconds <= 0:
        parser.error("--timeout-seconds must be a positive finite number")

    output_path = Path(args.output)
    try:
        _create_private_record(
            output_path,
            {
                "schema_version": 1,
                "operation": "run",
                "record_status": "capture_started",
                "raw_output_persisted": False,
            },
        )
    except OSError:
        # Do not echo an exception: process/file errors can contain arguments.
        print("desktop run record capture failed", file=sys.stderr)
        return 2

    try:
        completed = _run_bounded(command, timeout_seconds=args.timeout_seconds)
    except Exception:
        try:
            _write_record(
                output_path,
                {
                    "schema_version": 1,
                    "operation": "run",
                    "record_status": "command_execution_or_capture_failed",
                    "mix_process_exit_code": None,
                    "available_commands": [],
                    "executed_steps": [],
                    "raw_output_persisted": False,
                },
            )
        except OSError:
            pass
        print("desktop run command could not be completed safely", file=sys.stderr)
        return 2

    record = sanitize_run_output(
        completed.stdout,
        completed.stderr,
        completed.returncode,
        completed.limits,
    )
    if completed.timed_out:
        record["record_status"] = "command_timed_out"
        record["mix_process_exit_code"] = completed.returncode
        record["timeout_seconds"] = args.timeout_seconds
    try:
        _write_record(output_path, record)
    except OSError:
        print("desktop run record capture failed", file=sys.stderr)
        return 2

    print(
        json.dumps(
            {
                "record": args.output,
                "record_status": record["record_status"],
                "task_status": record.get("task_status"),
                "task_json_exit_code": record.get("task_json_exit_code"),
                "mix_process_exit_code": record["mix_process_exit_code"],
                "failed_step": record.get("failed_step"),
            },
            ensure_ascii=False,
        )
    )
    return completed.returncode


if __name__ == "__main__":
    raise SystemExit(main())
