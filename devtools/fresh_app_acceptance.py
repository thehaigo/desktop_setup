#!/usr/bin/env python3
"""Run or resume one private Android fresh-app acceptance workflow.

This integrated lane reuses the existing desktop.new LiveView fixture, then
stages an already-built runtime, packages the Phoenix release and APK, and
exercises desktop.run/desktop.logs on one explicitly selected ADB target. The
database profile defaults to none; sqlite requires a matching Exqlite runtime.
The workflow is offline by default and never persists raw subprocess output,
ADB serials, PIDs, or command arguments.
"""

from __future__ import annotations

import argparse
import fcntl
import hashlib
import json
import os
import platform
import re
import shutil
import stat
import subprocess
import sys
import tempfile
import time
import uuid
import zipfile
import xml.etree.ElementTree as ET
from datetime import datetime, timezone
from pathlib import Path, PurePosixPath
from typing import Any, Callable


ROOT = Path(__file__).resolve().parents[1]
DEVTOOLS = ROOT / "devtools"
sys.path.insert(0, str(ROOT))

from devtools.desktop_new_liveview_smoke import (  # noqa: E402
    DEFAULT_EXPECTED_ELIXIR,
    DEFAULT_EXPECTED_OTP,
    SmokeFailure,
    ToolchainMismatch,
    _command_environment,
    _install_fixtures,
    _inspect_toolchain,
    _verify_test_output,
)
from devtools.desktop_run_record import _run_bounded  # noqa: E402


RECORD_NAME = "acceptance-record.json"
OWNER_NAME = ".desktop-fresh-acceptance-owner.json"
SCHEMA_VERSION = 1
MAX_CAPTURE_BYTES = 1_048_576
ANDROID_PACKAGE = re.compile(r"\A[A-Za-z0-9_]+(?:\.[A-Za-z0-9_]+)+\Z")
ADB_DEVICE = re.compile(r"\A[A-Za-z0-9][A-Za-z0-9._:-]{0,127}\Z")
ABI_SET = {"arm64-v8a", "armeabi-v7a", "x86_64"}
VERIFICATION_STATUSES = {"success", "failure", "not_run"}
STEP_NAMES = (
    "toolchain_preflight",
    "desktop_new",
    "install_liveview_fixture",
    "deps_get_offline",
    "format",
    "host_compile",
    "host_test",
    "runtime_stage",
    "desktop_build_android",
    "runtime_preflight_release",
    "native_toolchain_preflight",
    "native_build",
    "desktop_run_plan",
    "target_preflight",
    "desktop_baseline_plan",
    "baseline_recovery_cleanup",
    "desktop_baseline",
    "desktop_run",
    "desktop_logs_plan",
    "desktop_logs",
    "target_cleanup",
)


class AcceptanceError(RuntimeError):
    def __init__(self, code: str, exit_code: int | None = None):
        super().__init__(code)
        self.code = code
        self.exit_code = exit_code


def _utc_now() -> str:
    return datetime.now(timezone.utc).isoformat()


def _sha256_bytes(value: bytes) -> str:
    return hashlib.sha256(value).hexdigest()


def _sha256_file(path: Path) -> str:
    digest = hashlib.sha256()
    with path.open("rb") as source:
        for chunk in iter(lambda: source.read(1024 * 1024), b""):
            digest.update(chunk)
    return digest.hexdigest()


def _private_write(path: Path, record: dict[str, Any]) -> None:
    descriptor, temporary_name = tempfile.mkstemp(
        prefix=f".{path.name}.", suffix=".tmp", dir=path.parent
    )
    temporary = Path(temporary_name)
    try:
        os.fchmod(descriptor, 0o600)
        with os.fdopen(descriptor, "w", encoding="utf-8") as output:
            json.dump(record, output, ensure_ascii=False, indent=2, sort_keys=True)
            output.write("\n")
            output.flush()
            os.fsync(output.fileno())
        os.replace(temporary, path)
        os.chmod(path, 0o600)
    except BaseException:
        try:
            temporary.unlink()
        except FileNotFoundError:
            pass
        raise


def _record_step(record: dict[str, Any], name: str) -> dict[str, Any]:
    for step in record["steps"]:
        if step["name"] == name:
            return step
    raise AcceptanceError("invalid_record_step")


def _source_identity() -> dict[str, Any]:
    def git_value(args: list[str]) -> str | None:
        try:
            result = subprocess.run(
                ["git", *args],
                cwd=ROOT,
                check=True,
                capture_output=True,
                text=True,
                timeout=10,
            )
            return result.stdout.strip()
        except (OSError, subprocess.SubprocessError):
            return None

    head = git_value(["rev-parse", "HEAD"])
    status = git_value(["status", "--porcelain"])
    source_roots = (ROOT / "mix.exs", ROOT / "mix.lock", ROOT / "lib", ROOT / "devtools", ROOT / "priv/android_sample")
    files: set[Path] = set()
    excluded = {".git", "__pycache__", "_build", "build", "deps", ".cxx", ".gradle", "node_modules"}
    excluded_suffixes = {".zip", ".png", ".webp", ".jpg", ".jpeg", ".ico", ".ttf", ".otf", ".woff", ".woff2"}
    for source_root in source_roots:
        if source_root.is_file():
            files.add(source_root)
        elif source_root.is_dir():
            files.update(
                candidate
                for candidate in source_root.rglob("*")
                if candidate.is_file()
                and not candidate.is_symlink()
                and candidate.suffix.lower() not in excluded_suffixes
                and not any(part in excluded for part in candidate.relative_to(ROOT).parts)
            )
    hashes = {
        path.relative_to(ROOT).as_posix(): _sha256_file(path)
        for path in sorted(files)
        if path.is_file() and not path.is_symlink()
    }
    return {
        "git_head": head,
        "working_tree_dirty": bool(status),
        "selected_source_sha256": _sha256_bytes(
            json.dumps(hashes, sort_keys=True).encode("utf-8")
        ),
        "selected_source_files": hashes,
    }


def _file_identity(path: str) -> dict[str, str]:
    resolved = Path(path).resolve()
    return {
        "path_sha256": _sha256_bytes(str(resolved).encode("utf-8")),
        "file_sha256": _sha256_file(resolved) if resolved.is_file() else "unavailable",
    }


def _toolchain_identity(versions: dict[str, str]) -> dict[str, Any]:
    paths = {name: shutil.which(name) for name in ("mix", "elixir", "erl")}
    identity = {
        "versions": versions,
        "executables": {
            name: _file_identity(path) for name, path in paths.items() if path is not None
        },
        "host": {
            "os": platform.system(),
            "release": platform.release(),
            "python": platform.python_version(),
            "macos": platform.mac_ver()[0] or None,
        },
    }
    return identity


def _project_source_sha256(project: Path) -> str:
    digest = hashlib.sha256()
    roots = ("mix.exs", ".desktop-runtime-profile", "config", "lib", "test", "assets")
    for entry in roots:
        path = project / entry
        candidates = [path] if path.is_file() else sorted(path.rglob("*")) if path.is_dir() else []
        for candidate in candidates:
            if not candidate.is_file() or any(
                part in {"node_modules", ".git", "_build", "deps"}
                for part in candidate.relative_to(project).parts
            ):
                continue
            relative = candidate.relative_to(project).as_posix().encode("utf-8")
            digest.update(len(relative).to_bytes(4, "big"))
            digest.update(relative)
            digest.update(bytes.fromhex(_sha256_file(candidate)))
    return digest.hexdigest()


def _new_record(
    run_id: str,
    device: str,
    manifest: Path,
    source_root: Path,
    abis: list[str],
    expected_elixir: str,
    expected_otp: str,
    mode: str,
    database: str = "none",
    shared_lock_sha256: str | None = None,
) -> dict[str, Any]:
    runtime_source_artifacts = _runtime_artifact_identities(manifest, source_root)
    database_scope = "no-database" if database == "none" else database
    return {
        "schema_version": SCHEMA_VERSION,
        "operation": "fresh_app_acceptance",
        "run_id": run_id,
        "status": "planned" if mode == "plan" else "pending",
        "mode": mode,
        "created_at": _utc_now(),
        "updated_at": _utc_now(),
        "scope": f"fresh {database_scope} Android app: desktop.new, host tests, runtime handoff, build, run, and logs",
        "options": {
            "os": "android",
            "database": database,
            "shared_dependency_lock_sha256": shared_lock_sha256,
            "abis": abis,
            "expected_elixir": expected_elixir,
            "expected_otp": expected_otp,
            "device_fingerprint_sha256": _sha256_bytes(device.encode("utf-8")),
            "runtime_manifest_sha256": _sha256_file(manifest),
            "runtime_source_root_binding_sha256": _runtime_source_fingerprint(manifest, source_root),
            "offline": True,
            "gradle_workers": 1,
            "exunit_max_cases": 1,
        },
        "source": _source_identity(),
        "toolchain": None,
        "project": {
            "directory_name": f"desktop_acceptance_{run_id[:8]}",
            "module_name": "".join(
                part[:1].upper() + part[1:]
                for part in f"desktop_acceptance_{run_id[:8]}".split("_")
            ),
            "source_sha256": None,
            "mix_lock_sha256": None,
            "app_id": None,
            "app_component": None,
        },
        "runtime": {
            "manifest_sha256": _sha256_file(manifest),
            "source_root_binding_sha256": _runtime_source_fingerprint(manifest, source_root),
            "source_artifacts": runtime_source_artifacts,
            "stage_id": None,
            "nif_profile": None,
            "otp_release": None,
            "erts_version": None,
            "elixir_version": None,
        },
        "artifacts": {"app_zip": None, "apk": None},
        "measurements": {},
        "target": {"os": "android", "device_fingerprint_sha256": _sha256_bytes(device.encode("utf-8"))},
        "install_ownership": "not_started",
        "measurement_contract": {
            "launch_to_visible": "desktop.baseline starts before am start -W and stops when UIAutomator first observes the exact ready label; includes ADB/activity startup and UI hierarchy polling/dump overhead.",
            "liveview_event_round_trip": "desktop.baseline starts before adb input tap and stops when UIAutomator first observes the exact response label; includes ADB tap, UI hierarchy dumps, and up-to-250ms polling delay.",
            "interpretation": "Harness-to-visible observations, not pure rendering, Phoenix, WebView, or transport timings.",
        },
        "plan": {"steps": list(STEP_NAMES), "native_build": "Gradle offline, --max-workers=1"},
        "steps": [
            {"name": name, "status": "not_run", "attempts": []} for name in STEP_NAMES
        ],
        "resume_count": 0,
        "failure": None,
    }


def _runtime_source_fingerprint(manifest: Path, source_root: Path) -> str:
    """Bind manifest bytes and the resolved source root without retaining its path."""
    try:
        contents = manifest.read_text(encoding="utf-8")
    except OSError:
        return "unavailable"
    digest = hashlib.sha256(contents.encode("utf-8"))
    # desktop.runtime.stage validates every manifest-listed source artifact hash.
    digest.update(str(source_root.resolve()).encode("utf-8"))
    return digest.hexdigest()


def _runtime_artifact_identities(manifest: Path, source_root: Path) -> list[dict[str, Any]]:
    try:
        lines = manifest.read_text(encoding="utf-8").splitlines()
    except OSError:
        raise AcceptanceError("runtime_manifest_unreadable") from None
    pairs: dict[str, str] = {}
    for line in lines:
        if not line:
            continue
        key, separator, value = line.partition("=")
        if not separator or not key or key in pairs or any(character in value for character in ("\n", "\r", "\0")):
            raise AcceptanceError("runtime_manifest_invalid")
        pairs[key] = value
    if pairs.get("manifest_format") != "elixir-desktop-runtime-manifest" or pairs.get("schema_version") != "1" or pairs.get("platform") != "android":
        raise AcceptanceError("runtime_manifest_platform_or_schema_mismatch")

    artifacts: dict[int, dict[str, str]] = {}
    for key, value in pairs.items():
        match = re.fullmatch(r"artifact\.(\d+)\.(path|sha256|size_bytes)", key)
        if match:
            index, field = int(match.group(1)), match.group(2)
            artifacts.setdefault(index, {})[field] = value
    indexes = sorted(artifacts)
    if not indexes or indexes != list(range(len(indexes))):
        raise AcceptanceError("runtime_manifest_artifacts_invalid")

    root = source_root.resolve()
    identities: list[dict[str, Any]] = []
    for index in indexes:
        artifact = artifacts[index]
        relative = artifact.get("path", "")
        relative_path = PurePosixPath(relative)
        digest = artifact.get("sha256", "")
        size_text = artifact.get("size_bytes", "")
        if (
            not relative
            or not relative_path.parts
            or relative_path.is_absolute()
            or "\\" in relative
            or ":" in relative
            or ".." in relative_path.parts
            or not re.fullmatch(r"[0-9a-f]{64}", digest)
            or not re.fullmatch(r"0|[1-9][0-9]*", size_text)
        ):
            raise AcceptanceError("runtime_manifest_artifact_identity_invalid")
        candidate = root.joinpath(*relative_path.parts)
        if os.path.commonpath((str(root), str(candidate))) != str(root):
            raise AcceptanceError("runtime_manifest_artifact_path_unsafe")
        current = root
        for part in relative_path.parts:
            current = current / part
            try:
                current_stat = current.lstat()
            except OSError:
                raise AcceptanceError("runtime_source_artifact_missing") from None
            if stat.S_ISLNK(current_stat.st_mode):
                raise AcceptanceError("runtime_source_artifact_symlink")
        if not stat.S_ISREG(current_stat.st_mode):
            raise AcceptanceError("runtime_source_artifact_not_regular")
        actual_size = current_stat.st_size
        if actual_size != int(size_text) or _sha256_file(current) != digest:
            raise AcceptanceError("runtime_source_artifact_changed")
        identities.append(
            {
                "path_sha256": _sha256_bytes(relative.encode("utf-8")),
                "sha256": digest,
                "size_bytes": actual_size,
            }
        )
    return identities


def _extract_json(stdout: str, stderr: str, operation: str) -> dict[str, Any] | None:
    candidates: list[dict[str, Any]] = []
    for line in (stdout + "\n" + stderr).splitlines():
        stripped = line.strip()
        if not stripped.startswith("{"):
            continue
        try:
            value = json.loads(stripped)
        except json.JSONDecodeError:
            continue
        if isinstance(value, dict) and value.get("operation") == operation:
            candidates.append(value)
    return candidates[0] if len(candidates) == 1 else None


def _safe_result_summary(value: dict[str, Any], operation: str) -> dict[str, Any]:
    result: dict[str, Any] = {
        "operation": operation,
        "status": value.get("status") if value.get("status") in {"succeeded", "success", "planned", "failed", "blocked", "timed_out"} else "unknown",
        "exit_code": value.get("exit_code") if isinstance(value.get("exit_code"), int) else None,
    }
    steps = value.get("steps")
    if isinstance(steps, list):
        result["step_count"] = len(steps)
        result["successful_steps"] = sum(
            1 for step in steps if isinstance(step, dict) and step.get("status") in {"success", "succeeded"}
        )
    return result


class AcceptanceRunner:
    def __init__(
        self,
        run_dir: Path,
        record: dict[str, Any],
        mix: str,
        adb: str,
        device: str,
        manifest: Path,
        source_root: Path,
        timeout_seconds: int,
        expected_elixir: str,
        shared_lock_from: Path | None = None,
    ):
        self.run_dir = run_dir
        self.record = record
        self.record_path = run_dir / RECORD_NAME
        self.project = run_dir / record["project"]["directory_name"]
        self.mix = mix
        self.adb = adb
        self.device = device
        self.manifest = manifest
        self.source_root = source_root
        self.timeout_seconds = timeout_seconds
        self.expected_elixir = expected_elixir
        self.shared_lock_from = shared_lock_from
        self.environment = _command_environment(expected_elixir)
        self.environment.update(
            {"HEX_OFFLINE": "1", "ERL_FLAGS": "+S 2:2", "CMAKE_BUILD_PARALLEL_LEVEL": "2"}
        )

    def save(self) -> None:
        self.record["updated_at"] = _utc_now()
        _private_write(self.record_path, self.record)

    def step(
        self,
        name: str,
        command: list[str],
        cwd: Path,
        *,
        timeout: int | None = None,
        env: dict[str, str] | None = None,
        parser: Callable[[str, str], dict[str, Any] | None] | None = None,
        failure_code: str = "command_failed",
    ) -> dict[str, Any] | None:
        step = _record_step(self.record, name)
        if step["status"] == "pass":
            return step.get("result")
        attempt = {"started_at": _utc_now(), "status": "running"}
        step["status"] = "running"
        step["attempts"].append(attempt)
        self.record["status"] = "running"
        self.record["failure"] = None
        self.save()
        started = time.monotonic()
        try:
            captured = _run_bounded(
                command,
                max_bytes_per_stream=MAX_CAPTURE_BYTES,
                timeout_seconds=timeout or self.timeout_seconds,
                cwd=str(cwd),
                env=env or self.environment,
            )
        except (OSError, subprocess.SubprocessError):
            captured = None
        duration = round((time.monotonic() - started) * 1000)
        if captured is None:
            outcome = {"status": "fail", "failure_code": "command_could_not_start"}
        elif captured.timed_out:
            outcome = {
                "status": "fail",
                "failure_code": "command_timeout",
                "exit_code": captured.returncode,
            }
        elif captured.returncode != 0:
            outcome = {
                "status": "fail",
                "failure_code": failure_code,
                "exit_code": captured.returncode,
            }
        else:
            outcome = {"status": "pass", "exit_code": 0}
        if captured is not None and parser:
            try:
                parsed = parser(captured.stdout, captured.stderr)
            except AcceptanceError as error:
                parsed = None
                outcome = {
                    "status": "fail",
                    "failure_code": error.code,
                    "exit_code": captured.returncode,
                }
            if parsed is None:
                if outcome["status"] == "pass":
                    outcome = {
                        "status": "fail",
                        "failure_code": "result_contract_invalid",
                        "exit_code": captured.returncode,
                    }
            else:
                outcome["result"] = parsed
                if parsed.get("accepted") is False and outcome["status"] == "pass":
                    outcome = {
                        "status": "fail",
                        "failure_code": "result_contract_invalid",
                        "exit_code": captured.returncode,
                        "result": parsed,
                    }
        outcome.update(
            {
                "duration_ms": duration,
                "stdout_bytes_seen": captured.limits["stdout_bytes_seen"] if captured else 0,
                "stderr_bytes_seen": captured.limits["stderr_bytes_seen"] if captured else 0,
                "output_truncated": bool(
                    captured and (captured.limits["stdout_truncated"] or captured.limits["stderr_truncated"])
                ),
                "finished_at": _utc_now(),
            }
        )
        attempt.update(outcome)
        step["status"] = outcome["status"]
        step["duration_ms"] = duration
        if "result" in outcome:
            step["result"] = outcome["result"]
        if outcome["status"] != "pass":
            self.record["status"] = "failed"
            self.record["failure"] = {"stage": name, "code": outcome.get("failure_code")}
        self.save()
        print(f"{outcome['status'].upper()} {name} ({duration} ms)")
        return step.get("result") if outcome["status"] == "pass" else None

    def workflow(self) -> bool:
        def toolchain_check() -> dict[str, Any]:
            try:
                versions = _inspect_toolchain(
                    self.mix,
                    self.record["options"]["expected_elixir"],
                    self.record["options"]["expected_otp"],
                )
            except ToolchainMismatch:
                raise AcceptanceError("toolchain_mismatch") from None
            except (OSError, subprocess.SubprocessError):
                raise AcceptanceError("toolchain_preflight_unavailable") from None
            self.record["toolchain"] = _toolchain_identity(versions)
            return {"versions": versions}

        if not self.local_step("toolchain_preflight", toolchain_check):
            return False

        if not self.step(
            "desktop_new",
            [
                self.mix,
                "desktop.new",
                str(self.project),
                "--database",
                self.record["options"]["database"],
                "--os",
                "android",
                "--no-mailer",
                "--no-dashboard",
                "--desktop-setup-path",
                str(ROOT),
            ],
            ROOT,
            parser=self._parse_desktop_new,
            failure_code="desktop_new_failed",
        ):
            return False

        if not self.local_step("install_liveview_fixture", self._install_fixture):
            return False

        if not self.step(
            "deps_get_offline",
            [self.mix, "deps.get"],
            self.project,
            parser=lambda _out, _err: self._record_lockfile(),
            failure_code="offline_dependency_resolution_failed",
        ):
            return False

        def parse_format(_out: str, _err: str) -> dict[str, Any]:
            source_hash = _project_source_sha256(self.project)
            self.record["project"]["source_sha256"] = source_hash
            return {"project_source_sha256": source_hash}

        if not self.step(
            "format",
            [self.mix, "format"],
            self.project,
            parser=parse_format,
        ):
            return False

        if not self.step(
            "host_compile",
            [self.mix, "compile", "--warnings-as-errors"],
            self.project,
            parser=lambda _out, _err: {"warnings_as_errors": True},
        ):
            return False

        def parse_host_tests(stdout: str, stderr: str) -> dict[str, Any] | None:
            try:
                return _verify_test_output(stdout + "\n" + stderr)
            except SmokeFailure:
                return None

        if not self.step(
            "host_test",
            [self.mix, "test", "--max-cases", "1", "--trace"],
            self.project,
            parser=parse_host_tests,
            failure_code="host_test_failed",
        ):
            return False

        if not self.step(
            "runtime_stage",
            [
                self.mix,
                "desktop.runtime.stage",
                "--manifest",
                str(self.manifest),
                "--source-root",
                str(self.source_root),
                "--abis",
                ",".join(self.record["options"]["abis"]),
            ],
            self.project,
            parser=self._parse_runtime_stage,
            failure_code="runtime_stage_failed",
        ):
            return False

        def parse_android_build(stdout: str, stderr: str) -> dict[str, Any] | None:
            result = self._parse_mix_result(stdout, stderr, "build", "succeeded")
            if result is None:
                return None
            try:
                result["app_zip"] = self._record_app_archive()
            except AcceptanceError:
                return None
            return result

        build = self.step(
            "desktop_build_android",
            [self.mix, "desktop.build", "--os", "android", "--timeout-seconds", "2400"],
            self.project,
            timeout=max(self.timeout_seconds, 2400),
            parser=parse_android_build,
            failure_code="desktop_build_failed",
        )
        if build is None:
            return False

        release_archive = self.project / "native/android/app/src/main/assets/app.zip"
        if not self.step(
            "runtime_preflight_release",
            [self.mix, "desktop.runtime.preflight", "--release-archive", str(release_archive)],
            self.project,
            parser=self._parse_runtime_preflight,
            failure_code="runtime_release_identity_mismatch",
        ):
            return False

        if not self.local_step("native_toolchain_preflight", self._native_toolchain_preflight):
            return False

        gradle = self.project / "native/android/gradlew"
        apk = self.project / "native/android/app/build/outputs/apk/debug/app-debug.apk"
        native_build = self.step(
            "native_build",
            [
                str(gradle),
                "--offline",
                "--no-daemon",
                "--max-workers=1",
                "--console=plain",
                "assembleDebug",
            ],
            gradle.parent,
            timeout=max(self.timeout_seconds, 2400),
            parser=lambda _out, _err: self._record_apk_and_identity(apk),
            failure_code="native_build_failed",
        )
        if native_build is None:
            return False
        app_id = self.record["project"].get("app_id")
        if not app_id:
            self.record["status"] = "failed"
            self.record["failure"] = {"stage": "native_build", "code": "android_package_identity_missing"}
            self.save()
            return False

        apk_relative = "native/android/app/build/outputs/apk/debug/app-debug.apk"
        apk_path = str(self.project / apk_relative)
        run_plan = self.step(
            "desktop_run_plan",
            [
                self.mix,
                "desktop.run",
                "--os",
                "android",
                "--device",
                self.device,
                "--artifact",
                apk_path,
                "--app-id",
                self.record["project"]["app_component"],
                "--plan",
            ],
            self.project,
            parser=lambda stdout, stderr: self._parse_mix_result(stdout, stderr, "run", "planned"),
        )
        if run_plan is None:
            return False

        if not self.local_step("target_preflight", self._target_preflight):
            return False

        baseline_step = _record_step(self.record, "desktop_baseline")
        self.current_baseline_dir = self.run_dir / f"android-baseline-{len(baseline_step['attempts']) + 1:02d}"
        baseline_plan_step = _record_step(self.record, "desktop_baseline_plan")
        if baseline_step["status"] != "pass" and baseline_plan_step["status"] == "pass":
            baseline_plan_step["status"] = "not_run"
        if not self.step(
            "desktop_baseline_plan",
            self._baseline_command(plan=True),
            self.project,
            parser=lambda stdout, stderr: self._parse_mix_result(stdout, stderr, "baseline", "planned"),
        ):
            return False

        if not self.local_step("baseline_recovery_cleanup", self._recover_baseline_install):
            return False

        baseline_result = self.step(
            "desktop_baseline",
            self._baseline_command(plan=False),
            self.project,
            timeout=max(self.timeout_seconds, 900),
            parser=self._parse_baseline_result,
            failure_code="desktop_baseline_failed",
        )
        if baseline_result is None:
            if self.record.get("install_ownership") == "baseline_owned":
                _record_step(self.record, "baseline_recovery_cleanup")["status"] = "not_run"
                self.save()
            return False

        run_result = self.step(
            "desktop_run",
            [
                self.mix,
                "desktop.run",
                "--os",
                "android",
                "--device",
                self.device,
                "--artifact",
                apk_path,
                "--app-id",
                self.record["project"]["app_component"],
            ],
            self.project,
            parser=lambda stdout, stderr: self._parse_run_result(stdout, stderr),
            failure_code="desktop_run_failed",
        )
        run_step = _record_step(self.record, "desktop_run")
        parsed_run = run_step.get("result")
        if isinstance(parsed_run, dict) and parsed_run.get("installed_by_run") is True:
            self.record["install_ownership"] = "owned"
            self.save()
        if run_result is None:
            return False
        if self.record["install_ownership"] != "owned":
            self.record["status"] = "failed"
            self.record["failure"] = {"stage": "desktop_run", "code": "install_ownership_unconfirmed"}
            self.save()
            return False

        logs_step = _record_step(self.record, "desktop_logs")
        logs_plan_step = _record_step(self.record, "desktop_logs_plan")
        if logs_step["status"] != "pass" and logs_plan_step["status"] == "pass":
            logs_plan_step["status"] = "not_run"
        if not self.local_step("desktop_logs_plan", self._logs_plan):
            return False

        if not self.local_step("desktop_logs", self._retrieve_logs):
            return False

        if not self.local_step("target_cleanup", self._cleanup_target):
            return False

        self.record["status"] = "succeeded"
        self.record["failure"] = None
        self.record["install_ownership"] = "cleaned_up"
        self.save()
        return True

    def _parse_desktop_new(self, _stdout: str, _stderr: str) -> dict[str, Any] | None:
        if not self.project.is_dir():
            return None
        result: dict[str, Any] = {"created": True}
        if self.shared_lock_from is None:
            return result
        expected_hash = self.record.get("options", {}).get("shared_dependency_lock_sha256")
        if not isinstance(expected_hash, str) or _sha256_file(self.shared_lock_from) != expected_hash:
            raise AcceptanceError("shared_dependency_lock_changed")
        destination = self.project / "mix.lock"
        if destination.exists():
            raise AcceptanceError("generated_dependency_lock_already_exists")
        shutil.copyfile(self.shared_lock_from, destination)
        if _sha256_file(destination) != expected_hash:
            raise AcceptanceError("shared_dependency_lock_copy_mismatch")
        result["shared_dependency_lock_sha256"] = expected_hash
        return result

    def _install_fixture(self) -> dict[str, Any]:
        owner = self.project / OWNER_NAME
        if not self.project.is_dir():
            raise AcceptanceError("generated_project_missing")
        _install_fixtures(
            self.project,
            self.record["project"]["directory_name"],
            self.record["project"]["module_name"],
        )
        _private_write(owner, {"run_id": self.record["run_id"], "schema_version": SCHEMA_VERSION})
        source_hash = _project_source_sha256(self.project)
        self.record["project"]["source_sha256"] = source_hash
        return {"project_source_sha256": source_hash}

    def _record_lockfile(self) -> dict[str, Any] | None:
        lockfile = self.project / "mix.lock"
        if not lockfile.is_file():
            return None
        digest = _sha256_file(lockfile)
        self.record["project"]["mix_lock_sha256"] = digest
        return {"mix_lock_sha256": digest}

    def _parse_runtime_stage(self, stdout: str, stderr: str) -> dict[str, Any] | None:
        match = re.search(r"Staged verified Android runtime ([0-9a-f]{64})", stdout + "\n" + stderr)
        if not match:
            return None
        self.record["runtime"]["stage_id"] = match.group(1)
        return {"stage_id": match.group(1)}

    def _parse_mix_result(
        self, stdout: str, stderr: str, operation: str, required_status: str
    ) -> dict[str, Any] | None:
        result = _extract_json(stdout, stderr, operation)
        if result is None or result.get("status") != required_status or result.get("exit_code") != 0:
            return None
        summary = _safe_result_summary(result, operation)
        return summary

    def _baseline_command(self, *, plan: bool) -> list[str]:
        command = [
            self.mix,
            "desktop.baseline",
            "--os",
            "android",
            "--device",
            self.device,
            "--artifact",
            str(self.project / "native/android/app/build/outputs/apk/debug/app-debug.apk"),
            "--app-id",
            self.record["project"]["app_id"],
            "--build-mode",
            "debug",
            "--source-revision",
            "uncommitted",
            "--samples",
            "3",
            "--order",
            "initial-then-relaunch",
            "--output-dir",
            str(self.current_baseline_dir),
            "--ready-label",
            "WebView event accepted",
            "--action-label",
            "Increment",
            "--response-before",
            "0",
            "--response-after",
            "1",
            "--state-semantics",
            "reset_on_launch",
        ]
        if plan:
            command.append("--plan")
        return command

    def _parse_baseline_result(self, stdout: str, stderr: str) -> dict[str, Any] | None:
        result = _extract_json(stdout, stderr, "baseline")
        if result is None:
            return None
        baseline = result.get("baseline")
        baseline = baseline if isinstance(baseline, dict) else {}
        result_steps = result.get("steps") if isinstance(result.get("steps"), list) else []
        install_steps = [step for step in result_steps if isinstance(step, dict) and step.get("name") == "install_without_replace"]
        install_succeeded = any(step.get("status") == "succeeded" and step.get("exit_code") == 0 for step in install_steps)
        cleanup_succeeded = any(
            step.get("name") == "cleanup_uninstall_run_owned_app"
            and step.get("status") == "succeeded"
            and step.get("exit_code") == 0
            for step in result_steps
            if isinstance(step, dict)
        )
        if install_succeeded and not cleanup_succeeded:
            self.record["install_ownership"] = "baseline_owned"
        elif install_steps and not install_succeeded:
            self.record["install_ownership"] = "unknown"
        elif cleanup_succeeded:
            self.record["install_ownership"] = "not_started"

        config = baseline.get("configuration") if isinstance(baseline.get("configuration"), dict) else {}
        verification = baseline.get("verification") if isinstance(baseline.get("verification"), dict) else {}
        samples = baseline.get("samples") if isinstance(baseline.get("samples"), list) else []
        environment = baseline.get("environment_fingerprint") if isinstance(baseline.get("environment_fingerprint"), dict) else {}
        expected_artifact = self.record.get("artifacts", {}).get("apk", {}).get("sha256")
        required = ("launch_to_visible", "liveview_event_round_trip", "app_rss")
        safe_samples: list[dict[str, Any]] = []
        sample_contract_valid = len(samples) == 3
        for expected_index, sample in enumerate(samples, start=1):
            if not isinstance(sample, dict) or sample.get("sample_index") != expected_index:
                sample_contract_valid = False
                continue
            launch = sample.get("launch_to_visible")
            event = sample.get("liveview_event_round_trip")
            rss = sample.get("app_rss_bytes")
            if not isinstance(launch, dict) or not isinstance(event, dict):
                sample_contract_valid = False
                continue
            launch_ms = launch.get("duration_ms")
            event_ms = event.get("duration_ms")
            if (
                not isinstance(launch_ms, int)
                or isinstance(launch_ms, bool)
                or not isinstance(event_ms, int)
                or isinstance(event_ms, bool)
                or not isinstance(rss, int)
                or isinstance(rss, bool)
                or rss < 0
                or launch.get("status") != "success"
                or event.get("status") != "success"
            ):
                sample_contract_valid = False
                continue
            safe_samples.append(
                {
                    "sample_index": expected_index,
                    "launch_to_visible_ms": launch_ms,
                    "liveview_event_round_trip_ms": event_ms,
                    "app_rss_bytes": rss,
                    "state_behavior": sample.get("state_behavior")
                    if sample.get("state_behavior") in {"initial_value", "reset_on_launch"}
                    else "unknown",
                }
            )
        report = self.current_baseline_dir / "baseline.json"
        report_hash = _sha256_file(report) if report.is_file() else None
        accepted = (
            result.get("status") == "succeeded"
            and result.get("exit_code") == 0
            and config.get("sample_count") == 3
            and config.get("build_mode") == "debug"
            and config.get("source_revision") == "uncommitted"
            and config.get("state_semantics") == "reset_on_launch"
            and all(verification.get(name) == "success" for name in required)
            and sample_contract_valid
            and len(safe_samples) == 3
            and environment.get("artifact_sha256") == expected_artifact
            and report_hash is not None
        )
        summary = {
            "status": "succeeded" if accepted else "failed",
            "task_status": result.get("status") if result.get("status") in {"succeeded", "failed", "blocked", "timed_out"} else "unknown",
            "accepted": accepted,
            "install_state": "removed" if cleanup_succeeded else "run_owned_or_unknown" if install_steps else "not_installed_by_baseline",
            "sample_count": len(safe_samples),
            "verification": {
                name: (
                    value
                    if isinstance(value, str) and value in VERIFICATION_STATUSES
                    else "unknown"
                )
                for name in required
                for value in (verification.get(name, "not_run"),)
            },
            "samples": safe_samples,
            "artifact_sha256": environment.get("artifact_sha256") if re.fullmatch(r"[0-9a-f]{64}", str(environment.get("artifact_sha256", ""))) else None,
            "baseline_report_sha256": report_hash,
            "raw_report_persisted_in_private_run_dir": report_hash is not None,
            "measurement_contract": self.record["measurement_contract"],
        }
        if accepted:
            summary.pop("accepted")
            summary.pop("install_state")
        self.record.setdefault("measurements", {})["android_baseline"] = summary
        return summary

    def _recover_baseline_install(self) -> dict[str, Any]:
        ownership = self.record.get("install_ownership")
        if ownership not in {"baseline_owned", "unknown"}:
            return {"result": "no_baseline_install_to_recover"}
        package = self.record["project"].get("app_id")
        if not package:
            raise AcceptanceError("baseline_recovery_package_identity_missing")
        state = _run_bounded(
            [self.adb, "-s", self.device, "shell", "pm", "list", "packages", package],
            timeout_seconds=15,
            cwd=str(self.project),
            env=self.environment,
        )
        if state.timed_out or state.returncode != 0:
            raise AcceptanceError("baseline_recovery_target_state_unknown", state.returncode)
        installed = f"package:{package}" in {line.strip() for line in state.stdout.splitlines()}
        if not installed:
            self.record["install_ownership"] = "not_started"
            return {"result": "generated_package_absent"}
        if ownership != "baseline_owned":
            raise AcceptanceError("baseline_install_ownership_unconfirmed")
        cleaned = self._cleanup_target()
        self.record["install_ownership"] = "not_started"
        return {"result": "recovered_run_owned_install", **cleaned}

    def _record_app_archive(self) -> dict[str, Any]:
        archive = self.project / "native/android/app/src/main/assets/app.zip"
        if not archive.is_file() or archive.stat().st_size == 0:
            raise AcceptanceError("app_zip_missing")
        item = {
            "path": "native/android/app/src/main/assets/app.zip",
            "size_bytes": archive.stat().st_size,
            "sha256": _sha256_file(archive),
        }
        self.record["artifacts"]["app_zip"] = item
        return item

    def _parse_runtime_preflight(self, stdout: str, stderr: str) -> dict[str, Any] | None:
        text = stdout + "\n" + stderr
        match = re.search(
            r"Verified runtime ([0-9a-f]{64}): ABI ([A-Za-z0-9_,.-]+), OTP ([0-9]+) / ERTS ([0-9.]+), NIF ([A-Za-z0-9_-]+)",
            text,
        )
        if not match or match.group(1) != self.record["runtime"].get("stage_id"):
            return None
        database = self.record.get("options", {}).get("database", "none")
        expected_nif = "exqlite" if database == "sqlite" else "none"
        if match.group(5) != expected_nif:
            return None
        runtime = self.record["runtime"]
        runtime.update(
            {
                "abis": match.group(2).split(","),
                "otp_release": match.group(3),
                "erts_version": match.group(4),
                "nif_profile": match.group(5),
            }
        )
        return {key: runtime[key] for key in ("stage_id", "abis", "otp_release", "erts_version", "nif_profile")}

    def _native_toolchain_preflight(self) -> dict[str, Any]:
        properties = self.project / "native/android/gradle/wrapper/gradle-wrapper.properties"
        gradle_settings = self.project / "native/android"
        gradle_text = properties.read_text(encoding="utf-8")
        match = re.search(r"gradle-([0-9]+\.[0-9]+(?:\.[0-9]+)?)-bin\.zip", gradle_text)
        if not match:
            raise AcceptanceError("gradle_version_unrecognized")
        gradle_version = match.group(1)
        agp_version = None
        for path in list(gradle_settings.rglob("*.toml")) + list(gradle_settings.glob("*.gradle*")):
            try:
                text = path.read_text(encoding="utf-8")
            except (OSError, UnicodeDecodeError):
                continue
            version_match = re.search(
                r"(?m)^\s*agp\s*=\s*[\"']([0-9]+\.[0-9]+(?:\.[0-9]+)?)[\"']",
                text,
                re.IGNORECASE,
            ) or re.search(
                r"id\s*\(?\s*[\"']com\.android\.application[\"']\s*\)?\s*version\s*[\"']([0-9]+\.[0-9]+(?:\.[0-9]+)?)[\"']",
                text,
                re.IGNORECASE,
            )
            if version_match:
                agp_version = version_match.group(1)
                break
        if agp_version is None:
            raise AcceptanceError("agp_version_unrecognized")
        java_home = os.environ.get("JAVA_HOME")
        if java_home:
            java_candidate = Path(java_home) / "bin/java"
            java = str(java_candidate) if java_candidate.is_file() else None
        else:
            java = shutil.which("java")
        if not java:
            raise AcceptanceError("java_unavailable")
        try:
            java_result = subprocess.run(
                [java, "-version"], capture_output=True, text=True, timeout=10
            )
        except (OSError, subprocess.SubprocessError):
            raise AcceptanceError("java_version_unavailable") from None
        java_match = re.search(r'version "([^" ]+)"', java_result.stderr + java_result.stdout)
        if java_result.returncode != 0 or not java_match:
            raise AcceptanceError("java_version_unrecognized")
        wrapper_home = Path(os.environ.get("GRADLE_USER_HOME", Path.home() / ".gradle"))
        distribution = wrapper_home / "wrapper" / "dists" / f"gradle-{gradle_version}-bin"
        gradle_executables = [
            item
            for item in distribution.rglob("gradle")
            if item.is_file()
            and item.parent.name == "bin"
            and item.parent.parent.name == f"gradle-{gradle_version}"
        ] if distribution.is_dir() else []
        if len(gradle_executables) != 1:
            raise AcceptanceError("gradle_distribution_not_cached_offline")
        build_gradle = self.project / "native/android/app/build.gradle"
        build_text = build_gradle.read_text(encoding="utf-8")
        compile_sdk_match = re.search(r"(?m)^\s*compileSdk\s+(\d+)\b", build_text)
        cmake_match = re.search(r"(?m)^\s*version\s*[\"'](\d+\.\d+\.\d+)[\"']", build_text)
        if not compile_sdk_match or not cmake_match:
            raise AcceptanceError("android_sdk_tool_versions_unrecognized")
        adb_path = shutil.which("adb")
        aapt_path = shutil.which("aapt")
        if not adb_path or not aapt_path:
            raise AcceptanceError("android_platform_tools_unavailable")
        wrapper_jar = gradle_settings / "gradle/wrapper/gradle-wrapper.jar"
        if not wrapper_jar.is_file():
            raise AcceptanceError("gradle_wrapper_jar_missing")
        value = {
            "gradle_version": gradle_version,
            "agp_version": agp_version,
            "java_version": java_match.group(1),
            "compile_sdk": int(compile_sdk_match.group(1)),
            "cmake_version": cmake_match.group(1),
            "ndk_version": "not_pinned_in_generated_project",
            "gradle_distribution_sha256": _sha256_file(gradle_executables[0]),
            "gradle_wrapper_jar_sha256": _sha256_file(wrapper_jar),
            "java_executable": _file_identity(java),
            "adb_executable": _file_identity(adb_path),
            "aapt_executable": _file_identity(aapt_path),
        }
        self.record["toolchain"]["android"] = value
        return value

    def _record_apk(self, apk: Path) -> dict[str, Any] | None:
        if not apk.is_file() or apk.stat().st_size == 0:
            return None
        return {"sha256": _sha256_file(apk), "size_bytes": apk.stat().st_size}

    def _record_apk_and_identity(self, apk: Path) -> dict[str, Any] | None:
        result = self._record_apk(apk)
        if result is None:
            return None
        previous_app_zip = self.record.get("artifacts", {}).get("app_zip")
        app_zip = self._record_app_archive()
        embedded_app_zip = self._apk_embedded_app_archive(apk)
        if (
            embedded_app_zip["sha256"] != app_zip["sha256"]
            or embedded_app_zip["size_bytes"] != app_zip["size_bytes"]
        ):
            raise AcceptanceError("apk_app_zip_mismatch")
        if isinstance(previous_app_zip, dict):
            self.record["artifacts"]["app_zip_pre_native_build"] = previous_app_zip
        result["embedded_app_zip_sha256"] = embedded_app_zip["sha256"]
        result["embedded_app_zip_size_bytes"] = embedded_app_zip["size_bytes"]
        result["app_zip"] = app_zip
        resolved_native = self._resolved_native_build_toolchain()
        self.record["toolchain"]["android"]["resolved_native_build"] = resolved_native
        gradle = (self.project / "native/android/app/build.gradle").read_text(encoding="utf-8")
        match = re.search(r'applicationId\s+["\']([^"\']+)["\']', gradle)
        if not match or not ANDROID_PACKAGE.fullmatch(match.group(1)):
            raise AcceptanceError("android_package_identity_invalid")
        app_id = match.group(1)
        if self.record["run_id"][:8].lower() not in app_id.lower():
            return None
        manifest_path = self.project / "native/android/app/src/main/AndroidManifest.xml"
        try:
            manifest = ET.parse(manifest_path).getroot()
        except (OSError, ET.ParseError):
            raise AcceptanceError("android_manifest_identity_invalid") from None
        android_name = "{http://schemas.android.com/apk/res/android}name"
        launchers = []
        for activity in manifest.findall(".//activity"):
            filters = activity.findall("intent-filter")
            has_main = any(
                action.get(android_name) == "android.intent.action.MAIN"
                for intent_filter in filters
                for action in intent_filter.findall("action")
            )
            has_launcher = any(
                category.get(android_name) == "android.intent.category.LAUNCHER"
                for intent_filter in filters
                for category in intent_filter.findall("category")
            )
            activity_name = activity.get(android_name)
            if has_main and has_launcher and activity_name:
                launchers.append(activity_name)
        if len(launchers) != 1:
            raise AcceptanceError("android_manifest_launcher_not_unique")
        activity_name = launchers[0]
        if activity_name.startswith("."):
            activity_name = app_id + activity_name
        elif "." not in activity_name:
            activity_name = app_id + "." + activity_name
        if not activity_name.startswith(app_id + "."):
            raise AcceptanceError("android_manifest_launcher_outside_package")
        self.record["project"]["app_id"] = app_id
        self.record["project"]["app_component"] = f"{app_id}/{launchers[0]}"
        result["path"] = "native/android/app/build/outputs/apk/debug/app-debug.apk"
        self.record["artifacts"]["apk"] = result
        return {"app_id": app_id, **result}

    def _apk_embedded_app_archive(self, apk: Path) -> dict[str, Any]:
        try:
            with zipfile.ZipFile(apk) as package:
                entries = [item for item in package.infolist() if item.filename == "assets/app.zip"]
                if len(entries) != 1:
                    raise AcceptanceError("apk_app_zip_entry_invalid")
                digest = hashlib.sha256()
                size = 0
                with package.open(entries[0]) as archive:
                    while chunk := archive.read(64 * 1024):
                        digest.update(chunk)
                        size += len(chunk)
        except (OSError, zipfile.BadZipFile):
            raise AcceptanceError("apk_app_zip_unreadable") from None
        return {"sha256": digest.hexdigest(), "size_bytes": size}

    def _resolved_native_build_toolchain(self) -> dict[str, Any]:
        cache_root = self.project / "native/android/app/.cxx"
        caches = sorted(cache_root.rglob("CMakeCache.txt")) if cache_root.is_dir() else []
        by_abi: dict[str, dict[str, Any]] = {}
        for cache in caches:
            try:
                cache_text = cache.read_text(encoding="utf-8", errors="replace")
            except OSError:
                continue
            values: dict[str, str] = {}
            for line in cache_text.splitlines():
                match = re.match(r"^([^:#=]+):[^=]*=(.*)$", line)
                if match:
                    values[match.group(1)] = match.group(2)
            abi = values.get("CMAKE_ANDROID_ARCH_ABI")
            ndk_root = values.get("CMAKE_ANDROID_NDK")
            cmake = values.get("CMAKE_COMMAND")
            compiler = values.get("CMAKE_CXX_COMPILER")
            if not compiler:
                for metadata in cache.parent.rglob("CMakeCXXCompiler.cmake"):
                    try:
                        metadata_text = metadata.read_text(encoding="utf-8", errors="replace")
                    except OSError:
                        continue
                    compiler_match = re.search(
                        r'(?m)^set\(CMAKE_CXX_COMPILER\s+"([^"]+)"\)', metadata_text
                    )
                    if compiler_match and Path(compiler_match.group(1)).is_file():
                        compiler = compiler_match.group(1)
                        break
            if not compiler:
                compiler_ar = values.get("CMAKE_CXX_COMPILER_AR")
                if compiler_ar:
                    compiler_candidate = Path(compiler_ar).with_name("clang++")
                    if compiler_candidate.is_file():
                        compiler = str(compiler_candidate)
            if not all((abi, ndk_root, cmake, compiler)) or abi not in self.record["options"]["abis"]:
                continue
            ndk_properties = Path(ndk_root) / "source.properties"
            cmake_executable = Path(cmake)
            compiler_executable = Path(compiler)
            cmake_properties = cmake_executable.resolve().parent.parent / "source.properties"
            try:
                ndk_text = ndk_properties.read_text(encoding="utf-8")
                cmake_text = cmake_properties.read_text(encoding="utf-8")
            except OSError:
                continue
            ndk_revision = re.search(r"(?m)^Pkg\.Revision\s*=\s*([^\s]+)", ndk_text)
            cmake_revision = re.search(r"(?m)^Pkg\.Revision\s*=\s*([^\s]+)", cmake_text)
            if not ndk_revision or not cmake_revision:
                continue
            by_abi[abi] = {
                "abi": abi,
                "ndk_revision": ndk_revision.group(1),
                "ndk_root_path_sha256": _sha256_bytes(str(Path(ndk_root).resolve()).encode("utf-8")),
                "ndk_source_properties_sha256": _sha256_file(ndk_properties),
                "cmake_revision": cmake_revision.group(1),
                "cmake_executable": _file_identity(str(cmake_executable)),
                "cmake_source_properties_sha256": _sha256_file(cmake_properties),
                "cxx_compiler": _file_identity(str(compiler_executable)),
                "cmake_cache_sha256": _sha256_file(cache),
            }
        expected_abis = self.record["options"]["abis"]
        if set(by_abi) != set(expected_abis):
            raise AcceptanceError("resolved_native_toolchain_incomplete")
        if any(item["cmake_revision"] != self.record["toolchain"]["android"]["cmake_version"] for item in by_abi.values()):
            raise AcceptanceError("resolved_cmake_version_mismatch")
        return {"abis": [by_abi[abi] for abi in expected_abis]}

    def _parse_run_result(self, stdout: str, stderr: str) -> dict[str, Any] | None:
        result = _extract_json(stdout, stderr, "run")
        if result is None:
            return None
        steps = result.get("steps")
        if not isinstance(steps, list):
            return None
        names: list[dict[str, Any]] = []
        installed = False
        launched = False
        install_entries = 0
        launch_entries = 0
        for item in steps:
            if not isinstance(item, dict) or item.get("name") not in {"install", "launch"}:
                continue
            if item["name"] == "install":
                install_entries += 1
            else:
                launch_entries += 1
            status = item.get("status")
            exit_code = item.get("exit_code")
            succeeded = status in {"success", "succeeded"} and exit_code == 0
            names.append({"name": item["name"], "status": "pass" if succeeded else "fail"})
            if item["name"] == "install":
                installed = succeeded
            elif item["name"] == "launch":
                launched = succeeded
        return {
            "status": result.get("status") if result.get("status") in {"succeeded", "failed", "blocked", "timed_out"} else "unknown",
            "exit_code": result.get("exit_code") if isinstance(result.get("exit_code"), int) else None,
            "steps": names,
            "installed_by_run": installed,
            "launched_by_run": launched,
            "accepted": (
                result.get("status") == "succeeded"
                and result.get("exit_code") == 0
                and install_entries == 1
                and launch_entries == 1
                and installed
                and launched
            ),
        }

    def _target_preflight(self) -> dict[str, Any]:
        devices = _run_bounded(
            [self.adb, "devices", "-l"], timeout_seconds=15, cwd=str(self.project), env=self.environment
        )
        if devices.timed_out or devices.returncode != 0:
            raise AcceptanceError("adb_target_query_failed", devices.returncode)
        matches = []
        for line in devices.stdout.splitlines()[1:]:
            fields = line.split()
            if fields and fields[0] == self.device:
                matches.append(fields[1] if len(fields) > 1 else "")
        if len(matches) != 1 or matches[0] != "device":
            raise AcceptanceError("selected_target_not_unique_and_ready")
        packages = _run_bounded(
            [
                self.adb,
                "-s",
                self.device,
                "shell",
                "pm",
                "list",
                "packages",
                self.record["project"]["app_id"],
            ],
            timeout_seconds=15,
            cwd=str(self.project),
            env=self.environment,
        )
        if packages.timed_out or packages.returncode != 0:
            raise AcceptanceError("selected_package_state_unknown", packages.returncode)
        exact = f"package:{self.record['project']['app_id']}"
        if exact in {line.strip() for line in packages.stdout.splitlines()}:
            raise AcceptanceError("generated_package_already_installed")
        return {"target_state": "device", "generated_package_initial_state": "absent"}

    def _parse_plan_result(self, stdout: str, stderr: str, operation: str) -> dict[str, Any]:
        result = _extract_json(stdout, stderr, operation)
        if result is None or result.get("status") != "planned" or result.get("exit_code") != 0:
            raise AcceptanceError(f"{operation}_plan_invalid")
        return _safe_result_summary(result, operation)

    def _wait_for_app_pid(self, timeout_seconds: float = 15) -> str:
        deadline = time.monotonic() + timeout_seconds
        while True:
            remaining = deadline - time.monotonic()
            if remaining <= 0:
                raise AcceptanceError("app_process_not_uniquely_available")
            process = _run_bounded(
                [self.adb, "-s", self.device, "shell", "pidof", self.record["project"]["app_id"]],
                timeout_seconds=min(5, remaining),
                cwd=str(self.project),
                env=self.environment,
            )
            pids = re.findall(r"(?<!\d)[1-9][0-9]{0,8}(?!\d)", process.stdout.strip())
            if process.timed_out:
                raise AcceptanceError("app_process_not_uniquely_available")
            if process.returncode == 0 and len(pids) == 1:
                return pids[0]
            # Android's `pidof` exits with status 1 and no output while the
            # process is not running yet. Treat that as a transient miss, but
            # keep transport/command errors and ambiguous output fatal.
            if process.returncode not in {0, 1} or process.stderr.strip() or pids:
                raise AcceptanceError("app_process_not_uniquely_available")
            remaining = deadline - time.monotonic()
            if remaining <= 0:
                raise AcceptanceError("app_process_not_uniquely_available")
            time.sleep(min(0.25, remaining))

    def _logs_plan(self) -> dict[str, Any]:
        step = _record_step(self.record, "desktop_logs_plan")
        if step["status"] == "pass":
            # A PID is transient. Rebuild the CLI plan whenever logs are retried.
            step["status"] = "not_run"
        self._current_pid = self._wait_for_app_pid()
        command = [
            self.mix,
            "desktop.logs",
            "--os",
            "android",
            "--device",
            self.device,
            "--pid",
            self._current_pid,
            "--lines",
            "256",
            "--max-bytes",
            "262144",
            "--timeout-seconds",
            "30",
            "--plan",
        ]
        captured = _run_bounded(
            command,
            max_bytes_per_stream=MAX_CAPTURE_BYTES,
            timeout_seconds=self.timeout_seconds,
            cwd=str(self.project),
            env=self.environment,
        )
        if captured.timed_out or captured.returncode != 0:
            raise AcceptanceError("desktop_logs_plan_command_failed", captured.returncode)
        plan_summary = self._parse_plan_result(captured.stdout, captured.stderr, "logs")
        return {"cli_plan": plan_summary, "pid_resolved": True}

    def _retrieve_logs(self) -> dict[str, Any]:
        started = time.monotonic()
        deadline = started + 30
        attempt_count = 0
        while True:
            attempt_count += 1
            # Refresh the ephemeral PID for each poll; never write it to the record.
            remaining = deadline - time.monotonic()
            if remaining <= 0:
                raise AcceptanceError("liveview_log_marker_missing")
            pid = self._wait_for_app_pid(timeout_seconds=min(15, remaining))
            remaining = deadline - time.monotonic()
            if remaining <= 0:
                raise AcceptanceError("liveview_log_marker_missing")
            log_timeout_seconds = min(8, max(1, int(remaining)))
            captured = _run_bounded(
                [
                    self.mix,
                    "desktop.logs",
                    "--os",
                    "android",
                    "--device",
                    self.device,
                    "--pid",
                    pid,
                    "--lines",
                    "256",
                    "--max-bytes",
                    "262144",
                    "--timeout-seconds",
                    str(log_timeout_seconds),
                ],
                max_bytes_per_stream=MAX_CAPTURE_BYTES,
                timeout_seconds=min(12, remaining),
                cwd=str(self.project),
                env=self.environment,
            )
            result = _extract_json(captured.stdout, captured.stderr, "logs")
            if captured.timed_out and time.monotonic() >= deadline:
                raise AcceptanceError("liveview_log_marker_missing")
            if captured.timed_out or captured.returncode != 0 or result is None:
                raise AcceptanceError("desktop_logs_failed", captured.returncode)
            records = result.get("log_records")
            if result.get("status") != "succeeded" or not isinstance(records, list):
                raise AcceptanceError("desktop_logs_result_invalid", result.get("exit_code"))
            messages = [
                item.get("message", "")
                for item in records
                if isinstance(item, dict) and isinstance(item.get("message"), str)
            ]
            marker = any(
                "DESKTOP_SMOKE_LIVEVIEW_WEBVIEW_EVENT_ACCEPTED" in message
                for message in messages
            )
            if marker:
                break
            remaining = deadline - time.monotonic()
            if remaining <= 0:
                raise AcceptanceError("liveview_log_marker_missing")
            time.sleep(min(0.5, remaining))
        sanitizer = result.get("sanitizer_summary")
        safe_sanitizer: dict[str, int] = {}
        if isinstance(sanitizer, dict):
            for key in ("records_seen", "records_kept", "redacted_count"):
                value = sanitizer.get(key)
                if isinstance(value, int) and not isinstance(value, bool) and value >= 0:
                    safe_sanitizer[key] = value
        output = result.get("output_summary")
        safe_output: dict[str, Any] = {}
        if isinstance(output, dict):
            for key in ("output_bytes", "output_lines"):
                value = output.get(key)
                if isinstance(value, int) and not isinstance(value, bool) and value >= 0:
                    safe_output[key] = value
            if isinstance(output.get("truncated"), bool):
                safe_output["truncated"] = output["truncated"]
        return {
            "status": "succeeded",
            "log_record_count": len(records),
            "smoke_event_marker_present": marker,
            "log_fetch_attempts": attempt_count,
            "log_marker_wait_ms": round((time.monotonic() - started) * 1000),
            "sanitizer_summary": safe_sanitizer,
            "output_summary": safe_output,
            "raw_logs_persisted": False,
        }

    def _cleanup_target(self) -> dict[str, Any]:
        package = self.record["project"]["app_id"]
        stopped = _run_bounded(
            [self.adb, "-s", self.device, "shell", "am", "force-stop", package],
            timeout_seconds=15,
            cwd=str(self.project),
            env=self.environment,
        )
        if stopped.timed_out or stopped.returncode != 0:
            raise AcceptanceError("target_force_stop_failed", stopped.returncode)
        removed = _run_bounded(
            [self.adb, "-s", self.device, "uninstall", package],
            timeout_seconds=30,
            cwd=str(self.project),
            env=self.environment,
        )
        if removed.timed_out or removed.returncode != 0:
            raise AcceptanceError("target_uninstall_failed", removed.returncode)
        check = _run_bounded(
            [self.adb, "-s", self.device, "shell", "pm", "list", "packages", package],
            timeout_seconds=15,
            cwd=str(self.project),
            env=self.environment,
        )
        if check.timed_out or check.returncode != 0:
            raise AcceptanceError("target_cleanup_verification_failed", check.returncode)
        exact = f"package:{package}"
        if exact in {line.strip() for line in check.stdout.splitlines()}:
            raise AcceptanceError("target_package_remains_installed")
        return {"owned_install": "removed_and_verified_absent"}


    def local_step(
        self, name: str, action: Callable[[], dict[str, Any] | None]
    ) -> bool:
        step = _record_step(self.record, name)
        if step["status"] == "pass":
            return True
        attempt = {"started_at": _utc_now(), "status": "running"}
        step["status"] = "running"
        step["attempts"].append(attempt)
        self.record["status"] = "running"
        self.record["failure"] = None
        self.save()
        started = time.monotonic()
        try:
            result = action() or {}
            outcome = {"status": "pass", "result": result}
        except SmokeFailure:
            outcome = {
                "status": "fail",
                "failure_code": "liveview_fixture_contract_invalid",
            }
        except AcceptanceError as error:
            outcome = {"status": "fail", "failure_code": error.code}
            if error.exit_code is not None:
                outcome["exit_code"] = error.exit_code
        except (OSError, ValueError, KeyError, json.JSONDecodeError):
            outcome = {"status": "fail", "failure_code": "local_validation_failed"}
        duration = round((time.monotonic() - started) * 1000)
        outcome["duration_ms"] = duration
        outcome["finished_at"] = _utc_now()
        attempt.update(outcome)
        step["status"] = outcome["status"]
        step["duration_ms"] = duration
        if "result" in outcome:
            step["result"] = outcome["result"]
        if outcome["status"] != "pass":
            self.record["status"] = "failed"
            self.record["failure"] = {"stage": name, "code": outcome["failure_code"]}
        self.save()
        print(f"{outcome['status'].upper()} {name} ({duration} ms)")
        return outcome["status"] == "pass"


class AcceptanceLock:
    """Serialize this workflow across terminals without storing process details."""

    def __init__(self) -> None:
        self.path = Path(tempfile.gettempdir()) / "desktop_setup_fresh_app_acceptance.lock"
        self.handle = None

    def __enter__(self):
        self.handle = self.path.open("a+")
        os.chmod(self.path, 0o600)
        try:
            fcntl.flock(self.handle.fileno(), fcntl.LOCK_EX | fcntl.LOCK_NB)
        except BlockingIOError:
            self.handle.close()
            self.handle = None
            raise AcceptanceError("another_fresh_app_acceptance_is_running") from None
        return self

    def __exit__(self, _type, _value, _traceback):
        if self.handle is not None:
            fcntl.flock(self.handle.fileno(), fcntl.LOCK_UN)
            self.handle.close()
        return False


def _validate_arguments(
    args: argparse.Namespace, parser: argparse.ArgumentParser
) -> tuple[Path, Path, list[str], Path | None]:
    if not ADB_DEVICE.fullmatch(args.device):
        parser.error("--device must be an explicit valid ADB target identifier")
    abis = [value.strip() for value in args.abis.split(",") if value.strip()]
    if not abis or len(set(abis)) != len(abis) or any(value not in ABI_SET for value in abis):
        parser.error("--abis must be a non-empty comma-separated unique supported ABI list")
    manifest = args.runtime_manifest.expanduser().resolve()
    source_root = args.runtime_source_root.expanduser().resolve()
    shared_lock = args.shared_lock_from.expanduser().resolve() if args.shared_lock_from else None
    if shared_lock is not None:
        try:
            lock_stat = shared_lock.lstat()
        except OSError:
            parser.error("shared dependency lock must be an existing regular file")
        if not stat.S_ISREG(lock_stat.st_mode) or stat.S_ISLNK(lock_stat.st_mode):
            parser.error("shared dependency lock must be an existing regular file")
        if args.database != "sqlite":
            parser.error("--shared-lock-from can only be used with --database sqlite")
    if not manifest.is_file() or not source_root.is_dir():
        parser.error("runtime manifest and source root must already exist")
    if not re.fullmatch(r"\d+\.\d+\.\d+", args.expected_elixir):
        parser.error("--expected-elixir must be a full semantic version")
    if not re.fullmatch(r"\d+\.\d+\.\d+", args.expected_otp):
        parser.error("--expected-otp must be a full semantic version")
    if args.timeout_seconds < 30:
        parser.error("--timeout-seconds must be at least 30")
    return manifest, source_root, abis, shared_lock


def _validate_resume(
    run_dir: Path,
    record: dict[str, Any],
    manifest: Path,
    source_root: Path,
    device: str,
    abis: list[str],
    mix: str,
    adb: str,
    expected_elixir: str,
    expected_otp: str,
    database: str,
    shared_lock_sha256: str | None,
) -> None:
    try:
        run_stat = run_dir.lstat()
        record_path = run_dir / RECORD_NAME
        record_stat = record_path.lstat()
    except OSError:
        raise AcceptanceError("private_resume_record_unavailable") from None
    if (
        stat.S_ISLNK(run_stat.st_mode)
        or not stat.S_ISDIR(run_stat.st_mode)
        or run_stat.st_uid != os.getuid()
        or stat.S_IMODE(run_stat.st_mode) & 0o077
        or stat.S_ISLNK(record_stat.st_mode)
        or not stat.S_ISREG(record_stat.st_mode)
        or record_stat.st_uid != os.getuid()
        or stat.S_IMODE(record_stat.st_mode) & 0o077
    ):
        raise AcceptanceError("private_resume_permissions_invalid")
    if record.get("schema_version") != SCHEMA_VERSION or record.get("operation") != "fresh_app_acceptance":
        raise AcceptanceError("unsupported_resume_record")
    if record.get("mode") != "actual" or record.get("status") == "succeeded":
        raise AcceptanceError("record_is_not_resumable")
    options = record.get("options", {})
    if (
        options.get("device_fingerprint_sha256") != _sha256_bytes(device.encode("utf-8"))
        or options.get("runtime_manifest_sha256") != _sha256_file(manifest)
        or options.get("runtime_source_root_binding_sha256")
        != _runtime_source_fingerprint(manifest, source_root)
        or options.get("abis") != abis
        or options.get("database") != database
        or options.get("shared_dependency_lock_sha256") != shared_lock_sha256
        or options.get("expected_elixir") != expected_elixir
        or options.get("expected_otp") != expected_otp
    ):
        raise AcceptanceError("resume_inputs_changed")
    try:
        current_runtime_artifacts = _runtime_artifact_identities(manifest, source_root)
    except AcceptanceError as error:
        raise AcceptanceError(error.code) from None
    if current_runtime_artifacts != record.get("runtime", {}).get("source_artifacts"):
        raise AcceptanceError("runtime_source_artifact_provenance_changed")
    if record.get("source") != _source_identity():
        raise AcceptanceError("desktop_setup_source_changed")

    project_dir = run_dir / record.get("project", {}).get("directory_name", "")
    failed = record.get("failure")
    if isinstance(failed, dict) and failed.get("stage") in {
        "desktop_new",
        "install_liveview_fixture",
    } and project_dir.exists():
        raise AcceptanceError("partial_generated_project_requires_new_run")
    if any(step.get("status") == "running" for step in record.get("steps", [])):
        raise AcceptanceError("interrupted_step_outcome_unknown")

    if project_dir.exists():
        fixture_step = _record_step(record, "install_liveview_fixture")
        if fixture_step["status"] == "pass":
            owner_path = project_dir / OWNER_NAME
            try:
                owner = json.loads(owner_path.read_text(encoding="utf-8"))
            except (OSError, json.JSONDecodeError):
                raise AcceptanceError("project_ownership_unconfirmed") from None
            if owner != {"run_id": record.get("run_id"), "schema_version": SCHEMA_VERSION}:
                raise AcceptanceError("project_ownership_mismatch")
            expected_source = record.get("project", {}).get("source_sha256")
            if expected_source and _project_source_sha256(project_dir) != expected_source:
                raise AcceptanceError("project_source_changed")
        lock_hash = record.get("project", {}).get("mix_lock_sha256")
        if lock_hash and (
            not (project_dir / "mix.lock").is_file()
            or _sha256_file(project_dir / "mix.lock") != lock_hash
        ):
            raise AcceptanceError("mix_lock_changed")
        for name, relative in (
            ("app_zip", "native/android/app/src/main/assets/app.zip"),
            ("apk", "native/android/app/build/outputs/apk/debug/app-debug.apk"),
        ):
            expected = record.get("artifacts", {}).get(name)
            if expected:
                artifact = project_dir / relative
                if not artifact.is_file() or _sha256_file(artifact) != expected.get("sha256"):
                    raise AcceptanceError(f"{name}_changed")

    run_step = _record_step(record, "desktop_run")
    if run_step["status"] == "fail" and record.get("install_ownership") != "owned":
        app_id = record.get("project", {}).get("app_id")
        if app_id:
            check = _run_bounded(
                [adb, "-s", device, "shell", "pm", "list", "packages", app_id],
                timeout_seconds=15,
                cwd=str(project_dir) if project_dir.is_dir() else str(ROOT),
                env=_command_environment(expected_elixir),
            )
            package_line = f"package:{app_id}"
            if check.timed_out or check.returncode != 0 or package_line in {
                line.strip() for line in check.stdout.splitlines()
            }:
                raise AcceptanceError("target_install_state_unknown")

    baseline_step = _record_step(record, "desktop_baseline")
    if baseline_step["status"] == "fail":
        app_id = record.get("project", {}).get("app_id")
        if app_id:
            check = _run_bounded(
                [adb, "-s", device, "shell", "pm", "list", "packages", app_id],
                timeout_seconds=15,
                cwd=str(project_dir) if project_dir.is_dir() else str(ROOT),
                env=_command_environment(expected_elixir),
            )
            package_line = f"package:{app_id}"
            if check.timed_out or check.returncode != 0:
                raise AcceptanceError("baseline_install_state_unknown")
            installed = package_line in {line.strip() for line in check.stdout.splitlines()}
            ownership = record.get("install_ownership")
            if installed and ownership != "baseline_owned":
                raise AcceptanceError("baseline_install_ownership_unconfirmed")
            if not installed and ownership in {"baseline_owned", "unknown"}:
                record["install_ownership"] = "not_started"

    if record.get("toolchain"):
        try:
            versions = _inspect_toolchain(mix, expected_elixir, expected_otp)
        except (ToolchainMismatch, OSError, subprocess.SubprocessError):
            raise AcceptanceError("toolchain_mismatch_on_resume") from None
        current = _toolchain_identity(versions)
        expected = {key: value for key, value in record["toolchain"].items() if key != "android"}
        if current != expected:
            raise AcceptanceError("toolchain_provenance_changed")
        if "android" in record["toolchain"]:
            expected_android = record["toolchain"]["android"]
            expected_resolved_native = expected_android.get("resolved_native_build")
            runner = AcceptanceRunner(
                run_dir,
                record,
                mix,
                adb,
                device,
                manifest,
                source_root,
                900,
                expected_elixir,
            )
            try:
                current_android = runner._native_toolchain_preflight()
            except (AcceptanceError, OSError, subprocess.SubprocessError):
                raise AcceptanceError("android_toolchain_unavailable_on_resume") from None
            expected_android_base = {
                key: value for key, value in expected_android.items() if key != "resolved_native_build"
            }
            if current_android != expected_android_base:
                raise AcceptanceError("android_toolchain_provenance_changed")
            if expected_resolved_native is not None:
                try:
                    current_resolved_native = runner._resolved_native_build_toolchain()
                except (AcceptanceError, OSError, subprocess.SubprocessError):
                    raise AcceptanceError("resolved_native_toolchain_unavailable_on_resume") from None
                if current_resolved_native != expected_resolved_native:
                    raise AcceptanceError("resolved_native_toolchain_provenance_changed")
                record["toolchain"]["android"]["resolved_native_build"] = expected_resolved_native


def _write_initial_record(run_dir: Path, record: dict[str, Any]) -> None:
    run_dir.mkdir(mode=0o700, parents=False, exist_ok=False)
    _private_write(run_dir / RECORD_NAME, record)


def main(argv: list[str] | None = None) -> int:
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--device", required=True, help="explicit ADB target; only its hash is recorded")
    parser.add_argument("--runtime-manifest", type=Path, required=True)
    parser.add_argument("--runtime-source-root", type=Path, required=True)
    parser.add_argument(
        "--database",
        choices=("none", "sqlite"),
        default="none",
        help="fresh app database profile (SQLite requires an Exqlite runtime manifest)",
    )
    parser.add_argument(
        "--shared-lock-from",
        type=Path,
        help="seed a SQLite app with a lockfile that pins its shared dependencies to the comparison app",
    )
    parser.add_argument("--abis", default="arm64-v8a")
    parser.add_argument("--output-dir", type=Path)
    parser.add_argument("--resume", type=Path, help="resume this existing private run directory")
    parser.add_argument("--plan", action="store_true", help="write a plan; all execution stages remain not_run")
    parser.add_argument("--timeout-seconds", type=int, default=900)
    parser.add_argument("--expected-elixir", default=DEFAULT_EXPECTED_ELIXIR)
    parser.add_argument("--expected-otp", default=DEFAULT_EXPECTED_OTP)
    args = parser.parse_args(argv)
    if bool(args.resume) == bool(args.output_dir):
        parser.error("provide exactly one of --output-dir or --resume")
    if args.resume and args.plan:
        parser.error("--plan cannot be combined with --resume")
    manifest, source_root, abis, shared_lock = _validate_arguments(args, parser)
    shared_lock_sha256 = _sha256_file(shared_lock) if shared_lock is not None else None
    output_dir = args.output_dir.expanduser().resolve() if args.output_dir else args.resume.expanduser().resolve()
    mix = shutil.which("mix")
    adb = shutil.which("adb")
    if mix is None:
        parser.error("mix was not found in PATH")
    if adb is None and not args.plan:
        parser.error("adb was not found in PATH")

    if args.plan:
        if output_dir.exists():
            parser.error("--output-dir already exists; refusing to overwrite")
        if not output_dir.parent.is_dir():
            parser.error("--output-dir parent must already exist")
        run_id = uuid.uuid4().hex[:12]
        try:
            record = _new_record(
                run_id,
                args.device,
                manifest,
                source_root,
                abis,
                args.expected_elixir,
                args.expected_otp,
                "plan",
                args.database,
                shared_lock_sha256,
            )
        except (AcceptanceError, OSError, ValueError) as error:
            parser.error(error.code if isinstance(error, AcceptanceError) else "runtime_source_preflight_failed")
        try:
            _write_initial_record(output_dir, record)
        except OSError:
            parser.error("could not create private acceptance record")
        print(f"Plan written: {output_dir / RECORD_NAME}")
        return 0

    record: dict[str, Any] | None = None
    workflow_started = False
    complete = False
    try:
        with AcceptanceLock():
            if args.resume:
                try:
                    loaded_record = json.loads(
                        (output_dir / RECORD_NAME).read_text(encoding="utf-8")
                    )
                except (OSError, json.JSONDecodeError):
                    raise AcceptanceError("resume_record_missing_or_invalid") from None
                if not isinstance(loaded_record, dict):
                    raise AcceptanceError("resume_record_missing_or_invalid")
                record = loaded_record
                _validate_resume(
                    output_dir,
                    record,
                    manifest,
                    source_root,
                    args.device,
                    abis,
                    mix,
                    adb or "adb",
                    args.expected_elixir,
                    args.expected_otp,
                    args.database,
                    shared_lock_sha256,
                )
                record["resume_count"] = int(record.get("resume_count", 0)) + 1
                record["last_resumed_at"] = _utc_now()
            else:
                if output_dir.exists():
                    raise AcceptanceError("output_directory_already_exists")
                if not output_dir.parent.is_dir():
                    raise AcceptanceError("output_directory_parent_missing")
                run_id = uuid.uuid4().hex[:12]
                record = _new_record(
                    run_id,
                    args.device,
                    manifest,
                    source_root,
                    abis,
                    args.expected_elixir,
                    args.expected_otp,
                    "actual",
                    args.database,
                    shared_lock_sha256,
                )
                try:
                    _write_initial_record(output_dir, record)
                except OSError:
                    raise AcceptanceError("could_not_create_private_acceptance_record") from None

            runner = AcceptanceRunner(
                output_dir,
                record,
                mix,
                adb or "adb",
                args.device,
                manifest,
                source_root,
                args.timeout_seconds,
                args.expected_elixir,
                shared_lock,
            )
            workflow_started = True
            complete = runner.workflow()
    except AcceptanceError as error:
        if record is not None and workflow_started:
            record["status"] = "blocked"
            record["failure"] = {"stage": "concurrency_or_preflight", "code": error.code}
            record["updated_at"] = _utc_now()
            _private_write(output_dir / RECORD_NAME, record)
        print(f"Blocked: {error.code}", file=sys.stderr)
        return 2
    except BaseException:
        if record is None or not workflow_started:
            raise
        record["status"] = "interrupted"
        record["updated_at"] = _utc_now()
        _private_write(output_dir / RECORD_NAME, record)
        print("Interrupted; inspect the current step before resuming.", file=sys.stderr)
        return 2

    if complete:
        print(f"Acceptance succeeded: {output_dir / RECORD_NAME}")
        return 0
    failure = record.get("failure") or {"stage": "unknown", "code": "workflow_failed"}
    print(f"Acceptance failed at {failure['stage']}: {failure['code']}", file=sys.stderr)
    print(f"Resume with --resume {output_dir}", file=sys.stderr)
    return 1


if __name__ == "__main__":
    raise SystemExit(main())
