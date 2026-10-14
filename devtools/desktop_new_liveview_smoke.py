#!/usr/bin/env python3
"""Generate a fresh Phoenix app and run one host LiveView acceptance path.

The disposable app is created by the repository's current ``mix desktop.new``
task. A small LiveView route and test are added as acceptance fixtures before
the normal dependency, compile, test, and desktop.build commands. Each command
runs against that same generated project; raw command output is not persisted.
"""

from __future__ import annotations

import argparse
import hashlib
import json
import os
import re
import shutil
import signal
import subprocess
import sys
import tempfile
import time
import zipfile
from datetime import datetime, timezone
from pathlib import Path
from typing import Any


ROOT = Path(__file__).resolve().parents[1]
FIXTURE_ROOT = ROOT / "devtools" / "fixtures" / "desktop_new_liveview_smoke"
APP_NAME = "desktop_host_smoke"
APP_MODULE = "DesktopHostSmoke"
APP_SLUG = "desktop_host_smoke"
DEFAULT_EXPECTED_ELIXIR = "1.19.5"
DEFAULT_EXPECTED_OTP = "28.3.1"
REDACT_ASSIGNMENT = re.compile(
    r"\b(cookie|token|password|passwd|secret|api[_-]?key|authorization|auth)"
    r"(\s*[:=]\s*)([^\s,;]+)",
    re.IGNORECASE,
)


class SmokeFailure(RuntimeError):
    def __init__(self, message: str, step: dict[str, Any] | None = None):
        super().__init__(message)
        self.step = step


class ToolchainMismatch(ValueError):
    """Raised before generation when the active toolchain differs from the expected one."""


def _expected_toolchain() -> tuple[str, str, str]:
    """Return this smoke's pinned defaults; CLI flags are the only overrides."""
    return DEFAULT_EXPECTED_ELIXIR, DEFAULT_EXPECTED_OTP, "script defaults"


def _command_environment(expected_elixir: str) -> dict[str, str]:
    environment = os.environ.copy()
    for inherited_mix_setting in ("MIX_ENV", "MIX_TARGET", "MIX_BUILD_PATH", "MIX_TARGET_ARCH"):
        environment.pop(inherited_mix_setting, None)

    archive_paths = (environment.get("MIX_HOME", ""), environment.get("MIX_ARCHIVES", ""))
    versioned_homes = [
        version
        for path in archive_paths
        for version in re.findall(
            r"(?:^|/)elixir/(\d+\.\d+\.\d+)(?:-otp-\d+)?(?:/|$)", path
        )
    ]
    if any(version != expected_elixir for version in versioned_homes):
        # mise can leave another Elixir install's compiled Hex archive in the
        # environment even when PATH selects the requested toolchain.
        environment.pop("MIX_HOME", None)
        environment.pop("MIX_ARCHIVES", None)

    return environment


def _assert_toolchain_matches(
    mix_output: str,
    elixir_output: str,
    erlang_executable: Path,
    expected_elixir: str,
    expected_otp: str,
) -> dict[str, str]:
    mix_match = re.search(r"^Mix\s+(\d+\.\d+\.\d+)\b", mix_output, re.MULTILINE)
    elixir_match = re.search(r"^Elixir\s+(\d+\.\d+\.\d+)\b", elixir_output, re.MULTILINE)
    otp_match = re.search(r"^Erlang/OTP\s+(\d+)\b", elixir_output, re.MULTILINE)
    otp_path_match = re.search(
        r"(?:^|/)erlang/(\d+\.\d+\.\d+)(?:/|$)", str(erlang_executable.resolve())
    )

    if not mix_match or not elixir_match or not otp_match or not otp_path_match:
        raise ToolchainMismatch("Could not positively identify Mix, Elixir, and Erlang/OTP versions.")

    mix_version = mix_match.group(1)
    elixir_version = elixir_match.group(1)
    otp_major = otp_match.group(1)
    otp_version = otp_path_match.group(1)

    if mix_version != elixir_version:
        raise ToolchainMismatch("Mix and Elixir resolve to different versions.")
    if elixir_version != expected_elixir:
        raise ToolchainMismatch(
            f"Expected Elixir/Mix {expected_elixir}, found {elixir_version}."
        )
    if otp_major != expected_otp.split(".", 1)[0] or otp_version != expected_otp:
        raise ToolchainMismatch(f"Expected Erlang/OTP {expected_otp}, found {otp_version}.")

    return {"mix": mix_version, "elixir": elixir_version, "otp": otp_version}


def _inspect_toolchain(mix: str, expected_elixir: str, expected_otp: str) -> dict[str, str]:
    elixir = shutil.which("elixir")
    erlang = shutil.which("erl")
    if elixir is None or erlang is None:
        raise ToolchainMismatch("mix, elixir, and erl must all resolve in PATH.")

    environment = _command_environment(expected_elixir)

    outputs = []
    for executable in (mix, elixir):
        try:
            result = subprocess.run(
                [executable, "--version"],
                cwd=ROOT,
                env=environment,
                capture_output=True,
                text=True,
                timeout=15,
                check=False,
            )
        except (OSError, subprocess.TimeoutExpired) as error:
            raise ToolchainMismatch("Could not inspect the active Elixir toolchain.") from error
        if result.returncode != 0:
            raise ToolchainMismatch("The active Elixir toolchain version command failed.")
        outputs.append(result.stdout + "\n" + result.stderr)

    versions = _assert_toolchain_matches(
        outputs[0], outputs[1], Path(erlang), expected_elixir, expected_otp
    )
    return versions


def _safe_tail(capture: str, limit: int = 12_000) -> str:
    lines = capture.splitlines()[-80:]
    tail = "\n".join(lines)[-limit:]
    return REDACT_ASSIGNMENT.sub(r"\1\2<redacted>", tail)


def _run(
    name: str,
    command: list[str],
    cwd: Path,
    steps: list[dict[str, Any]],
    timeout_seconds: int = 600,
    expected_elixir: str = DEFAULT_EXPECTED_ELIXIR,
) -> subprocess.CompletedProcess[str]:
    started = datetime.now(timezone.utc).isoformat()
    start_time = time.monotonic()
    environment = _command_environment(expected_elixir)

    process = subprocess.Popen(
        command,
        cwd=cwd,
        env=environment,
        stdout=subprocess.PIPE,
        stderr=subprocess.PIPE,
        text=True,
        start_new_session=(os.name == "posix"),
    )

    try:
        stdout, stderr = process.communicate(timeout=timeout_seconds)
    except subprocess.TimeoutExpired:
        if os.name == "posix":
            try:
                os.killpg(process.pid, signal.SIGTERM)
            except ProcessLookupError:
                pass
        else:
            process.terminate()

        try:
            stdout, stderr = process.communicate(timeout=3)
        except subprocess.TimeoutExpired:
            if os.name == "posix":
                try:
                    os.killpg(process.pid, signal.SIGKILL)
                except ProcessLookupError:
                    pass
            else:
                process.kill()
            stdout, stderr = process.communicate()

        step = {
            "name": name,
            "command": command,
            "started_at": started,
            "duration_ms": round((time.monotonic() - start_time) * 1000),
            "status": "timed_out",
            "timeout_seconds": timeout_seconds,
            "exit_code": process.returncode,
        }
        steps.append(step)
        raise SmokeFailure(
            f"{name} timed out after {timeout_seconds}s.\n{_safe_tail(stderr or stdout)}",
            step,
        )

    duration_ms = round((time.monotonic() - start_time) * 1000)
    step = {
        "name": name,
        "command": command,
        "started_at": started,
        "finished_at": datetime.now(timezone.utc).isoformat(),
        "duration_ms": duration_ms,
        "status": "passed" if process.returncode == 0 else "failed",
        "exit_code": process.returncode,
    }
    steps.append(step)
    print(f"{'PASS' if process.returncode == 0 else 'FAIL'} {name} ({duration_ms} ms)")

    if process.returncode != 0:
        raise SmokeFailure(
            f"{name} failed with exit {process.returncode}.\n{_safe_tail(stderr or stdout)}",
            step,
        )

    return subprocess.CompletedProcess(command, process.returncode, stdout, stderr)


def _write_record(path: Path, record: dict[str, Any]) -> None:
    temporary = path.with_suffix(".json.tmp")
    temporary.write_text(json.dumps(record, indent=2, sort_keys=True) + "\n", encoding="utf-8")
    os.chmod(temporary, 0o600)
    os.replace(temporary, path)
    os.chmod(path, 0o600)


def _install_fixtures(
    project: Path, app_slug: str = APP_SLUG, app_module: str = APP_MODULE
) -> None:
    router_path = project / "lib" / f"{app_slug}_web" / "router.ex"
    router = router_path.read_text(encoding="utf-8")
    # Make the generated app open the smoke LiveView directly in its WebView.
    anchor = '    get "/", PageController, :home\n'
    route = '    live "/", HostSmokeLive\n'

    if router.count(anchor) != 1:
        raise SmokeFailure("Fresh desktop.new router did not contain the expected root route.")

    router_path.write_text(router.replace(anchor, route, 1), encoding="utf-8")

    page_test_path = project / "test" / f"{app_slug}_web" / "controllers" / "page_controller_test.exs"
    page_test = page_test_path.read_text(encoding="utf-8")
    generated_page_assertion = '"Peace of mind from prototype to production"'
    smoke_page_assertion = '~s|id="count-value">0</span>|'

    if page_test.count(generated_page_assertion) != 1:
        raise SmokeFailure("Fresh desktop.new page test did not contain the expected default-page assertion.")

    page_test_path.write_text(
        page_test.replace(generated_page_assertion, smoke_page_assertion, 1), encoding="utf-8"
    )

    app_js_path = project / "assets" / "js" / "app.js"
    app_js = app_js_path.read_text(encoding="utf-8")
    live_socket_anchor = 'const liveSocket = new LiveSocket("/live", Socket, {\n'
    hooks_anchor = "  hooks: {...colocatedHooks},"
    hooks = """const DesktopSmokeHooks = {
  HostSmoke: {
    mounted() {
      if (this.el.dataset.sent === "true") return
      this.el.dataset.sent = "true"
      this.pushEvent("smoke_webview_event", {}, response => {
        this.el.dataset.acknowledged = String(response.accepted === true)
      })
    }
  }
}

"""
    accessibility_sync = """const syncDesktopSmokeAccessibility = () => {
  const status = document.getElementById("host-smoke-webview-event-status")
  const count = document.getElementById("count-value")
  if (status && count && window.DesktopSmokeAccessibility) {
    window.DesktopSmokeAccessibility.updateSmokeAccessibility(
      status.innerText.trim(),
      count.textContent.trim()
    )
  }
}

const installSmokeAccessibilityObserver = () => {
  const root = document.getElementById("host-smoke")
  if (!root) return
  new MutationObserver(syncDesktopSmokeAccessibility).observe(root, {
    childList: true,
    characterData: true,
    subtree: true,
  })
  syncDesktopSmokeAccessibility()
}
if (document.readyState === "loading") {
  document.addEventListener("DOMContentLoaded", installSmokeAccessibilityObserver, {once: true})
} else {
  installSmokeAccessibilityObserver()
}

"""

    if app_js.count(live_socket_anchor) != 1 or app_js.count(hooks_anchor) != 1:
        raise SmokeFailure("Fresh desktop.new assets did not contain the expected LiveSocket setup.")

    app_js = app_js.replace(live_socket_anchor, hooks + accessibility_sync + live_socket_anchor, 1)
    app_js_path.write_text(
        app_js.replace(
            hooks_anchor,
            "  hooks: {...DesktopSmokeHooks, ...colocatedHooks},",
            1,
        ),
        encoding="utf-8",
    )

    _install_android_accessibility_probes(project)

    live_module = project / "lib" / f"{app_slug}_web" / "live" / "host_smoke_live.ex"
    live_module.parent.mkdir(parents=True, exist_ok=True)
    live_source = (FIXTURE_ROOT / "host_smoke_live.ex").read_text(encoding="utf-8")
    live_module.write_text(
        live_source.replace(f"{APP_MODULE}Web", f"{app_module}Web"), encoding="utf-8"
    )

    live_test = project / "test" / f"{app_slug}_web" / "live" / "host_smoke_live_test.exs"
    live_test.parent.mkdir(parents=True, exist_ok=True)
    test_source = (FIXTURE_ROOT / "host_smoke_live_test.exs").read_text(encoding="utf-8")
    live_test.write_text(
        test_source.replace(f"{APP_MODULE}Web", f"{app_module}Web"), encoding="utf-8"
    )


def _install_android_accessibility_probes(project: Path) -> None:
    matches = list(project.glob("native/android/app/src/main/java/**/MainActivity.kt"))
    if not matches:
        return
    if len(matches) != 1:
        raise SmokeFailure("Fresh desktop.new Android scaffold did not contain one MainActivity.kt.")

    path = matches[0]
    source = path.read_text(encoding="utf-8")
    webview_anchor = "        webView = findViewById(R.id.browser)\n"
    bridge_anchor = "    override fun onStop() {\n"
    required_imports = (
        "import android.graphics.Color\n"
        "import android.webkit.JavascriptInterface\n"
        "import android.widget.TextView\n"
        "import androidx.constraintlayout.widget.ConstraintLayout\n"
    )
    injected_methods = """    private lateinit var smokeStatusProbe: TextView
    private lateinit var smokeCountProbe: TextView

    private fun installSmokeAccessibilityProbes() {
        val root = webView.parent as ConstraintLayout
        val size = (24 * resources.displayMetrics.density).toInt()

        fun probe(label: String): TextView {
            val view = TextView(this).apply {
                text = label
                setTextColor(Color.TRANSPARENT)
                importantForAccessibility = View.IMPORTANT_FOR_ACCESSIBILITY_YES
                isFocusable = true
            }
            val params = ConstraintLayout.LayoutParams(size, size).apply {
                leftToLeft = ConstraintLayout.LayoutParams.PARENT_ID
                topToTop = ConstraintLayout.LayoutParams.PARENT_ID
            }
            root.addView(view, params)
            return view
        }

        smokeStatusProbe = probe("WebView event pending")
        smokeCountProbe = probe("0")
        probe("Increment").apply {
            isClickable = true
            setOnClickListener {
                webView.evaluateJavascript(
                    "document.getElementById('host-smoke-increment')?.click()",
                    null
                )
            }
        }
    }

    @JavascriptInterface
    fun updateSmokeAccessibility(status: String, count: String) {
        runOnUiThread {
            smokeStatusProbe.text = status
            smokeCountProbe.text = count
        }
    }

"""

    if source.count(webview_anchor) != 1 or source.count(bridge_anchor) != 1:
        raise SmokeFailure("Fresh desktop.new Android MainActivity did not match the smoke fixture anchors.")

    package_end = source.find("\n", source.find("package "))
    source = source[: package_end + 1] + "\n" + required_imports + source[package_end + 1 :]
    source = source.replace(
        webview_anchor,
        webview_anchor
        + "        installSmokeAccessibilityProbes()\n"
        + '        webView.addJavascriptInterface(this, "DesktopSmokeAccessibility")\n',
        1,
    )
    source = source.replace(bridge_anchor, injected_methods + bridge_anchor, 1)
    path.write_text(source, encoding="utf-8")


def _verify_test_output(output: str) -> dict[str, Any]:
    smoke_name = "renders the generated page and completes a LiveView event round trip"
    if smoke_name not in output:
        raise SmokeFailure("mix test did not report the generated-app LiveView smoke test.")

    result_line = re.search(r"^Result:\s*(\d+)\s+passed\b", output, re.MULTILINE)
    classic_summary = re.findall(r"(\d+) tests?,\s*(\d+) failures?", output)

    if result_line:
        tests, failures = int(result_line.group(1)), 0
    elif classic_summary:
        tests, failures = map(int, classic_summary[-1])
    else:
        raise SmokeFailure("mix test output did not contain a recognized ExUnit summary.")

    if tests < 1 or failures != 0:
        raise SmokeFailure(f"Generated-app tests failed: {tests} passed, {failures} failures.")

    return {"tests": tests, "failures": failures, "smoke_test_reported": True}


def main() -> int:
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument(
        "--output-dir",
        type=Path,
        help="new directory for the disposable app and result record (must not exist)",
    )
    parser.add_argument("--timeout-seconds", type=int, default=600)
    parser.add_argument(
        "--expected-elixir-version",
        help="required Elixir/Mix version (default: script pin)",
    )
    parser.add_argument(
        "--expected-otp-version",
        help="required Erlang/OTP patch version (default: script pin)",
    )
    args = parser.parse_args()

    mix = shutil.which("mix")
    if mix is None:
        parser.error("mix was not found in PATH")
    if args.timeout_seconds < 1:
        parser.error("--timeout-seconds must be positive")

    try:
        default_elixir, default_otp, default_source = _expected_toolchain()
        expected_elixir = args.expected_elixir_version or default_elixir
        expected_otp = args.expected_otp_version or default_otp
        if not re.fullmatch(r"\d+\.\d+\.\d+", expected_elixir):
            raise ToolchainMismatch("Expected Elixir version must be a full semantic version.")
        if not re.fullmatch(r"\d+\.\d+\.\d+", expected_otp):
            raise ToolchainMismatch("Expected OTP version must include major, minor, and patch.")
        toolchain = _inspect_toolchain(mix, expected_elixir, expected_otp)
    except ToolchainMismatch as error:
        parser.error(str(error))

    expected_source = (
        "explicit command-line expectation"
        if args.expected_elixir_version or args.expected_otp_version
        else default_source
    )

    if args.output_dir:
        output_dir = args.output_dir.expanduser().resolve()
        if output_dir.exists():
            parser.error("--output-dir already exists; refusing to overwrite it")
        output_dir.mkdir(parents=True)
    else:
        temp_root = Path("/private/tmp") if Path("/private/tmp").is_dir() else Path("/tmp")
        output_dir = Path(
            tempfile.mkdtemp(prefix="desktop-new-liveview-acceptance-", dir=temp_root)
        )

    project = output_dir / APP_NAME
    steps: list[dict[str, Any]] = [
        {
            "name": "toolchain_preflight",
            "command": ["mix --version", "elixir --version", "resolved erl installation"],
            "status": "passed",
            "exit_code": 0,
        }
    ]
    record: dict[str, Any] = {
        "record_version": 1,
        "created_at": datetime.now(timezone.utc).isoformat(),
        "scope": "fresh desktop.new host static-render and LiveView event acceptance",
        "repository": str(ROOT),
        "project": str(project),
        "database": "none",
        "os": "ios",
        "toolchain": toolchain,
        "expected_toolchain": {
            "elixir": expected_elixir,
            "mix": expected_elixir,
            "otp": expected_otp,
            "source": expected_source,
        },
        "steps": steps,
        "checks": {},
        "native_build_or_device_run": False,
    }
    record_path = output_dir / "workflow-record.json"

    try:
        _run(
            "desktop.new",
            [
                mix,
                "desktop.new",
                str(project),
                "--database",
                "none",
                "--os",
                "ios",
                "--no-mailer",
                "--no-dashboard",
                "--desktop-setup-path",
                str(ROOT),
            ],
            ROOT,
            steps,
            args.timeout_seconds,
            expected_elixir,
        )
        _install_fixtures(project)
        record["checks"]["fresh_generator_liveview_fixture"] = "installed_before_dependency_resolution"

        _run(
            "deps.get", [mix, "deps.get"], project, steps, args.timeout_seconds, expected_elixir
        )
        lockfile = project / "mix.lock"
        if not lockfile.is_file():
            raise SmokeFailure("mix deps.get completed without writing mix.lock.")
        record["mix_lock_sha256"] = hashlib.sha256(lockfile.read_bytes()).hexdigest()
        _run("format", [mix, "format"], project, steps, args.timeout_seconds, expected_elixir)
        _run(
            "compile_warnings_as_errors",
            [mix, "compile", "--warnings-as-errors"],
            project,
            steps,
            args.timeout_seconds,
            expected_elixir,
        )
        test = _run(
            "test", [mix, "test", "--trace"], project, steps, args.timeout_seconds, expected_elixir
        )
        record["checks"]["phoenix_conn_liveview_test"] = _verify_test_output(
            test.stdout + "\n" + test.stderr
        )

        _run(
            "desktop.build_ios",
            [mix, "desktop.build", "--os", "ios"],
            project,
            steps,
            args.timeout_seconds,
            expected_elixir,
        )

        archive = project / "native" / "ios" / "DesktopHostSmoke" / "app.zip"
        if not archive.is_file() or archive.stat().st_size == 0:
            raise SmokeFailure("desktop.build did not produce the expected iOS app.zip.")
        with zipfile.ZipFile(archive) as package:
            corrupt_member = package.testzip()
            if corrupt_member is not None:
                raise SmokeFailure(f"app.zip failed integrity check at {corrupt_member}.")
            liveview_beam = any(
                name.endswith("Elixir.DesktopHostSmokeWeb.HostSmokeLive.beam")
                for name in package.namelist()
            )
            if not liveview_beam:
                raise SmokeFailure("app.zip does not contain the smoke LiveView module.")

        record["artifact"] = {
            "path": str(archive),
            "size_bytes": archive.stat().st_size,
            "sha256": hashlib.sha256(archive.read_bytes()).hexdigest(),
            "zip_integrity": "passed",
            "liveview_module_packaged": True,
        }
        record["checks"]["host_static_render"] = "passed"
        record["checks"]["liveview_mount_event_state_update"] = "passed"
        record["status"] = "passed"
    except (OSError, SmokeFailure, zipfile.BadZipFile) as error:
        record["status"] = "failed"
        record["failure"] = {
            "stage": error.step["name"] if isinstance(error, SmokeFailure) and error.step else "acceptance_check",
            "status": error.step["status"] if isinstance(error, SmokeFailure) and error.step else "failed",
            "raw_output_retained": False,
        }
        _write_record(record_path, record)
        print(f"Acceptance failed. App and record retained under {output_dir}", file=sys.stderr)
        print(str(error), file=sys.stderr)
        return 1

    _write_record(record_path, record)
    print(f"App and record retained under {output_dir}")
    print(f"Record: {record_path}")
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
