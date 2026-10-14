from __future__ import annotations

import json
import os
import stat
import sys
import unittest
import zipfile
from contextlib import redirect_stderr, redirect_stdout
from hashlib import sha256
from io import StringIO
from pathlib import Path
from tempfile import TemporaryDirectory
from types import SimpleNamespace
from unittest.mock import patch

from devtools.fresh_app_acceptance import (
    AcceptanceError,
    RECORD_NAME,
    STEP_NAMES,
    AcceptanceRunner,
    _new_record,
    _runtime_artifact_identities,
    _validate_resume,
    main,
)
from devtools.desktop_new_liveview_smoke import SmokeFailure


def runtime_inputs(root: Path) -> tuple[Path, Path, Path]:
    source_root = root / "runtime-source"
    source_root.mkdir()
    artifact = source_root / "runtime.a"
    content = b"fixture runtime artifact"
    artifact.write_bytes(content)
    manifest = root / "runtime.manifest"
    manifest.write_text(
        "manifest_format=elixir-desktop-runtime-manifest\n"
        "platform=android\n"
        "schema_version=1\n"
        "artifact.0.path=runtime.a\n"
        f"artifact.0.sha256={sha256(content).hexdigest()}\n"
        f"artifact.0.size_bytes={len(content)}\n"
        "artifact.0.provenance=unknown\n",
        encoding="utf-8",
    )
    return manifest, source_root, artifact


class FreshAcceptanceRecordTest(unittest.TestCase):
    def test_plan_record_starts_every_stage_not_run_and_keeps_target_private(self) -> None:
        with TemporaryDirectory() as temporary:
            root = Path(temporary)
            manifest, source_root, _artifact = runtime_inputs(root)
            output_parent = root / "runs"
            output_parent.mkdir()
            output = output_parent / "plan"
            shared_lock = output_parent / "shared.mix.lock"
            shared_lock.write_text("locked dependencies\n", encoding="utf-8")

            stdout = StringIO()
            with patch("devtools.fresh_app_acceptance.shutil.which", side_effect=lambda name: "/fake/mix" if name == "mix" else None):
                with redirect_stdout(stdout):
                    self.assertEqual(
                        main(
                            [
                                "--device",
                                "secret-serial-123",
                                "--runtime-manifest",
                                str(manifest),
                                "--runtime-source-root",
                                str(source_root),
                        "--database",
                        "sqlite",
                        "--shared-lock-from",
                        str(shared_lock),
                                "--output-dir",
                                str(output),
                                "--plan",
                            ]
                        ),
                        0,
                    )

            record_path = output / RECORD_NAME
            record = json.loads(record_path.read_text(encoding="utf-8"))
            self.assertEqual(record["status"], "planned")
            self.assertEqual(record["options"]["database"], "sqlite")
            self.assertEqual(
                record["options"]["shared_dependency_lock_sha256"],
                sha256(shared_lock.read_bytes()).hexdigest(),
            )
            self.assertIn("fresh sqlite Android app", record["scope"])
            self.assertEqual([step["name"] for step in record["steps"]], list(STEP_NAMES))
            self.assertTrue(all(step["status"] == "not_run" for step in record["steps"]))
            self.assertNotIn("secret-serial-123", record_path.read_text(encoding="utf-8"))
            self.assertEqual(stat.S_IMODE(output.stat().st_mode), 0o700)
            self.assertEqual(stat.S_IMODE(record_path.stat().st_mode), 0o600)

    def test_lock_conflict_does_not_read_or_overwrite_existing_resume_record(self) -> None:
        with TemporaryDirectory() as temporary:
            root = Path(temporary)
            manifest, source_root, _artifact = runtime_inputs(root)
            run_dir = root / "run"
            run_dir.mkdir(mode=0o700)
            record_path = run_dir / RECORD_NAME
            original = b"record owned by the active acceptance run\n"
            record_path.write_bytes(original)

            stdout = StringIO()
            stderr = StringIO()
            with patch("devtools.fresh_app_acceptance.shutil.which", return_value="/fake/tool"), patch(
                "devtools.fresh_app_acceptance.AcceptanceLock",
                side_effect=AcceptanceError("another_fresh_app_acceptance_is_running"),
            ), redirect_stdout(stdout), redirect_stderr(stderr):
                result = main(
                    [
                        "--device",
                        "fixture-device",
                        "--runtime-manifest",
                        str(manifest),
                        "--runtime-source-root",
                        str(source_root),
                        "--resume",
                        str(run_dir),
                    ]
                )

            self.assertEqual(result, 2)
            self.assertEqual(record_path.read_bytes(), original)
            self.assertIn("another_fresh_app_acceptance_is_running", stderr.getvalue())

    def test_liveview_fixture_contract_error_is_recorded_as_failure(self) -> None:
        with TemporaryDirectory() as temporary:
            root = Path(temporary)
            manifest, source_root, _artifact = runtime_inputs(root)
            run_dir = root / "run"
            run_dir.mkdir(mode=0o700)
            record = _new_record(
                "a1b2c3d4e5f6",
                "fixture-device",
                manifest,
                source_root,
                ["arm64-v8a"],
                "1.19.5",
                "28.3.1",
                "actual",
            )
            runner = AcceptanceRunner(
                run_dir,
                record,
                sys.executable,
                "adb",
                "fixture-device",
                manifest,
                source_root,
                30,
                "1.19.5",
            )

            def fail_fixture() -> None:
                raise SmokeFailure("fixture anchors are incompatible")

            with redirect_stdout(StringIO()):
                self.assertFalse(runner.local_step("install_liveview_fixture", fail_fixture))

            step = next(item for item in record["steps"] if item["name"] == "install_liveview_fixture")
            self.assertEqual(step["status"], "fail")
            self.assertEqual(step["attempts"][-1]["failure_code"], "liveview_fixture_contract_invalid")

    def test_known_failed_stage_can_be_retried_without_persisting_captured_output(self) -> None:
        with TemporaryDirectory() as temporary:
            root = Path(temporary)
            manifest, source_root, _artifact = runtime_inputs(root)
            run_dir = root / "run"
            run_dir.mkdir(mode=0o700)
            record = _new_record("a1b2c3d4e5f6", "fixture-device", manifest, source_root, ["arm64-v8a"], "1.19.5", "28.3.1", "actual")
            runner = AcceptanceRunner(
                run_dir,
                record,
                sys.executable,
                "adb",
                "fixture-device",
                manifest,
                source_root,
                30,
                "1.19.5",
            )
            with redirect_stdout(StringIO()):
                failed = runner.step(
                    "toolchain_preflight",
                    [sys.executable, "-c", "print('synthetic-secret-output'); raise SystemExit(7)"],
                    root,
                    env=os.environ.copy(),
                    failure_code="known_failure",
                )
            self.assertIsNone(failed)
            self.assertEqual(record["steps"][0]["status"], "fail")
            self.assertTrue(all(step["status"] == "not_run" for step in record["steps"][1:]))

            with redirect_stdout(StringIO()):
                succeeded = runner.step(
                    "toolchain_preflight",
                    [sys.executable, "-c", "print('retry succeeded')"],
                    root,
                    env=os.environ.copy(),
                    parser=lambda _stdout, _stderr: {"retried": True},
                )
            self.assertEqual(succeeded, {"retried": True})
            self.assertEqual(record["steps"][0]["status"], "pass")
            self.assertEqual(len(record["steps"][0]["attempts"]), 2)
            self.assertNotIn("synthetic-secret-output", (run_dir / RECORD_NAME).read_text(encoding="utf-8"))

    def test_runtime_source_change_is_detected_against_manifest_provenance(self) -> None:
        with TemporaryDirectory() as temporary:
            root = Path(temporary)
            manifest, source_root, artifact = runtime_inputs(root)
            record = _new_record(
                "a1b2c3d4e5f6",
                "fixture-device",
                manifest,
                source_root,
                ["arm64-v8a"],
                "1.19.5",
                "28.3.1",
                "actual",
            )
            artifact.write_bytes(b"changed runtime")

            with self.assertRaisesRegex(AcceptanceError, "runtime_source_artifact_changed"):
                _runtime_artifact_identities(manifest, source_root)

            self.assertEqual(len(record["runtime"]["source_artifacts"]), 1)

    def test_resume_rejects_database_or_shared_lock_provenance_changes(self) -> None:
        with TemporaryDirectory() as temporary:
            root = Path(temporary)
            manifest, source_root, _artifact = runtime_inputs(root)
            shared_lock = root / "shared.mix.lock"
            shared_lock.write_text("fixed shared dependencies\n", encoding="utf-8")
            shared_lock_hash = sha256(shared_lock.read_bytes()).hexdigest()

            cases = (
                ("sqlite", shared_lock_hash, "none", shared_lock_hash),
                ("sqlite", shared_lock_hash, "sqlite", "0" * 64),
            )
            for index, (record_database, record_lock, current_database, current_lock) in enumerate(cases):
                with self.subTest(database=current_database, shared_lock=current_lock):
                    run_dir = root / f"run-{index}"
                    run_dir.mkdir(mode=0o700)
                    (run_dir / RECORD_NAME).write_text("private resume record\n", encoding="utf-8")
                    (run_dir / RECORD_NAME).chmod(0o600)
                    record = _new_record(
                        f"a1b2c3d4e5f{index}",
                        "fixture-device",
                        manifest,
                        source_root,
                        ["arm64-v8a"],
                        "1.19.5",
                        "28.3.1",
                        "actual",
                        database=record_database,
                        shared_lock_sha256=record_lock,
                    )

                    with self.assertRaisesRegex(AcceptanceError, "resume_inputs_changed"):
                        _validate_resume(
                            run_dir,
                            record,
                            manifest,
                            source_root,
                            "fixture-device",
                            ["arm64-v8a"],
                            "mix",
                            "adb",
                            "1.19.5",
                            "28.3.1",
                            current_database,
                            current_lock,
                        )


class FreshAcceptanceResultTest(unittest.TestCase):
    def setUp(self) -> None:
        self.temporary = TemporaryDirectory()
        self.addCleanup(self.temporary.cleanup)
        self.root = Path(self.temporary.name)
        self.run_dir = self.root / "run"
        self.run_dir.mkdir(mode=0o700)
        self.project = self.run_dir / "project"
        self.project.mkdir()
        self.manifest = self.root / "manifest"
        self.manifest.write_text("manifest\n", encoding="utf-8")
        self.source_root = self.root / "source"
        self.source_root.mkdir()
        self.artifact_hash = sha256(b"fixture APK").hexdigest()
        self.record = {
            "run_id": "a1b2c3d4e5f6",
            "project": {"directory_name": "project", "app_id": "com.example.acceptance"},
            "artifacts": {"apk": {"sha256": self.artifact_hash}},
            "measurement_contract": {
                "launch_to_visible": "includes hierarchy wait and dump",
                "liveview_event_round_trip": "includes tap and polling wait",
                "interpretation": "harness-to-visible observations",
            },
            "measurements": {},
        }
        self.runner = AcceptanceRunner(
            self.run_dir,
            self.record,
            sys.executable,
            "adb",
            "fixture-device",
            self.manifest,
            self.source_root,
            30,
            "1.19.5",
        )

    def test_runtime_preflight_requires_database_profile_to_match(self) -> None:
        stage_id = "a" * 64
        self.record["runtime"] = {"stage_id": stage_id}
        self.record["options"] = {"database": "sqlite"}
        none_profile = (
            f"Verified runtime {stage_id}: ABI arm64-v8a, OTP 28 / ERTS 16.2, NIF none"
        )
        sqlite_profile = (
            f"Verified runtime {stage_id}: ABI arm64-v8a, OTP 28 / ERTS 16.2, NIF exqlite"
        )

        self.assertIsNone(self.runner._parse_runtime_preflight(none_profile, ""))
        self.assertEqual(
            self.runner._parse_runtime_preflight(sqlite_profile, "")["nif_profile"],
            "exqlite",
        )

    def test_generated_sqlite_project_seeds_shared_dependency_lock_by_hash(self) -> None:
        lock = self.root / "shared.mix.lock"
        lock.write_text("fixed shared dependency versions\n", encoding="utf-8")
        digest = sha256(lock.read_bytes()).hexdigest()
        self.runner.shared_lock_from = lock
        self.record["options"] = {"shared_dependency_lock_sha256": digest}

        result = self.runner._parse_desktop_new("", "")

        self.assertEqual(result["shared_dependency_lock_sha256"], digest)
        self.assertEqual((self.project / "mix.lock").read_bytes(), lock.read_bytes())

    def test_baseline_summary_allowlists_metrics_and_hashes_private_report(self) -> None:
        report = self.run_dir / "android-baseline-01" / "baseline.json"
        report.parent.mkdir(mode=0o700)
        report.write_text(
            json.dumps({"target": {"device": "secret-device"}, "pid": 987654, "token": "secret-token"}),
            encoding="utf-8",
        )
        self.runner.current_baseline_dir = report.parent
        value = {
            "operation": "baseline",
            "status": "succeeded",
            "exit_code": 0,
            "baseline": {
                "configuration": {
                    "sample_count": 3,
                    "build_mode": "debug",
                    "source_revision": "uncommitted",
                    "state_semantics": "reset_on_launch",
                },
                "verification": {
                    "launch_to_visible": "success",
                    "liveview_event_round_trip": "success",
                    "app_rss": "success",
                },
                "environment_fingerprint": {"artifact_sha256": self.artifact_hash},
                "samples": [
                    {
                        "sample_index": index,
                        "launch_to_visible": {"status": "success", "duration_ms": 1000 + index},
                        "liveview_event_round_trip": {"status": "success", "duration_ms": 200 + index},
                        "app_rss_bytes": 3000 + index,
                        "state_behavior": "initial_value" if index == 1 else "reset_on_launch",
                        "pid": 987654,
                    }
                    for index in range(1, 4)
                ],
            },
        }

        summary = self.runner._parse_baseline_result(json.dumps(value), "")

        self.assertIsNotNone(summary)
        encoded = json.dumps(summary)
        self.assertNotIn("secret-device", encoded)
        self.assertNotIn("987654", encoded)
        self.assertNotIn("secret-token", encoded)
        self.assertEqual(summary["samples"][0]["launch_to_visible_ms"], 1001)
        self.assertEqual(summary["baseline_report_sha256"], sha256(report.read_bytes()).hexdigest())
        self.assertEqual(self.record["measurements"]["android_baseline"], summary)

    def test_baseline_verification_statuses_are_allowlisted(self) -> None:
        value = {
            "operation": "baseline",
            "status": "failed",
            "exit_code": 1,
            "baseline": {
                "verification": {
                    "launch_to_visible": {"token": "secret-status-value"},
                    "liveview_event_round_trip": "unexpected-status secret-status-value",
                    "app_rss": "success",
                }
            },
        }
        self.runner.current_baseline_dir = self.run_dir / "no-report"

        summary = self.runner._parse_baseline_result(json.dumps(value), "")

        self.assertEqual(
            summary["verification"],
            {
                "launch_to_visible": "unknown",
                "liveview_event_round_trip": "unknown",
                "app_rss": "success",
            },
        )
        self.assertNotIn("secret-status-value", json.dumps(summary))

    def test_baseline_plan_uses_the_exact_supported_ready_label(self) -> None:
        self.runner.current_baseline_dir = self.run_dir / "android-baseline-01"

        command = self.runner._baseline_command(plan=True)
        ready_label = command[command.index("--ready-label") + 1]

        self.assertEqual(ready_label, "WebView event accepted")
        self.assertNotIn(":", ready_label)

    def test_baseline_rejects_wrong_artifact_or_failed_measurement(self) -> None:
        value = {
            "operation": "baseline",
            "status": "succeeded",
            "exit_code": 0,
            "baseline": {
                "configuration": {
                    "sample_count": 3,
                    "build_mode": "debug",
                    "source_revision": "uncommitted",
                    "state_semantics": "reset_on_launch",
                },
                "verification": {
                    "launch_to_visible": "success",
                    "liveview_event_round_trip": "failure",
                    "app_rss": "success",
                },
                "environment_fingerprint": {"artifact_sha256": "0" * 64},
                "samples": [],
            },
        }
        self.runner.current_baseline_dir = self.run_dir / "no-report"
        summary = self.runner._parse_baseline_result(json.dumps(value), "")
        self.assertFalse(summary["accepted"])
        self.assertEqual(summary["status"], "failed")
        self.assertIsNone(summary["baseline_report_sha256"])

    def test_run_contract_requires_install_and_launch_success(self) -> None:
        result = {
            "operation": "run",
            "status": "succeeded",
            "exit_code": 0,
            "steps": [
                {"name": "install", "status": "success", "exit_code": 0},
                {"name": "launch", "status": "success", "exit_code": 0},
            ],
        }
        parsed = self.runner._parse_run_result(json.dumps(result), "")
        self.assertTrue(parsed["accepted"])

        result["steps"][1]["status"] = "failed"
        self.assertFalse(self.runner._parse_run_result(json.dumps(result), "")["accepted"])

    def test_android_run_uses_generated_package_and_manifest_launcher(self) -> None:
        build_gradle = self.project / "native/android/app/build.gradle"
        build_gradle.parent.mkdir(parents=True)
        build_gradle.write_text(
            'applicationId "com.example.desktop_acceptance_a1b2c3d4"\n', encoding="utf-8"
        )
        manifest = self.project / "native/android/app/src/main/AndroidManifest.xml"
        manifest.parent.mkdir(parents=True)
        manifest.write_text(
            '<manifest xmlns:android="http://schemas.android.com/apk/res/android">'
            '<application><activity android:name=".MainActivity"><intent-filter>'
            '<action android:name="android.intent.action.MAIN"/>'
            '<category android:name="android.intent.category.LAUNCHER"/>'
            '</intent-filter></activity></application></manifest>',
            encoding="utf-8",
        )
        apk = self.project / "app-debug.apk"
        apk_zip_bytes = b"fixture app archive"
        app_archive = self.project / "native/android/app/src/main/assets/app.zip"
        app_archive.parent.mkdir(parents=True)
        app_archive.write_bytes(apk_zip_bytes)
        with zipfile.ZipFile(apk, "w") as package:
            package.writestr("assets/app.zip", apk_zip_bytes)
        self.record["run_id"] = "a1b2c3d4e5f6"
        self.record["options"] = {"abis": ["arm64-v8a"]}
        self.record["toolchain"] = {"android": {"cmake_version": "3.22.1"}}
        self.record["artifacts"]["app_zip"] = {
            "path": "native/android/app/src/main/assets/app.zip",
            "sha256": sha256(apk_zip_bytes).hexdigest(),
            "size_bytes": len(apk_zip_bytes),
        }
        with patch.object(self.runner, "_resolved_native_build_toolchain", return_value={"abis": []}):
            result = self.runner._record_apk_and_identity(apk)

        self.assertEqual(result["app_id"], "com.example.desktop_acceptance_a1b2c3d4")
        self.assertEqual(
            self.record["project"]["app_component"],
            "com.example.desktop_acceptance_a1b2c3d4/.MainActivity",
        )
        self.assertEqual(result["embedded_app_zip_sha256"], sha256(apk_zip_bytes).hexdigest())
        self.assertEqual(
            self.record["artifacts"]["app_zip_pre_native_build"]["sha256"],
            sha256(apk_zip_bytes).hexdigest(),
        )

    def test_native_build_rejects_apk_with_different_embedded_app_archive(self) -> None:
        apk = self.project / "app-debug.apk"
        app_archive = self.project / "native/android/app/src/main/assets/app.zip"
        app_archive.parent.mkdir(parents=True)
        app_archive.write_bytes(b"expected archive")
        with zipfile.ZipFile(apk, "w") as package:
            package.writestr("assets/app.zip", b"different archive")

        with self.assertRaisesRegex(AcceptanceError, "apk_app_zip_mismatch"):
            self.runner._record_apk_and_identity(apk)

    def test_logs_poll_for_the_liveview_marker_without_persisting_raw_records(self) -> None:
        def capture(stdout: str) -> SimpleNamespace:
            return SimpleNamespace(
                stdout=stdout,
                stderr="",
                returncode=0,
                timed_out=False,
            )

        no_marker = json.dumps(
            {"operation": "logs", "status": "succeeded", "log_records": []}
        )
        marker = json.dumps(
            {
                "operation": "logs",
                "status": "succeeded",
                "log_records": [
                    {"message": "DESKTOP_SMOKE_LIVEVIEW_WEBVIEW_EVENT_ACCEPTED"}
                ],
            }
        )
        with (
            patch(
                "devtools.fresh_app_acceptance._run_bounded",
                side_effect=[
                    capture("12345"),
                    capture(no_marker),
                    capture("12345"),
                    capture(marker),
                ],
            ) as run_bounded,
            patch("devtools.fresh_app_acceptance.time.sleep"),
        ):
            result = self.runner._retrieve_logs()

        self.assertTrue(result["smoke_event_marker_present"])
        self.assertEqual(result["log_fetch_attempts"], 2)
        self.assertFalse(result["raw_logs_persisted"])
        self.assertEqual(run_bounded.call_count, 4)
        logs_command = run_bounded.call_args_list[1].args[0]
        self.assertEqual(logs_command[logs_command.index("--max-bytes") + 1], "262144")

    def test_logs_plan_waits_briefly_for_the_app_process_after_launch(self) -> None:
        def capture(stdout: str, returncode: int = 0, stderr: str = "") -> SimpleNamespace:
            return SimpleNamespace(
                stdout=stdout,
                stderr=stderr,
                returncode=returncode,
                timed_out=False,
            )

        self.record["steps"] = [
            {"name": "desktop_logs_plan", "status": "not_run", "attempts": []}
        ]
        plan = json.dumps({"operation": "logs", "status": "planned", "exit_code": 0})
        with (
            patch(
                "devtools.fresh_app_acceptance._run_bounded",
                side_effect=[capture("", returncode=1), capture("12345"), capture(plan)],
            ) as run_bounded,
            patch("devtools.fresh_app_acceptance.time.sleep") as sleep,
        ):
            result = self.runner._logs_plan()

        self.assertTrue(result["pid_resolved"])
        self.assertEqual(run_bounded.call_count, 3)
        sleep.assert_called_once_with(0.25)

    def test_pid_probe_is_capped_by_remaining_wait_budget(self) -> None:
        capture = SimpleNamespace(stdout="", stderr="", returncode=1, timed_out=False)
        with (
            patch(
                "devtools.fresh_app_acceptance._run_bounded", return_value=capture
            ) as run_bounded,
            patch("devtools.fresh_app_acceptance.time.monotonic", side_effect=[0.0, 0.0, 1.0]),
        ):
            with self.assertRaisesRegex(AcceptanceError, "app_process_not_uniquely_available"):
                self.runner._wait_for_app_pid(timeout_seconds=1)

        self.assertEqual(run_bounded.call_count, 1)
        self.assertEqual(run_bounded.call_args.kwargs["timeout_seconds"], 1)

    def test_pid_probe_rejects_ambiguous_or_error_output(self) -> None:
        captures = (
            SimpleNamespace(stdout="12345 67890", stderr="", returncode=0, timed_out=False),
            SimpleNamespace(stdout="", stderr="permission denied", returncode=1, timed_out=False),
        )
        for capture in captures:
            with self.subTest(stdout=capture.stdout, stderr=capture.stderr):
                with (
                    patch("devtools.fresh_app_acceptance._run_bounded", return_value=capture),
                    patch("devtools.fresh_app_acceptance.time.sleep"),
                ):
                    with self.assertRaisesRegex(
                        AcceptanceError, "app_process_not_uniquely_available"
                    ):
                        self.runner._wait_for_app_pid(timeout_seconds=1)

    def test_logs_pid_and_fetch_commands_share_one_deadline(self) -> None:
        no_marker = json.dumps({"operation": "logs", "status": "succeeded", "log_records": []})
        capture = SimpleNamespace(stdout=no_marker, stderr="", returncode=0, timed_out=False)
        with (
            patch.object(self.runner, "_wait_for_app_pid", return_value="12345") as pid_wait,
            patch(
                "devtools.fresh_app_acceptance._run_bounded", return_value=capture
            ) as run_bounded,
            patch(
                "devtools.fresh_app_acceptance.time.monotonic",
                side_effect=[0.0, 15.0, 29.25, 30.5],
            ),
        ):
            with self.assertRaisesRegex(AcceptanceError, "liveview_log_marker_missing"):
                self.runner._retrieve_logs()

        pid_wait.assert_called_once_with(timeout_seconds=15)
        self.assertEqual(run_bounded.call_args.kwargs["timeout_seconds"], 0.75)
        command = run_bounded.call_args.args[0]
        self.assertEqual(command[command.index("--timeout-seconds") + 1], "1")

    def test_resolved_native_toolchain_records_abi_specific_ndk_and_cmake_identity(self) -> None:
        self.record["options"] = {"abis": ["arm64-v8a"]}
        self.record["toolchain"] = {"android": {"cmake_version": "3.22.1"}}
        cxx_dir = self.project / "native/android/app/.cxx/Debug/fingerprint/arm64-v8a"
        cxx_dir.mkdir(parents=True)
        ndk = self.root / "sdk/ndk/27.2.12479018"
        compiler = ndk / "toolchains/llvm/prebuilt/darwin-arm64/bin/clang++"
        cmake = self.root / "sdk/cmake/3.22.1/bin/cmake"
        compiler.parent.mkdir(parents=True)
        cmake.parent.mkdir(parents=True)
        compiler.write_bytes(b"fake clang++")
        cmake.write_bytes(b"fake cmake")
        ndk.mkdir(parents=True, exist_ok=True)
        (ndk / "source.properties").write_text("Pkg.Revision = 27.2.12479018\n", encoding="utf-8")
        (cmake.parent.parent / "source.properties").write_text(
            "Pkg.Revision = 3.22.1\n", encoding="utf-8"
        )
        (cxx_dir / "CMakeCache.txt").write_text(
            "CMAKE_ANDROID_ARCH_ABI:STRING=arm64-v8a\n"
            f"CMAKE_ANDROID_NDK:PATH={ndk}\n"
            f"CMAKE_COMMAND:INTERNAL={cmake}\n"
            f"CMAKE_CXX_COMPILER:FILEPATH={compiler}\n",
            encoding="utf-8",
        )

        resolved = self.runner._resolved_native_build_toolchain()

        abi = resolved["abis"][0]
        self.assertEqual(abi["ndk_revision"], "27.2.12479018")
        self.assertEqual(abi["cmake_revision"], "3.22.1")
        self.assertNotIn(str(ndk), json.dumps(resolved))

    def test_resolved_native_toolchain_reads_compiler_from_cmake_metadata_or_ar(self) -> None:
        self.record["options"] = {"abis": ["arm64-v8a"]}
        self.record["toolchain"] = {"android": {"cmake_version": "3.22.1"}}
        cxx_dir = self.project / "native/android/app/.cxx/Debug/fingerprint/arm64-v8a"
        cxx_dir.mkdir(parents=True)
        ndk_bin = self.root / "sdk/ndk/27.2.12479018/toolchains/llvm/prebuilt/darwin-arm64/bin"
        compiler = ndk_bin / "clang++"
        compiler_ar = ndk_bin / "llvm-ar"
        cmake = self.root / "sdk/cmake/3.22.1/bin/cmake"
        ndk_bin.mkdir(parents=True)
        cmake.parent.mkdir(parents=True)
        compiler.write_bytes(b"fake clang++")
        compiler_ar.write_bytes(b"fake llvm-ar")
        cmake.write_bytes(b"fake cmake")
        ndk = ndk_bin.parents[4]
        (ndk / "source.properties").write_text("Pkg.Revision = 27.2.12479018\n", encoding="utf-8")
        (cmake.parent.parent / "source.properties").write_text(
            "Pkg.Revision = 3.22.1\n", encoding="utf-8"
        )
        (cxx_dir / "CMakeCache.txt").write_text(
            "CMAKE_ANDROID_ARCH_ABI:STRING=arm64-v8a\n"
            f"CMAKE_ANDROID_NDK:PATH={ndk}\n"
            f"CMAKE_COMMAND:INTERNAL={cmake}\n"
            f"CMAKE_CXX_COMPILER_AR:FILEPATH={compiler_ar}\n",
            encoding="utf-8",
        )
        compiler_metadata = cxx_dir / "CMakeFiles/3.22.1/CMakeCXXCompiler.cmake"
        compiler_metadata.parent.mkdir(parents=True)
        compiler_metadata.write_text(
            f'set(CMAKE_CXX_COMPILER "{compiler}")\n', encoding="utf-8"
        )

        metadata_result = self.runner._resolved_native_build_toolchain()
        compiler_metadata.unlink()
        archive_tool_result = self.runner._resolved_native_build_toolchain()

        expected_hash = sha256(b"fake clang++").hexdigest()
        self.assertEqual(metadata_result["abis"][0]["cxx_compiler"]["file_sha256"], expected_hash)
        self.assertEqual(archive_tool_result["abis"][0]["cxx_compiler"]["file_sha256"], expected_hash)

    def test_failed_baseline_recovery_only_removes_its_verified_run_owned_install(self) -> None:
        baseline_dir = self.run_dir / "android-baseline-01"
        baseline_dir.mkdir(mode=0o700)
        self.runner.current_baseline_dir = baseline_dir
        (baseline_dir / "baseline.json").write_text('{"device":"hidden-device"}\n', encoding="utf-8")
        result = {
            "operation": "baseline",
            "status": "failed",
            "exit_code": 1,
            "steps": [
                {"name": "install_without_replace", "status": "succeeded", "exit_code": 0},
                {"name": "cleanup_uninstall_run_owned_app", "status": "failed", "exit_code": 1},
            ],
            "baseline": {},
        }
        summary = self.runner._parse_baseline_result(json.dumps(result), "")
        self.assertFalse(summary["accepted"])
        self.assertEqual(self.record["install_ownership"], "baseline_owned")
        self.assertNotIn("hidden-device", json.dumps(summary))

        responses = iter(
            [
                SimpleNamespace(timed_out=False, returncode=0, stdout="package:com.example.acceptance\n"),
                SimpleNamespace(timed_out=False, returncode=0, stdout=""),
                SimpleNamespace(timed_out=False, returncode=0, stdout="Success\n"),
                SimpleNamespace(timed_out=False, returncode=0, stdout=""),
            ]
        )
        with patch("devtools.fresh_app_acceptance._run_bounded", side_effect=lambda *_args, **_kwargs: next(responses)):
            recovered = self.runner._recover_baseline_install()

        self.assertEqual(recovered["result"], "recovered_run_owned_install")
        self.assertEqual(self.record["install_ownership"], "not_started")


if __name__ == "__main__":
    unittest.main()
