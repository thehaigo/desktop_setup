import json
import os
import stat
import sys
import tempfile
import unittest
from contextlib import redirect_stderr, redirect_stdout
from io import StringIO
from pathlib import Path
from types import SimpleNamespace
from unittest import mock

from devtools.desktop_run_record import (
    _run_bounded,
    _write_record,
    main,
    sanitize_run_output,
)


def run_json(steps, exit_code=13):
    return {
        "schema_version": 1,
        "operation": "run",
        "status": "failed",
        "exit_code": exit_code,
        "target": {"os": "ios", "device": "SIMULATOR-TEST-ID"},
        "commands": [
            {"name": "install", "argv": ["xcrun", "simctl", "install", "fixture"]},
            {"name": "launch", "argv": ["xcrun", "simctl", "launch", "fixture"]},
        ],
        "steps": [
            {
                "name": step["name"],
                "status": "failed" if step["status"] == "failure" else "succeeded",
                "exit_code": step["exit_code"],
                "error": "token=raw-secret-must-not-persist",
            }
            for step in steps
        ],
        "artifact_ref": {
            "path": "/tmp/Selected.app",
            "install_path": "/tmp/stage/selected.app",
            "install_attempted": True,
            "identity_status": "verified_before_install",
            "selected_identity": {
                "bundle_identifier": "com.example.StatusIosOfficial",
                "executable_sha256": "a" * 64,
                "app_zip_sha256": "b" * 64,
                "tree_sha256": "c" * 64,
            },
        },
        "observation": {
            "schema_version": 1,
            "operation": "run",
            "operation_id": "obs_fixture",
            "status": "failure",
            "exit_code": exit_code,
            "target": {"os": "ios", "device": "SIMULATOR-TEST-ID"},
            "steps": steps,
        },
    }


class DesktopRunRecordTest(unittest.TestCase):
    def test_bounded_runner_accepts_explicit_working_directory_and_environment(self):
        with tempfile.TemporaryDirectory() as tmp:
            environment = dict(os.environ)
            environment["DESKTOP_RUN_RECORD_TEST_VALUE"] = "isolated-env"
            captured = _run_bounded(
                [
                    sys.executable,
                    "-c",
                    "import os; print(os.getcwd()); print(os.environ['DESKTOP_RUN_RECORD_TEST_VALUE'])",
                ],
                cwd=tmp,
                env=environment,
            )

        self.assertEqual(captured.returncode, 0)
        self.assertEqual(captured.stdout.splitlines(), [str(Path(tmp).resolve()), "isolated-env"])

    def test_install_exit_13_is_kept_as_executed_step_not_confused_with_launch_plan(self):
        payload = run_json(
            [
                {"name": "artifact_integrity", "status": "success", "exit_code": 0},
                {
                    "name": "install",
                    "status": "failure",
                    "exit_code": 13,
                    "command": ["/usr/bin/xcrun", "simctl", "install", "SIMULATOR-TEST-ID", "/tmp/stage/selected.app"],
                },
            ]
        )
        record = sanitize_run_output(
            json.dumps(payload),
            "simctl install failed: Error Domain=MIInstallerErrorDomain Code=91 "
            "com.example.StatusIosOfficial",
            1,
        )

        self.assertEqual(record["failed_step"], "install")
        self.assertEqual(record["task_json_exit_code"], 13)
        self.assertEqual(record["mix_process_exit_code"], 1)
        self.assertEqual(record["available_commands"], ["install", "launch"])
        self.assertEqual([step["name"] for step in record["executed_steps"]], ["artifact_integrity", "install"])
        self.assertEqual(record["executed_steps"][-1]["exit_code"], 13)
        self.assertEqual(
            record["apple_diagnostics"],
            [{"stage": "install", "domain": "MIInstallerErrorDomain", "code": 91}],
        )
        self.assertNotIn("raw-secret", json.dumps(record))

    def test_launch_exit_13_is_distinguished_from_successful_install(self):
        payload = run_json(
            [
                {
                    "name": "install",
                    "status": "success",
                    "exit_code": 0,
                    "command": ["/usr/bin/xcrun", "simctl", "install", "SIMULATOR-TEST-ID", "/tmp/stage/selected.app"],
                },
                {
                    "name": "launch",
                    "status": "failure",
                    "exit_code": 13,
                    "command": ["/usr/bin/xcrun", "simctl", "launch", "SIMULATOR-TEST-ID", "com.example.StatusIosOfficial"],
                },
            ]
        )
        record = sanitize_run_output(
            json.dumps(payload),
            "Error Domain=NSPOSIXErrorDomain Code=13 simctl launch "
            "com.example.StatusIosOfficial",
            1,
        )

        self.assertEqual(record["failed_step"], "launch")
        self.assertEqual([step["exit_code"] for step in record["executed_steps"]], [0, 13])
        self.assertEqual(
            record["apple_diagnostics"],
            [{"stage": "launch", "domain": "NSPOSIXErrorDomain", "code": 13}],
        )

    def test_post_install_integrity_is_captured_as_a_local_fail_closed_step(self):
        payload = run_json(
            [
                {
                    "name": "install",
                    "status": "success",
                    "exit_code": 0,
                    "command": ["/usr/bin/xcrun", "simctl", "install", "fixture"],
                },
                {
                    "name": "artifact_integrity_after_install",
                    "status": "failure",
                    "exit_code": 1,
                    "failure_kind": "artifact_integrity",
                },
            ],
            exit_code=1,
        )
        payload["artifact_ref"].update(
            {
                "install_staging_mode": "product-compatible",
                "install_integrity_status": "changed_during_install",
                "stage_cleanup": "removed",
            }
        )
        payload["observation"]["failure_kind"] = "artifact_integrity"

        record = sanitize_run_output(json.dumps(payload), "", 1)

        self.assertEqual(record["record_status"], "captured")
        self.assertEqual(record["task_json_exit_code"], 1)
        self.assertEqual(record["mix_process_exit_code"], 1)
        self.assertEqual(record["failed_step"], "artifact_integrity_after_install")
        self.assertEqual(
            [step["command_kind"] for step in record["executed_steps"]],
            ["install", "artifact_integrity_check_after_install"],
        )
        self.assertEqual(record["executed_steps"][1]["failure_kind"], "artifact_integrity")
        self.assertEqual(record["artifact_ref"]["install_staging_mode"], "product-compatible")
        self.assertEqual(record["artifact_ref"]["install_integrity_status"], "changed_during_install")
        self.assertEqual(record["artifact_ref"]["stage_cleanup"], "removed")

    def test_unknown_domain_and_context_free_codes_are_not_persisted(self):
        payload = run_json(
            [{"name": "install", "status": "failure", "exit_code": 13}]
        )
        record = sanitize_run_output(
            json.dumps(payload),
            "Error Domain=UntrustedDomain Code=55\nError Domain=NSCocoaErrorDomain Code=4",
            1,
        )
        self.assertEqual(record["apple_diagnostics"], [])
        self.assertFalse(record["raw_output_persisted"])

    def test_missing_json_records_only_the_process_exit(self):
        record = sanitize_run_output("raw token=secret", "raw stderr", 7)
        self.assertEqual(record["record_status"], "missing_structured_result")
        self.assertEqual(record["mix_process_exit_code"], 7)
        self.assertNotIn("secret", json.dumps(record))

    def test_duplicate_run_json_is_rejected_as_ambiguous(self):
        payload = json.dumps(run_json([{"name": "install", "status": "success", "exit_code": 0}]))
        record = sanitize_run_output(f"{payload}\n{payload}", "", 0)

        self.assertEqual(record["record_status"], "ambiguous_structured_result")
        self.assertEqual(record["executed_steps"], [])
        self.assertIsNone(record["task_json_exit_code"])

    def test_observation_missing_invalid_and_empty_steps_are_distinguished(self):
        base = run_json([{"name": "install", "status": "success", "exit_code": 0}])
        for observation, expected in (
            (None, "observation_missing"),
            ("invalid", "observation_invalid"),
            ({"operation": "run"}, "observation_steps_missing"),
            ({"operation": "run", "steps": "invalid"}, "observation_steps_invalid"),
            ({"operation": "run", "steps": []}, "observation_steps_empty"),
            (
                {"operation": "run", "steps": [{"name": "unapproved-secret-step"}]},
                "observation_steps_invalid",
            ),
        ):
            with self.subTest(expected=expected):
                payload = dict(base)
                if observation is None:
                    payload.pop("observation", None)
                else:
                    payload["observation"] = observation
                record = sanitize_run_output(json.dumps(payload), "", 0)
                self.assertEqual(record["record_status"], expected)
                self.assertEqual(record["observation_capture_status"], expected.removeprefix("observation_"))

    def test_untrusted_json_types_are_omitted_without_persisting_unapproved_values(self):
        payload = run_json(
            [{"name": "install", "status": "failure", "exit_code": 13}]
        )
        payload["status"] = {"secret": "must-not-persist"}
        payload["target"]["os"] = ["ios", "must-not-persist"]
        payload["artifact_ref"]["identity_status"] = {"secret": "must-not-persist"}
        payload["observation"]["status"] = ["failure", "must-not-persist"]
        payload["observation"]["target"]["os"] = ["ios", "must-not-persist"]
        payload["observation"]["steps"][0]["status"] = {"secret": "must-not-persist"}
        record = sanitize_run_output(json.dumps(payload), "", 1)

        self.assertEqual(record["record_status"], "captured")
        self.assertIsNone(record["task_status"])
        self.assertIsNone(record["observation_status"])
        self.assertIsNone(record["target"])
        self.assertNotIn("identity_status", record["artifact_ref"])
        self.assertNotIn("status", record["executed_steps"][0])
        self.assertNotIn("must-not-persist", json.dumps(record))

    def test_cli_writes_private_sanitized_record_and_hides_raw_output(self):
        payload = run_json(
            [{"name": "install", "status": "failure", "exit_code": 13}]
        )
        completed = SimpleNamespace(
            stdout=json.dumps(payload),
            stderr=(
                "simctl install com.example.StatusIosOfficial "
                "Error Domain=NSPOSIXErrorDomain Code=13 token=raw-secret"
            ),
            returncode=1,
            limits={"max_bytes_per_stream": 1024},
            timed_out=False,
        )
        payload["observation"]["steps"][0]["command"] = [
            "mix",
            "--token",
            "raw-secret",
            "--password=raw-secret-two",
        ]
        completed.stdout = json.dumps(payload)

        with tempfile.TemporaryDirectory() as temporary:
            record_path = Path(temporary) / "run.json"
            stdout = StringIO()
            stderr = StringIO()
            with mock.patch(
                "devtools.desktop_run_record._run_bounded", return_value=completed
            ) as run_command, redirect_stdout(stdout), redirect_stderr(stderr):
                exit_code = main(
                    ["--output", str(record_path), "--", "mix", "desktop.run"]
                )

            saved = json.loads(record_path.read_text())
            self.assertEqual(exit_code, 1)
            self.assertTrue(run_command.called)
            self.assertEqual(stat.S_IMODE(record_path.stat().st_mode), 0o600)
            self.assertEqual(saved["failed_step"], "install")
            self.assertNotIn("raw-secret", record_path.read_text())
            self.assertNotIn("raw-secret", stdout.getvalue())
            self.assertNotIn("raw-secret", stderr.getvalue())

    def test_stream_capture_is_bounded_and_command_classification_excludes_argv_secrets(self):
        payload = run_json(
            [{"name": "install", "status": "failure", "exit_code": 13}]
        )
        payload["observation"]["steps"][0]["command"] = [
            "mix",
            "--token",
            "captured-secret",
            "--password=captured-secret-two",
        ]
        json_payload = json.dumps(payload)
        script = (
            "import sys; "
            "sys.stdout.write('token=discarded-secret\\n' * 5000); "
            f"sys.stdout.write({json.dumps(json_payload)}); "
            "sys.stderr.write('authorization=discarded-stderr\\n' * 5000)"
        )

        capture = _run_bounded([sys.executable, "-c", script], max_bytes_per_stream=8192)
        record = sanitize_run_output(
            capture.stdout, capture.stderr, capture.returncode, capture.limits
        )

        self.assertEqual(capture.returncode, 0)
        self.assertTrue(record["capture_limits"]["stdout_truncated"])
        self.assertTrue(record["capture_limits"]["stderr_truncated"])
        self.assertLessEqual(record["capture_limits"]["stdout_bytes_kept"], 8192)
        self.assertLessEqual(record["capture_limits"]["stderr_bytes_kept"], 8192)
        self.assertEqual(record["failed_step"], "install")
        self.assertEqual(record["executed_steps"][0]["command_kind"], "install")
        self.assertNotIn("command", record["executed_steps"][0])
        saved = json.dumps(record)
        self.assertNotIn("discarded-secret", saved)
        self.assertNotIn("discarded-stderr", saved)
        self.assertNotIn("captured-secret", saved)
        self.assertFalse(record["raw_output_persisted"])

    def test_timeout_terminates_the_command_process_group(self):
        with tempfile.TemporaryDirectory() as temporary:
            marker = Path(temporary) / "child-terminated"
            child_script = (
                "import pathlib, signal, sys, time; "
                f"marker = pathlib.Path({str(marker)!r}); "
                "signal.signal(signal.SIGTERM, lambda *_: (marker.write_text('terminated'), sys.exit(0))); "
                "time.sleep(60)"
            )
            parent_script = (
                "import subprocess, sys, time; "
                f"subprocess.Popen([sys.executable, '-c', {child_script!r}]); "
                "time.sleep(60)"
            )
            capture = _run_bounded(
                [sys.executable, "-c", parent_script],
                timeout_seconds=0.2,
            )

            self.assertTrue(capture.timed_out)
            self.assertIsNotNone(capture.returncode)
            self.assertTrue(marker.exists(), "the child received termination before capture returned")
            self.assertEqual(marker.read_text(), "terminated")

    def test_atomic_record_failure_preserves_in_progress_file(self):
        with tempfile.TemporaryDirectory() as temporary:
            record_path = Path(temporary) / "record.json"
            in_progress = {
                "schema_version": 1,
                "operation": "run",
                "record_status": "capture_started",
                "raw_output_persisted": False,
            }
            record_path.write_text(json.dumps(in_progress))
            record_path.chmod(0o600)

            with self.assertRaises(TypeError):
                _write_record(record_path, {"not_json_serializable": object()})

            self.assertEqual(json.loads(record_path.read_text()), in_progress)
            self.assertEqual(stat.S_IMODE(record_path.stat().st_mode), 0o600)
            self.assertEqual(list(Path(temporary).glob(".record.json.*.tmp")), [])

    def test_existing_record_path_stops_before_running_command(self):
        with tempfile.TemporaryDirectory() as temporary:
            record_path = Path(temporary) / "existing.json"
            record_path.write_text("keep this record")
            stdout = StringIO()
            stderr = StringIO()

            with mock.patch("devtools.desktop_run_record._run_bounded") as run_command, redirect_stdout(
                stdout
            ), redirect_stderr(stderr):
                exit_code = main(
                    ["--output", str(record_path), "--", "mix", "desktop.run"]
                )

            self.assertEqual(exit_code, 2)
            self.assertFalse(run_command.called)
            self.assertEqual(record_path.read_text(), "keep this record")
            self.assertEqual(list(Path(temporary).glob(".*.tmp")), [])

    def test_cli_passes_timeout_and_leaves_private_in_progress_on_atomic_write_failure(self):
        with tempfile.TemporaryDirectory() as temporary:
            record_path = Path(temporary) / "run.json"
            completed = SimpleNamespace(
                stdout="not structured JSON",
                stderr="",
                returncode=7,
                limits={"max_bytes_per_stream": 1024},
                timed_out=False,
            )
            stdout = StringIO()
            stderr = StringIO()
            with mock.patch(
                "devtools.desktop_run_record._run_bounded", return_value=completed
            ) as run_command, mock.patch(
                "devtools.desktop_run_record._write_record",
                side_effect=OSError("synthetic write failure"),
            ), redirect_stdout(stdout), redirect_stderr(stderr):
                exit_code = main(
                    [
                        "--output",
                        str(record_path),
                        "--timeout-seconds",
                        "12.5",
                        "--",
                        "mix",
                        "desktop.run",
                    ]
                )

            self.assertEqual(exit_code, 2)
            run_command.assert_called_once_with(["mix", "desktop.run"], timeout_seconds=12.5)
            self.assertNotIn("synthetic", stderr.getvalue())
            self.assertEqual(
                json.loads(record_path.read_text())["record_status"], "capture_started"
            )
            self.assertEqual(stat.S_IMODE(record_path.stat().st_mode), 0o600)

    def test_cli_rejects_nonfinite_timeout_before_reserving_record_or_running_command(self):
        with tempfile.TemporaryDirectory() as temporary:
            record_path = Path(temporary) / "run.json"
            stderr = StringIO()
            with mock.patch("devtools.desktop_run_record._run_bounded") as run_command, redirect_stderr(
                stderr
            ):
                with self.assertRaises(SystemExit) as exit_info:
                    main(
                        [
                            "--output",
                            str(record_path),
                            "--timeout-seconds",
                            "nan",
                            "--",
                            "mix",
                            "desktop.run",
                        ]
                    )

            self.assertEqual(exit_info.exception.code, 2)
            self.assertFalse(run_command.called)
            self.assertFalse(record_path.exists())
            self.assertIn("positive finite", stderr.getvalue())


if __name__ == "__main__":
    unittest.main()
