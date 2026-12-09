import contextlib
import io
import json
import plistlib
import tempfile
import unittest
from pathlib import Path
from unittest.mock import patch

from devtools import mobile_idle_sample as m


PACKAGE = "com.example.sample"
DEVICE = "emulator-5554"


def stat(pid=123, ticks=100, started=456, comm="app) worker", state="S"):
    fields = [state] + ["0"] * 21
    fields[11], fields[12], fields[19] = str(ticks), "10", str(started)
    return f"{pid} ({comm}) " + " ".join(fields) + "\n"


class AndroidFake:
    def __init__(self):
        self.calls = []
        self.ticks = 100
        self.started = 456
        self.name = PACKAGE
        self.devices = f"List of devices attached\n{DEVICE} device product:fake\nother device\n"
        self.rows = f"PID NAME\n123 {PACKAGE}\n456 {PACKAGE}:renderer\n"
        self.rss = "Name:\tapp\nVmRSS:\t2048 kB\n"
        self.hz = "100\n"

    def __call__(self, argv):
        self.calls.append(argv)
        if argv == ["adb", "devices", "-l"]:
            return self.devices
        if argv[:3] != ["adb", "-s", DEVICE]:
            raise AssertionError(argv)
        args = argv[3:]
        if args == ["shell", "ps", "-A", "-o", "PID,NAME"]:
            return self.rows
        if args == ["shell", "getconf", "CLK_TCK"]:
            return self.hz
        if args == ["shell", "getprop", "ro.kernel.qemu"]:
            return "1\n"
        if args == ["shell", "cat", "/proc/123/cmdline"]:
            return self.name + "\0PRIVATE_ARGUMENT_NOT_PERSISTED\0"
        if args == ["shell", "cat", "/proc/123/status"]:
            return self.rss
        if args == ["shell", "cat", "/proc/123/stat"]:
            return stat(ticks=self.ticks, started=self.started)
        raise AssertionError(argv)


class ParseTests(unittest.TestCase):
    def test_darwin_cpu_time_and_rss(self):
        s = m.parse_ps(" 123 Tue Nov 10 12:30:10 2026 123:45.67 2048 /a path/App.app/App\n",
                       123, Path("/a path/App.app/App"))
        self.assertAlmostEqual(s.cpu_seconds, 7425.67)
        self.assertEqual(s.rss_bytes, 2097152)
        self.assertEqual(s.cpu_resolution_seconds, .01)

    def test_darwin_hours_and_days(self):
        s = m.parse_ps("123 Tue Nov 10 12:30:10 2026 1-02:03:04.50 1 /App", 123, "/App")
        self.assertEqual(s.cpu_seconds, 93784.5)

    def test_darwin_rejects_other_pid_executable_args_and_invalid_time(self):
        for pid, executable, cpu in [(124, "/App", "0:00.00"), (123, "/Other", "0:00.00"),
                                     (123, "/App --secret", "0:00.00"), (123, "/App", "0:99.00"),
                                     (123, "/App", "0.1")]:
            with self.subTest(pid=pid, executable=executable, cpu=cpu), self.assertRaises(m.ProbeError):
                m.parse_ps(f"{pid} Tue Nov 10 12:30:10 2026 {cpu} 1 {executable}", 123, "/App")

    def test_linux_comm_parentheses_and_spaces(self):
        self.assertEqual(m.parse_stat(stat(), 123), (456, 110))

    def test_linux_bad_stat_pid_and_zombie(self):
        for text in ("no", stat(pid=12), stat(ticks=-20), stat(state="Z")):
            with self.subTest(text=text), self.assertRaises(m.ProbeError):
                m.parse_stat(text, 123)


class ProbeTests(unittest.TestCase):
    def test_android_exact_target_and_primary_process_only(self):
        fake = AndroidFake()
        probe = m.AndroidProbe(DEVICE, PACKAGE, fake)
        probe.prepare()
        s = probe.snapshot()
        self.assertEqual(s.cpu_seconds, 1.1)
        self.assertEqual(s.rss_bytes, 2097152)
        self.assertEqual(s.identity, (123, 456, PACKAGE))
        self.assertTrue(all(c == ["adb", "devices", "-l"] or c[:3] == ["adb", "-s", DEVICE]
                            for c in fake.calls))
        self.assertFalse(any(word in ("install", "uninstall", "start", "force-stop", "input", "root")
                             for c in fake.calls for word in c))

    def test_android_missing_offline_duplicate_target(self):
        for devices in ("", f"{DEVICE} unauthorized\n", f"{DEVICE} device\n{DEVICE} device\n"):
            fake = AndroidFake()
            fake.devices = devices
            with self.subTest(devices=devices), self.assertRaises(m.ProbeError):
                m.AndroidProbe(DEVICE, PACKAGE, fake).prepare()
            self.assertEqual(len(fake.calls), 1)

    def test_android_requires_single_primary_process_and_clock_ticks(self):
        for field, value in (("rows", "PID NAME\n"), ("rows", f"123 {PACKAGE}\n124 {PACKAGE}\n"),
                             ("hz", "unknown\n"), ("hz", "0\n")):
            fake = AndroidFake()
            setattr(fake, field, value)
            with self.subTest(field=field, value=value), self.assertRaises(m.ProbeError):
                m.AndroidProbe(DEVICE, PACKAGE, fake).prepare()

    def test_android_rss_permission_and_process_name_fail_closed(self):
        for field, value in (("rss", "Name: app\n"), ("name", "another.app")):
            fake = AndroidFake()
            probe = m.AndroidProbe(DEVICE, PACKAGE, fake)
            probe.prepare()
            setattr(fake, field, value)
            with self.subTest(field=field), self.assertRaises(m.ProbeError):
                probe.snapshot()

    def test_android_restart_inside_sample_fails(self):
        fake = AndroidFake()
        def read(argv):
            output = fake(argv)
            if argv[-1] == "/proc/123/cmdline":
                fake.started += 1
            return output
        probe = m.AndroidProbe(DEVICE, PACKAGE, read)
        probe.prepare()
        with self.assertRaisesRegex(m.ProbeError, "changed_during"):
            probe.snapshot()

    def test_simulator_resolves_installed_bundle_and_requires_exact_path(self):
        with tempfile.TemporaryDirectory() as root:
            app = Path(root) / "Sample.app"
            app.mkdir()
            (app / "App").write_text("fixture")
            (app / "Info.plist").write_bytes(plistlib.dumps({"CFBundleIdentifier": PACKAGE,
                                                           "CFBundleExecutable": "App"}))
            calls = []
            def read(argv):
                calls.append(argv)
                if argv[2:4] == ["list", "devices"]:
                    return json.dumps({"devices": {"runtime": [{"udid": "UUID", "state": "Booted"}]}})
                if "get_app_container" in argv:
                    return str(app) + "\n"
                if argv[0] == "/bin/ps":
                    return f"123 Tue Nov 10 12:30:10 2026 0:01.00 100 {app}/App\n"
                raise AssertionError(argv)
            probe = m.SimulatorProbe("UUID", PACKAGE, 123, read)
            probe.prepare()
            self.assertEqual(probe.snapshot().cpu_seconds, 1)
            self.assertTrue(all("launch" not in c and "install" not in c for c in calls))
            self.assertIn("comm=", calls[-1])
            self.assertNotIn("command=", calls[-1])

    def test_simulator_refuses_shutdown(self):
        def read(argv):
            return json.dumps({"devices": {"runtime": [{"udid": "UUID", "state": "Shutdown"}]}})
        with self.assertRaisesRegex(m.ProbeError, "not_booted"):
            m.SimulatorProbe("UUID", PACKAGE, 123, read).prepare()

    def test_simulator_malformed_inventory_is_structured_failure(self):
        for inventory in ([], {"devices": []}, {"devices": {"runtime": {}}},
                          {"devices": {"runtime": ["bad"]}}, {"devices": {"runtime": [{}]}}):
            with self.subTest(inventory=inventory):
                probe = m.SimulatorProbe("UUID", PACKAGE, 123, lambda _: json.dumps(inventory))
                result = m.collect(probe, intervals=2)
                self.assertEqual(result["status"], "blocked")
                self.assertEqual(result["summary"], {"status": "not_run"})


class CollectionTests(unittest.TestCase):
    def rows(self, *, identity=(1, 2, "app"), cpu=2):
        return [{"midpoint": 10, "snapshot": m.Snapshot((1, 2, "app"), 1, 100, .01)},
                {"midpoint": 15, "snapshot": m.Snapshot(identity, cpu, 200, .01)}]

    def test_cpu_is_interval_not_lifetime_and_can_exceed_one_core(self):
        summary = m.summarize(self.rows(cpu=11))
        self.assertEqual(summary["cpu_percent_one_core"], 200)
        self.assertEqual(summary["rss_median_bytes"], 150)
        self.assertEqual(summary["rss_max_bytes"], 200)
        self.assertNotIn("total_rss_bytes", summary)

    def test_reused_pid_counter_reset_and_missing_samples_are_not_success(self):
        for rows in (self.rows(identity=(1, 3, "app")), self.rows(cpu=0), []):
            with self.subTest(rows=rows), self.assertRaises(m.ProbeError):
                m.summarize(rows)

    def test_timing_validation(self):
        for midpoint in (10, 9, float("nan")):
            rows = self.rows()
            rows[1]["midpoint"] = midpoint
            with self.subTest(midpoint=midpoint), self.assertRaises(m.ProbeError):
                m.summarize(rows)

    def test_collect_separates_samples_and_unmeasured_categories(self):
        fake = AndroidFake()
        now = [0]
        def clock():
            now[0] += .1
            return now[0]
        def sleep(seconds):
            now[0] += seconds
            fake.ticks += 100
        probe = m.AndroidProbe(DEVICE, PACKAGE, fake, clock=clock)
        result = m.collect(probe, intervals=2, interval_seconds=5, clock=clock, sleep=sleep)
        self.assertEqual(result["status"], "success")
        self.assertEqual(len(result["samples"]), 3)
        self.assertAlmostEqual(result["summary"]["elapsed_seconds"], 10.8)
        self.assertEqual(result["coverage"]["battery_energy"], "not_run")
        self.assertEqual(result["coverage"]["foreground_idle"], "not_run")
        self.assertNotIn("PRIVATE_ARGUMENT", json.dumps(result))
        self.assertNotIn("identity", json.dumps(result))

    def test_cpu_timestamp_tracks_final_stat_not_prior_adb_latency(self):
        fake = AndroidFake()
        now = [0.0]
        status_calls = [0]
        def read(argv):
            if argv[-1] == "/proc/123/status":
                status_calls[0] += 1
                now[0] += 1 if status_calls[0] == 1 else 3
            else:
                now[0] += .1
            fake.ticks = int(round(now[0] * 100))
            return fake(argv)
        def sleep(seconds):
            now[0] += seconds
        probe = m.AndroidProbe(DEVICE, PACKAGE, read, clock=lambda: now[0])
        result = m.collect(probe, intervals=2, clock=lambda: now[0], sleep=sleep)
        self.assertEqual(result["status"], "success")
        # The final stat read itself is always 0.1 s; earlier status latency varies.
        self.assertAlmostEqual(result["summary"]["cpu_percent_one_core"], 100)
        self.assertNotEqual(result["samples"][0]["probe_duration_seconds"],
                            result["samples"][1]["probe_duration_seconds"])
        self.assertTrue(all(abs(s["cpu_observation_duration_seconds"] - .1) < 1e-8
                            for s in result["samples"]))
        self.assertLess(result["summary"]["elapsed_min_seconds"], result["summary"]["elapsed_seconds"])
        self.assertGreater(result["summary"]["elapsed_max_seconds"], result["summary"]["elapsed_seconds"])

    def test_partial_failure_retains_samples_but_never_aggregates(self):
        fake = AndroidFake()
        def sleep(_):
            fake.rss = "permission denied\n"
        result = m.collect(m.AndroidProbe(DEVICE, PACKAGE, fake), intervals=2, sleep=sleep)
        self.assertEqual(result["status"], "blocked")
        self.assertEqual(result["error"], "rss_unavailable")
        self.assertEqual(len(result["samples"]), 1)
        self.assertEqual(result["summary"], {"status": "not_run"})
        self.assertEqual(result["coverage"]["process_cpu"], "not_run")

    def test_command_output_and_timeout_errors_are_fixed_codes(self):
        from devtools.desktop_run_record import CommandCapture
        for returncode, timed_out, truncated, expected in ((1, False, False, "command_failed"),
                (0, True, False, "command_timeout"), (0, False, True, "command_output_truncated")):
            capture = CommandCapture("SECRET", "SECRET", returncode,
                                     {"stdout_truncated": truncated, "stderr_truncated": False}, timed_out)
            with patch.object(m, "_run_bounded", return_value=capture), self.assertRaisesRegex(m.ProbeError, expected):
                m.read_command(["fake"])


class ContextTests(unittest.TestCase):
    def test_absent_context_remains_explicitly_unrecorded(self):
        context = m.experiment_context(None)
        self.assertEqual(context["source"], "operator_declared_not_verified")
        self.assertTrue(all(value == "not_recorded" for value in context["fields"].values()))
        fingerprint = m.observer_fingerprint()
        self.assertTrue(fingerprint["python"])
        self.assertEqual(len(fingerprint["source_sha256"]), 3)
        self.assertTrue(all(len(value) == 64 for value in fingerprint["source_sha256"].values()))

    def test_context_allowlist_and_bounded_plain_strings(self):
        with tempfile.TemporaryDirectory() as root:
            path = Path(root) / "context.json"
            path.write_text(json.dumps({"device_model": "test phone", "charging_state": "battery",
                                        "patch_sha256": "a" * 64}))
            context = m.experiment_context(path)
            self.assertEqual(context["fields"]["charging_state"], "battery")
            self.assertEqual(context["fields"]["xcode"], "not_recorded")
            for value in ({"password": "not allowed"}, {"brightness": 50}, {"device_model": "x" * 129},
                          {"device_model": "bad\nvalue"}, {"patch_sha256": "abc"}, []):
                path.write_text(json.dumps(value))
                with self.subTest(value=value), self.assertRaises(ValueError):
                    m.experiment_context(path)
            path.write_text(" " * 16385)
            with self.assertRaises(ValueError):
                m.experiment_context(path)


class CLITests(unittest.TestCase):
    def args(self, root):
        return ["--os", "android", "--device", DEVICE, "--app-id", PACKAGE,
                "--build-mode", "release", "--source-revision", "uncommitted",
                "--artifact-sha256", "a" * 64, "--record-root", str(root), "--experiment-id", "trial-1"]

    def test_plan_has_no_device_calls_and_no_overwrite(self):
        with tempfile.TemporaryDirectory() as root, patch.object(m, "read_command", side_effect=AssertionError):
            args = self.args(root) + ["--plan"]
            with contextlib.redirect_stdout(io.StringIO()):
                self.assertEqual(m.main(args), 0)
            path = Path(root) / "trial-1" / "measurement-record.json"
            raw = path.read_bytes()
            record = json.loads(raw)
            self.assertEqual(record["mode"], "plan")
            self.assertEqual(record["measurement"]["status"], "not_run")
            self.assertEqual(path.stat().st_mode & 0o777, 0o600)
            self.assertNotIn(DEVICE, raw.decode())
            with contextlib.redirect_stderr(io.StringIO()), self.assertRaises(SystemExit):
                m.main(args)
            self.assertEqual(path.read_bytes(), raw)

    def test_blocked_actual_run_is_persisted_without_raw_diagnostics(self):
        with tempfile.TemporaryDirectory() as root:
            probe = m.AndroidProbe(DEVICE, PACKAGE, lambda _: "List of devices attached\n")
            with patch.object(m, "AndroidProbe", return_value=probe), contextlib.redirect_stdout(io.StringIO()):
                self.assertEqual(m.main(self.args(root)), 1)
            path = Path(root) / "trial-1" / "measurement-record.json"
            record = json.loads(path.read_text())
            self.assertEqual(record["mode"], "actual")
            self.assertEqual(record["measurement"]["status"], "blocked")
            self.assertEqual(record["measurement"]["summary"], {"status": "not_run"})

    def test_invalid_inputs_rejected_without_commands(self):
        with tempfile.TemporaryDirectory() as root:
            for extra in (["--pid", "123"], ["--intervals", "1"], ["--interval-seconds", "1"],
                          ["--intervals", "60", "--interval-seconds", "60"],
                          ["--experiment-id", "../bad"], ["--device", "-all"],
                          ["--os", "ios-simulator"]):
                with self.subTest(extra=extra), contextlib.redirect_stderr(io.StringIO()), self.assertRaises(SystemExit):
                    m.parse_args(self.args(root) + extra)
            self.assertEqual(list(Path(root).iterdir()), [])


if __name__ == "__main__":
    unittest.main()
