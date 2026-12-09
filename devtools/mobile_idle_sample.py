#!/usr/bin/env python3
"""Read CPU/RSS of one already-running mobile app; never install or launch it.

Complements desktop.baseline. This is a no-input process observation, not proof
of foreground idle, total app memory, battery draw, or a performance improvement.
"""
from __future__ import annotations

import argparse
import hashlib
import json
import math
import os
import platform
import plistlib
import re
import statistics
import time
from dataclasses import dataclass
from datetime import datetime, timezone
from pathlib import Path

try:
    from .desktop_run_record import _run_bounded
    from .measurement_record import create_record
except ImportError:
    from desktop_run_record import _run_bounded
    from measurement_record import create_record


CONTEXT_FIELDS = (
    "device_model", "device_os", "display_state", "brightness", "network",
    "charging_state", "thermal_state", "settle_seconds", "readiness_before",
    "readiness_after", "otp", "elixir", "xcode", "jdk", "android_sdk", "ndk",
    "runtime_manifest_sha256", "patch_sha256",
)


def experiment_context(path):
    """Keep missing controls explicit; context is operator attestation, not a probe."""
    context = dict.fromkeys(CONTEXT_FIELDS, "not_recorded")
    if path is not None:
        if path.stat().st_size > 16384:
            raise ValueError("context file exceeds 16 KiB")
        value = json.loads(path.read_text(encoding="utf-8"))
        if not isinstance(value, dict) or set(value) - set(CONTEXT_FIELDS):
            raise ValueError("context contains unknown fields")
        for key, item in value.items():
            if (not isinstance(item, str) or not 1 <= len(item) <= 128 or
                    any(ord(c) < 32 or ord(c) == 127 for c in item)):
                raise ValueError("context values must be short plain strings")
            if key.endswith("_sha256") and item != "not_recorded" and not re.fullmatch(r"[a-f0-9]{64}", item):
                raise ValueError("context SHA-256 must be lowercase hex or not_recorded")
        context.update(value)
    return {"source": "operator_declared_not_verified", "fields": context}


def observer_fingerprint():
    root = Path(__file__).resolve().parent
    return {"python": platform.python_version(), "host_os": platform.system(),
            "host_os_release": platform.release(), "host_architecture": platform.machine(),
            "source_sha256": {name: hashlib.sha256((root / name).read_bytes()).hexdigest()
                              for name in ("mobile_idle_sample.py", "desktop_run_record.py", "measurement_record.py")}}


class ProbeError(Exception):
    """Fixed diagnostic code; never stores raw command output."""


def read_command(argv):
    try:
        result = _run_bounded(argv, max_bytes_per_stream=262144,
                              timeout_seconds=10, env={**os.environ, "LC_ALL": "C"})
    except OSError as error:
        raise ProbeError("command_unavailable") from error
    if result.timed_out:
        raise ProbeError("command_timeout")
    if result.limits["stdout_truncated"] or result.limits["stderr_truncated"]:
        raise ProbeError("command_output_truncated")
    if result.returncode != 0:
        raise ProbeError("command_failed")
    return result.stdout


@dataclass(frozen=True)
class Snapshot:
    identity: tuple
    cpu_seconds: float
    rss_bytes: int
    cpu_resolution_seconds: float
    cpu_read_started: float | None = None
    cpu_read_finished: float | None = None


def parse_ps(text, expected_pid, expected_executable):
    # comm, not command/args, avoids collecting launch arguments or credentials.
    pattern = (r"\s*(\d+)\s+([A-Z][a-z]{2}\s+[A-Z][a-z]{2}\s+\d{1,2}\s+"
               r"\d{2}:\d{2}:\d{2}\s+\d{4})\s+([\d:.\-]+)\s+(\d+)\s+(.+)\s*")
    match = re.fullmatch(pattern, text.strip())
    if not match:
        raise ProbeError("ps_format_unavailable")
    pid, started, cpu, rss, executable = match.groups()
    if int(pid) != expected_pid or executable != str(expected_executable):
        raise ProbeError("process_identity_mismatch")
    # Darwin ps TIME is cumulative minutes:seconds.centiseconds; hours/days
    # are also accepted explicitly, rather than confusing lifetime %CPU with CPU time.
    match = re.fullmatch(r"(?:(\d+)-)?(?:(\d+):)?(\d+):(\d{2})\.(\d{2})", cpu)
    if not match:
        raise ProbeError("cpu_time_format_unavailable")
    days, hours, minutes, seconds, centiseconds = match.groups()
    if int(seconds) >= 60 or (hours is not None and int(minutes) >= 60):
        raise ProbeError("cpu_time_format_unavailable")
    total = (int(days or 0) * 86400 + int(hours or 0) * 3600 +
             int(minutes) * 60 + int(seconds) + int(centiseconds) / 100)
    return Snapshot((int(pid), " ".join(started.split()), executable),
                    total, int(rss) * 1024, .01)


def parse_stat(text, pid):
    # Linux comm may contain spaces and ')'; fields after the last ')' are fixed.
    match = re.fullmatch(r"(\d+) \(.*\) (.+)", text.strip())
    if not match or int(match[1]) != pid:
        raise ProbeError("proc_stat_format_unavailable")
    fields = match[2].split()
    try:
        user, system, started = int(fields[11]), int(fields[12]), int(fields[19])
        if min(user, system, started) < 0 or fields[0] in ("Z", "X", "x"):
            raise ValueError
    except (ValueError, IndexError) as error:
        raise ProbeError("proc_stat_format_unavailable") from error
    return started, user + system


class AndroidProbe:
    def __init__(self, device, app_id, read=read_command, clock=time.monotonic):
        self.device, self.app_id, self.read, self.clock = device, app_id, read, clock
        self.metadata = {}

    def adb(self, *args):
        return self.read(["adb", "-s", self.device, *args])

    def prepare(self):
        rows = [line.split() for line in self.read(["adb", "devices", "-l"]).splitlines()]
        matches = [row for row in rows if row and row[0] == self.device]
        if len(matches) != 1 or len(matches[0]) < 2 or matches[0][1] != "device":
            raise ProbeError("target_unavailable_or_ambiguous")
        rows = [line.split() for line in self.adb("shell", "ps", "-A", "-o", "PID,NAME").splitlines()]
        matches = [row for row in rows if len(row) == 2 and row[1] == self.app_id]
        if len(matches) != 1 or not matches[0][0].isdigit():
            raise ProbeError("exact_primary_process_unavailable")
        self.pid = int(matches[0][0])
        if self.pid <= 0:
            raise ProbeError("exact_primary_process_unavailable")
        tick_text = self.adb("shell", "getconf", "CLK_TCK").strip()
        if not re.fullmatch(r"[0-9]{1,7}", tick_text) or not 1 <= int(tick_text) <= 1000000:
            raise ProbeError("clock_ticks_unavailable")
        self.ticks = int(tick_text)
        qemu = self.adb("shell", "getprop", "ro.kernel.qemu").strip()
        self.metadata = {"target_kind": "emulator" if qemu == "1" else "unverified",
                         "clock_ticks_per_second": self.ticks}

    def snapshot(self):
        # Only fixed proc filenames and a validated numeric PID cross the shell.
        prefix = f"/proc/{self.pid}/"
        before = parse_stat(self.adb("shell", "cat", prefix + "stat"), self.pid)
        name = self.adb("shell", "cat", prefix + "cmdline").split("\0", 1)[0]
        if name != self.app_id:
            raise ProbeError("process_identity_mismatch")
        status = self.adb("shell", "cat", prefix + "status")
        cpu_read_started = self.clock()
        after = parse_stat(self.adb("shell", "cat", prefix + "stat"), self.pid)
        cpu_read_finished = self.clock()
        rss = re.findall(r"^VmRSS:\s+(\d+)\s+kB\s*$", status, re.MULTILINE)
        if before[0] != after[0] or after[1] < before[1]:
            raise ProbeError("process_changed_during_sample")
        if len(rss) != 1:
            raise ProbeError("rss_unavailable")
        return Snapshot((self.pid, after[0], self.app_id), after[1] / self.ticks,
                        int(rss[0]) * 1024, 1 / self.ticks, cpu_read_started, cpu_read_finished)


class SimulatorProbe:
    def __init__(self, device, app_id, pid, read=read_command):
        self.device, self.app_id, self.pid, self.read = device, app_id, pid, read
        self.metadata = {"target_kind": "ios_simulator"}

    def prepare(self):
        try:
            inventory = json.loads(self.read(["xcrun", "simctl", "list", "devices", "--json"]))
            if (not isinstance(inventory, dict) or not isinstance(inventory.get("devices"), dict)
                    or any(not isinstance(devices, list) for devices in inventory["devices"].values())
                    or any(not isinstance(d, dict) for devices in inventory["devices"].values() for d in devices)):
                raise ProbeError("simulator_inventory_invalid")
            matches = [d for devices in inventory["devices"].values() for d in devices
                       if d.get("udid") == self.device]
            if len(matches) != 1 or matches[0]["state"] != "Booted":
                raise ProbeError("target_not_booted_or_ambiguous")
            path = self.read(["xcrun", "simctl", "get_app_container", self.device,
                              self.app_id, "app"]).strip()
            container = Path(path)
            if not container.is_absolute() or container.suffix != ".app":
                raise ProbeError("installed_container_unavailable")
            with (container / "Info.plist").open("rb") as source:
                info = plistlib.load(source)
            executable = info["CFBundleExecutable"]
            if (info["CFBundleIdentifier"] != self.app_id or not isinstance(executable, str)
                    or not executable or Path(executable).name != executable):
                raise ProbeError("installed_identity_mismatch")
            self.executable = container / executable
            if not self.executable.is_file():
                raise ProbeError("installed_executable_unavailable")
        except (ValueError, OSError, KeyError, TypeError, plistlib.InvalidFileException) as error:
            raise ProbeError("simulator_identity_unavailable") from error

    def snapshot(self):
        output = self.read(["/bin/ps", "-p", str(self.pid), "-o", "pid=", "-o", "lstart=",
                            "-o", "time=", "-o", "rss=", "-o", "comm="])
        return parse_ps(output, self.pid, self.executable)


def summarize(samples):
    if len(samples) < 2:
        raise ProbeError("insufficient_samples")
    intervals = []
    identity = samples[0]["snapshot"].identity
    for previous, current in zip(samples, samples[1:]):
        p, c = previous["snapshot"], current["snapshot"]
        if p.identity != identity or c.identity != identity:
            raise ProbeError("process_changed_between_samples")
        elapsed = current["midpoint"] - previous["midpoint"]
        cpu = c.cpu_seconds - p.cpu_seconds
        if elapsed <= 0 or cpu < 0:
            raise ProbeError("nonmonotonic_sample")
        if not math.isfinite(elapsed) or not math.isfinite(cpu):
            raise ProbeError("nonfinite_sample")
        elapsed_min = current.get("observation_start", current["midpoint"]) - previous.get("observation_finish", previous["midpoint"])
        elapsed_max = current.get("observation_finish", current["midpoint"]) - previous.get("observation_start", previous["midpoint"])
        if elapsed_min <= 0 or elapsed_max < elapsed_min:
            raise ProbeError("cpu_observation_windows_overlap")
        intervals.append({"elapsed_seconds": elapsed, "cpu_seconds": cpu,
                          "elapsed_min_seconds": elapsed_min, "elapsed_max_seconds": elapsed_max,
                          "cpu_percent_one_core": 100 * cpu / elapsed})
    elapsed = sum(i["elapsed_seconds"] for i in intervals)
    cpu = sum(i["cpu_seconds"] for i in intervals)
    elapsed_min = samples[-1].get("observation_start", samples[-1]["midpoint"]) - samples[0].get("observation_finish", samples[0]["midpoint"])
    elapsed_max = samples[-1].get("observation_finish", samples[-1]["midpoint"]) - samples[0].get("observation_start", samples[0]["midpoint"])
    return {"status": "success", "elapsed_seconds": elapsed, "cpu_seconds": cpu,
            "elapsed_min_seconds": elapsed_min, "elapsed_max_seconds": elapsed_max,
            "cpu_percent_one_core": 100 * cpu / elapsed,
            "rss_median_bytes": statistics.median(s["snapshot"].rss_bytes for s in samples),
            "rss_max_bytes": max(s["snapshot"].rss_bytes for s in samples),
            "intervals": intervals}


def collect(probe, *, intervals=12, interval_seconds=5, clock=time.monotonic, sleep=time.sleep):
    result = {"status": "not_run", "error": None, "samples": [], "summary": {"status": "not_run"},
              "metadata": {}, "coverage": {"process_cpu": "not_run", "primary_process_rss": "not_run",
              "foreground_idle": "not_run", "webkit_rss": "not_run", "beam_allocated_memory": "not_run",
              "battery_energy": "not_run", "wakeups": "not_run"}}
    samples = []
    try:
        probe.prepare()
        result["metadata"] = probe.metadata
        for index in range(intervals + 1):
            if index:
                sleep(interval_seconds)
            started = clock()
            snapshot = probe.snapshot()
            finished = clock()
            if finished < started or not all(math.isfinite(v) for v in (started, finished)):
                raise ProbeError("nonmonotonic_sample")
            if samples and snapshot.identity != samples[0]["snapshot"].identity:
                raise ProbeError("process_changed_between_samples")
            observed_start = snapshot.cpu_read_started if snapshot.cpu_read_started is not None else started
            observed_finish = snapshot.cpu_read_finished if snapshot.cpu_read_finished is not None else finished
            if not started <= observed_start <= observed_finish <= finished:
                raise ProbeError("cpu_observation_clock_mismatch")
            samples.append({"midpoint": (observed_start + observed_finish) / 2, "snapshot": snapshot,
                            "observation_start": observed_start, "observation_finish": observed_finish})
            result["samples"].append({"index": index, "elapsed_seconds": samples[-1]["midpoint"] - samples[0]["midpoint"],
                "probe_duration_seconds": finished - started,
                "cpu_observation_duration_seconds": observed_finish - observed_start, "rss_bytes": snapshot.rss_bytes,
                "cpu_seconds_since_process_start": snapshot.cpu_seconds,
                "cpu_resolution_seconds": snapshot.cpu_resolution_seconds})
        result["summary"] = summarize(samples)
        result["status"] = "success"
        result["coverage"].update(process_cpu="success", primary_process_rss="success")
    except ProbeError as error:
        result["status"] = "blocked"
        result["error"] = str(error)
        # Retain partial raw numeric samples for diagnosis, never aggregate them.
        result["summary"] = {"status": "not_run"}
    return result


def parse_args(argv=None):
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--os", choices=("ios-simulator", "android"), required=True)
    parser.add_argument("--device", required=True)
    parser.add_argument("--app-id", required=True)
    parser.add_argument("--pid", type=int)
    parser.add_argument("--build-mode", choices=("debug", "release"), required=True)
    parser.add_argument("--source-revision", required=True)
    parser.add_argument("--artifact-sha256", required=True)
    parser.add_argument("--intervals", type=int, default=12)
    parser.add_argument("--interval-seconds", type=int, default=5)
    parser.add_argument("--record-root", type=Path, required=True)
    parser.add_argument("--experiment-id", required=True)
    parser.add_argument("--context-json", type=Path)
    parser.add_argument("--plan", action="store_true")
    args = parser.parse_args(argv)
    if not re.fullmatch(r"[A-Za-z0-9_]+(?:\.[A-Za-z0-9_-]+)+", args.app_id):
        parser.error("invalid app identifier")
    if not re.fullmatch(r"[A-Za-z0-9][A-Za-z0-9._:-]{0,127}", args.device):
        parser.error("invalid exact target identifier")
    if args.os == "ios-simulator" and (args.pid is None or args.pid <= 0):
        parser.error("iOS Simulator requires --pid for the already-running app")
    if args.os == "android" and args.pid is not None:
        parser.error("Android resolves the primary process; omit --pid")
    if not re.fullmatch(r"[a-fA-F0-9]{7,40}|uncommitted", args.source_revision):
        parser.error("invalid source revision")
    if not re.fullmatch(r"[a-f0-9]{64}", args.artifact_sha256):
        parser.error("artifact SHA-256 must be 64 lowercase hex digits")
    if not 2 <= args.intervals <= 60 or not 5 <= args.interval_seconds <= 60:
        parser.error("require 2-60 intervals and 5-60 seconds between probes")
    if args.intervals * args.interval_seconds > 600:
        parser.error("nominal no-input window must not exceed 600 seconds")
    if not re.fullmatch(r"[a-z0-9][a-z0-9-]{0,63}", args.experiment_id):
        parser.error("invalid experiment ID")
    if not args.record_root.is_dir() or (args.record_root / args.experiment_id).exists():
        parser.error("record root must exist and experiment ID must be unused")
    try:
        args.context = experiment_context(args.context_json)
    except (OSError, ValueError) as error:
        parser.error(str(error))
    return args


def main(argv=None):
    args = parse_args(argv)
    record = {"observer": observer_fingerprint(), "context": args.context, "schema_version": 1, "operation": "mobile_process_no_input_sample",
              "mode": "plan" if args.plan else "actual", "created_at": datetime.now(timezone.utc).isoformat(),
              "target": {"os": args.os, "app_id": args.app_id,
                         "device_id_sha256": hashlib.sha256(args.device.encode()).hexdigest()},
              "provenance": {"build_mode": args.build_mode, "source_revision": args.source_revision,
                             "artifact_sha256": args.artifact_sha256, "source": "operator_declared_not_verified"},
              "configuration": {"intervals": args.intervals, "interval_seconds": args.interval_seconds,
                                "command_timeout_seconds": 10, "max_output_bytes_per_stream": 262144},
              "limitations": ["Only the primary app process; never sum BEAM and RSS or other processes.",
                  "Host monotonic time brackets the CPU counter read; elapsed bounds and full probe duration are retained.",
                  "No UI/foreground/thermal/charging validation. No-input is not proof of idle.",
                  "One-core CPU percent may exceed 100. Zero is limited by counter resolution.",
                  "No battery, energy, power or wakeup inference. No cross-platform absolute ranking."]}
    if args.plan:
        record["measurement"] = {"status": "not_run", "samples": [], "summary": {"status": "not_run"}}
    else:
        probe = (AndroidProbe(args.device, args.app_id) if args.os == "android" else
                 SimulatorProbe(args.device, args.app_id, args.pid))
        record["measurement"] = collect(probe, intervals=args.intervals, interval_seconds=args.interval_seconds)
    try:
        path = create_record(args.record_root, args.experiment_id, record)
    except (OSError, ValueError) as error:
        raise SystemExit("Could not create private experiment record; no existing record was overwritten.") from error
    print(path)
    return 0 if args.plan or record["measurement"]["status"] == "success" else 1


if __name__ == "__main__":
    raise SystemExit(main())
