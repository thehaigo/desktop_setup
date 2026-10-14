# Repeatable Android baseline

`mix desktop.baseline --os android` measures an existing APK on one explicitly selected, already available ADB target. It does not build the Phoenix release or APK, start or stop an emulator, or configure IEx/reload. Fake ADB fixtures cover the task's command and cleanup behavior. A real three-sample run also completed on a temporary Android 35 arm64 Play Store AVD; see the recorded results below. Physical-device behavior and comparative performance remain unverified.

## Run contract

Every input is explicit. The selected serial must appear exactly once in `adb devices -l` and be in `device` state. `--app-id` is a package name such as `com.example.yourapp`. `aapt dump badging` must identify that exact package and a launch activity. The output directory must not exist and its parent must already exist.

```bash
mix desktop.baseline --os android \
  --device ADB_SERIAL \
  --artifact /absolute/path/to/app-debug.apk \
  --app-id com.example.yourapp \
  --build-mode debug \
  --source-revision a1b2c3d \
  --samples 3 \
  --order initial-then-relaunch \
  --output-dir /absolute/path/to/new-baseline-directory \
  --ready-label "LiveView ready" \
  --action-label "Increment" \
  --response-before 0 \
  --response-after 1 \
  --state-semantics reset_on_launch \
  --plan
```

`--samples` accepts 2 through 20. `--state-semantics` accepts `reset_on_launch` or `not_measured`. The build mode and source revision describe artifact provenance; the task does not infer them from the APK. `--plan` validates local inputs and emits Observation v1 with all measurements `not_run`; it does not call ADB. Remove `--plan` to execute.

## Target and install ownership

Actual execution checks the APK identity and exact selected serial, then queries whether that package is installed on that target. It blocks if the package already exists, if target state is missing/ambiguous, or if package state cannot be established. Install uses `adb -s SERIAL install APK` without replacement. All later device operations also include the exact `-s SERIAL` selector.

The task only removes an install after its install command succeeded in this run. After a launch attempt it force-stops that exact package before uninstalling it. If installation times out or its output is truncated, it reports the outcome as unknown and does not claim ownership or force-stop/uninstall the package. The tool does not offer a keep-installed or receipt-based reuse mode for Android.

## Measurements

| Metric | Start | Stop | Coverage |
| --- | --- | --- | --- |
| `launch_to_visible` | Immediately before `am start -W` | The exact ready label first appears in the app's UIAutomator accessibility hierarchy | Activity launch through visible ready signal |
| `liveview_event_round_trip` | Immediately before the ADB tap command | The exact response-after label first appears in the hierarchy | Selected UI action through visible response |

The ready and response labels match node `text` or `content-desc`. The action label must identify a clickable node with valid screen bounds. UI hierarchy is polled every 250 ms for at most 20 seconds per label wait. A random temporary hierarchy file is dumped, read, and removed on the selected target. The configured overall run timeout defaults to 420 seconds and accepts 30 through 1800 seconds.

The response-before and response-after labels must be different. The response-before label must be visible and the response-after label must be absent before the tap; an already visible after-label is a failed, not_run event measurement. The measurement command deadline is the configured overall timeout. Temporary hierarchy-file removal may use up to 5 seconds beyond that deadline. Run-owned app cleanup has a separate 30-second total budget, with at most 10 seconds per force-stop or uninstall command. These budgets are included in baseline.configuration.command_budgets_ms; the top-level elapsed time includes cleanup.

Both reported durations are measured by the host test harness from immediately before its ADB operation to the first UIAutomator hierarchy observation. They include command dispatch, hierarchy dumps, and the up-to-250ms polling wait. Launch-to-visible therefore includes the `am start -W` call and readiness observation; event round-trip includes the tap and response observation. These are harness-to-visible durations, not isolated Phoenix, WebView, transport, or paint timings.

The first sample is `initial_after_install`. Later samples force-stop and relaunch the same run-owned install. `state_behavior` only reports the configured visible response label; it does not prove persistence across backgrounding.

RSS is sampled after each UI sample by matching the exact package in `ps -A -o PID,NAME` and reading `/proc/PID/status`. The reported app RSS covers only the primary process whose name equals the package. It excludes `package:service` processes and the WebView renderer. WebView-attributed and unknown RSS remain `not_run`; values are never summed. RSS is a diagnostic snapshot and is not part of the launch duration.

The optional `bridge-lifecycle.json` contains only timestamp, PID, and fixed allowlisted lifecycle events, plus allowlisted runtime config key names. Raw `logcat` output and arbitrary message text are not written to the report. The output includes `baseline.json`, which adds an Observation v1 envelope, step results, per-sample metrics, artifact hash, target/tool fingerprints, and verification status.

## Verification state

test/desktop_setup/devex/android_baseline_test.exs uses fake ADB and aapt runners. It covers plan output, distinct/transitioning response labels, successful two-sample measurement and cleanup, cleanup timeout caps with measured fake-run elapsed time, multi-target exact selection, preinstalled package refusal, unknown/duplicate targets, timeout/truncated install ownership, launch timeout cleanup, UI hierarchy parsing, and log sanitization. These tests do not verify a real Android emulator/device, Android power, all app subprocess RSS, or IEx/reload.

### Real Android AVD baseline (2026-10-09)

One fresh no-database debug APK completed the actual task on an isolated Android 35 arm64 Play Store AVD: install ownership, ready-label wait, three event round-trips, primary app RSS sampling, static logs, and owned-install cleanup all succeeded. The UI exposes the counter value as an exact numeric accessibility node so the task can detect `0` before the action and `1` afterward. An initial attempt with the combined `Count: 0` text did not meet this exact-label contract; the fixture was adjusted, its generated-app tests passed, and the subsequent 3-sample run succeeded.

| Sample | Launch to visible (ms) | LiveView event round-trip (ms) | Primary app RSS (bytes) |
| --- | ---: | ---: | ---: |
| 1 (initial install) | 8,946 | 2,082 | 301,146,112 |
| 2 (relaunch) | 6,197 | 2,019 | 311,095,296 |
| 3 (relaunch) | 6,285 | 2,026 | 312,320,000 |

These are diagnostic observations from one debug artifact and one AVD, without a control APK or profile comparison. RSS covers only the primary app process; it excludes the WebView renderer and service/unknown processes. No CPU, power/energy, or physical-device measurement was made, so the run does not demonstrate a performance improvement. The dedicated AVD was shut down and its temporary home removed. Sanitized summary (mode 0600): `/private/tmp/desktop-new-liveview-acceptance-20261009-r8/android-baseline/android-baseline-summary.json`, SHA-256 `9d2a7428a1244b9dbf161c5ee3e22fc67e8d695329dbc878a90422c8697da094`. The summary excludes PIDs and ADB target serials.

### Temporary Android AVD app smoke (2026-10-09)

A fresh no-database ElixirDesktop sample APK passed identity verification, install, and launch through `mix desktop.run` on a newly created Android 35 arm64 AVD. The screen displayed `WebView event: accepted`; after tapping `Increment`, it displayed `Count: 1`. `mix desktop.logs` returned 166 bounded sanitized records, including the smoke event marker. This verifies that app's embedded BEAM/LiveView/WebView interaction and the Android run/log path on that AVD. It does not execute `mix desktop.baseline`, estimate cold launch or RSS, verify a physical device, or measure CPU/energy. The AVD was shut down and its temporary home removed. Machine record: `/private/tmp/desktop-new-liveview-acceptance-20261009-r8/desktop-devex-gate-record.json` (SHA-256 `a7963c027a14950b5a99e0190b58cc69fd7e718e46120a11c9064f46e285100b`, mode 0600).
