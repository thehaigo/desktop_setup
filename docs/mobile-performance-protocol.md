# Mobile performance baseline protocol

This protocol extends, rather than replaces, the existing [iOS Simulator baseline](ios-simulator-baseline.md), [Android baseline](android-baseline.md), and `mix desktop.baseline.compare`. Keep startup, UI response, process RSS, BEAM allocations, CPU, and energy as separate observations. No existing default runtime setting is changed by this work.

## Measurement matrix

| Question | Existing or added tool | Important boundary |
| --- | --- | --- |
| Initial install vs same-install process relaunch | `mix desktop.baseline` | Separate first install, first relaunch, later relaunch; do not call these storage-cold boots. |
| Native startup stages | iOS Debug `DesktopStartupTimeline` / baseline lifecycle report | BEAM request to endpoint URL combines multiple stages; no precise VM/Phoenix-ready claim. Android equivalent timed startup markers remain a follow-up. |
| First visible ready state / action response | Existing XCTest or ADB/UIAutomator baseline | Accessibility observation includes harness overhead and is not pixel-paint or isolated handler timing. Use the existing iOS clock-domain probe when needed. |
| Primary process RSS after no-input time | Existing baseline RSS; new sampler below | Excludes WebKit/Android renderer/service processes. Do not sum it with BEAM allocations. |
| Process CPU during a no-input window | `devtools/mobile_idle_sample.py` | Cumulative user+system CPU delta / host monotonic time. Not proof that UI stayed foreground or that the device was idle. |
| Physical-device energy | External device-specific instrument, separate run | Not implemented by this sampler. CPU, battery percentage, emulator and Simulator results are not power measurements. |

## Keep evidence outside disposable scratch space

Use a new directory under an existing **persistent private project results directory**, not `/tmp`. Put each baseline JSON, relevant sanitized lifecycle JSON, artifact hashes, conditions, and source/toolchain fingerprint under the same experiment ID. `measurement_record.create_record` refuses duplicate IDs and uses mode 0700 directories / 0600 JSON. It does not upload or publish results.

Record the exact app artifact hash, source revision (and patch hash for uncommitted work), native runtime manifest hash, app profile, build mode, OTP/Elixir/Xcode or JDK/SDK/NDK versions, device model, OS, screen state/brightness, network, charging state, thermal state, and observer version. Unknown fields must say `not_recorded`, not inherit an earlier run's values. The sampler's build mode, source revision, and artifact hash are explicitly **operator-declared and not independently verified**. Preserve the existing baseline's environment fingerprint alongside it. The record includes actual Python/host OS/architecture and SHA-256 hashes of the observer and its two helper modules. Optional `--context-json /path/to/conditions.json` adds operator-declared conditions/toolchain details; omitted fields remain `not_recorded`. The allowlisted plain-string fields are `device_model`, `device_os`, `display_state`, `brightness`, `network`, `charging_state`, `thermal_state`, `settle_seconds`, `readiness_before`, `readiness_after`, `otp`, `elixir`, `xcode`, `jdk`, `android_sdk`, `ndk`, `runtime_manifest_sha256`, and `patch_sha256`. The file is capped at 16 KiB, each value at 128 characters, and unknown keys are rejected. Readiness-after evidence can be saved separately after the run; the observer never converts an operator declaration into measured foreground validity.

A stable app ID or executable name alone does not prove that two builds are identical. Do not treat the sampler's process-continuity check as artifact verification. Recheck the source/installed artifact using the existing baseline receipt flow where available.

## Read-only CPU/RSS sampler

Prerequisites: an explicitly selected, already running app and already configured platform tools. The sampler never installs, launches, terminates, resets, roots, changes battery state, modifies permissions, or creates files on a device. Prepare the app with the existing authorized workflow; do not overwrite a user's installed app. For iOS, reuse a successful `--keep-installed` baseline receipt when appropriate. The Android baseline removes its run-owned install; a separate approved run/launch is needed before sampling.

Run from this checkout. The record-root directory must exist; each experiment ID must be new. Start with `--plan` (writes a private `not_run` record without device commands), then use a **different** experiment ID for the actual run.

```sh
python3 -B devtools/mobile_idle_sample.py \
  --os android --device EXACT_ADB_SERIAL --app-id com.example.sample \
  --build-mode release --source-revision EXACT_APP_REVISION \
  --artifact-sha256 EXACT_APK_SHA256 \
  --intervals 12 --interval-seconds 5 \
  --record-root /absolute/private/persistent/results --experiment-id android-a-01

python3 -B devtools/mobile_idle_sample.py \
  --os ios-simulator --device EXACT_SIMULATOR_UDID --app-id com.example.sample \
  --pid ALREADY_RUNNING_APP_PID \
  --build-mode release --source-revision EXACT_APP_REVISION \
  --artifact-sha256 EXACT_APP_TREE_SHA256 \
  --intervals 12 --interval-seconds 5 \
  --record-root /absolute/private/persistent/results --experiment-id ios-a-01
```

The nominal 60-second no-input window consists of 12 waits plus 13 probes. Real elapsed time also includes probe commands; use the recorded elapsed time, not 60, as the CPU denominator. The final Android CPU-counter read is separately bracketed, so variable latency in preceding identity/RSS reads does not shift its timestamp. Elapsed minimum/maximum bounds retain command observation uncertainty; RSS and CPU are not atomic snapshots. Record pre/post ready screen evidence **outside** the interval. A screenshot/accessibility dump during the interval itself can disturb the measurement. This tool does not automate or attest that check, so `foreground_idle` stays `not_run` even when CPU/RSS sampling succeeds.

Android requires exact serial selection, one exact package-name primary process, readable `/proc/PID/stat`, `/proc/PID/status`, `/proc/PID/cmdline`, and `getconf CLK_TCK`. If an Android release or SELinux policy disallows these reads, the result is `blocked`. Do not enable root, weaken SELinux, grant extra permissions, or assume a clock tick rate to make it pass. A `ro.kernel.qemu=1` result identifies an emulator; otherwise target kind remains unverified rather than claiming a physical device.

Simulator requires a Booted target, installed bundle/Info.plist identity, and an exact process executable path and PID. The PID and start identity must remain constant. Darwin cumulative `ps TIME` is quantized to centiseconds. Android uses its reported clock ticks. `cpu_percent_one_core` uses one core as 100% and can exceed 100%; it is not normalized by core count. Do not compare those percentages as equivalent energy across devices.

Each command has a 10-second timeout and bounded output capture. Commands are executed without a host shell; raw stdout/stderr, launch arguments, device serial, and PID are not persisted. The private record uses a hashed target ID, numeric samples, fixed error codes, observer timing, and measurement scope. A blocked or partial run retains diagnostic samples but has no successful aggregate. No missing value becomes zero. RSS median/max apply only to the sampled primary process.

## Repeated comparison and acceptance

1. Verify baseline correctness first: ready UI, selected action response, background/resume, and database operations where used. Do not trade correctness for timing.
2. Compare one changed factor at a time, on the **same physical device or same Simulator/AVD**, OS, app data/state contract, native executable/runtime, build mode, and observer version. Use Release for production conclusions and Debug only for diagnostic probes. Do not directly rank iOS vs Android harness timings.
3. Predeclare the warm-up policy, no-input settle time, window, sample count, artifact identities, and success criteria. Start with the existing eight-trial A/B/B/A/B/A/A/B schedule; report all individual trials and each launch kind separately. Three or four observations are exploratory, not a reliable tail percentile.
4. Use per-trial median/dispersion and paired differences. Do not pool thousands of dependent samples as independent trials. Record failures/missing runs, reversed block directions, thermal changes, foreground loss, and invalid windows. Do not silently drop outliers.
5. Keep default scheduler/busywait settings unchanged until repeated same-device measurements and correctness checks support a change. Smaller APK/static archive size does not demonstrate lower CPU/RSS/energy.

## Physical iOS/Android power follow-up

A physical-device run needs a selected device, matching artifact, controlled screen/network/thermal conditions, and a supported instrument. iOS `desktop.baseline` is currently Simulator-only; it does not become a device harness by substituting a device ID. Use a separate physical XCTest/Instruments workflow (verify available instruments in the installed Xcode). For Android, collect a bounded Perfetto/power-rail trace only when the actual device exposes that data, or use a calibrated external power instrument. Avoid whole-device battery-stat resets or simulated unplug commands. A trace's scope, duration, sampling, charging cable effects, energy units, and app attribution must be explicit. Never subtract app/renderer memory or CPU counters from whole-device power and call the remainder a measured component.

This change does not automate power capture or implement new native startup markers. Those require a separate validated target-specific pass. No physical-device baseline or optimization improvement is established by host fixture tests.

## Host validation

```sh
python3 -B -m unittest devtools.test_mobile_idle_sample devtools.test_measurement_record
python3 -B -m unittest discover -s devtools -p 'test_*.py'
mix test
mix format --check-formatted
git diff --check
```

Fixture tests cover parsers, exact target/process binding, PID reuse, counter resets, denied/missing fields, partial failure, command truncation/timeouts, no-device plan mode, and immutable private records. They do not prove the platform commands work on a real device. Preserve that distinction in result summaries.
