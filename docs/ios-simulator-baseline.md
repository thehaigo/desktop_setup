# Repeatable iOS Simulator baseline

`mix desktop.baseline` measures an existing ElixirDesktop `.app` on one explicitly selected iOS Simulator. It is a bounded diagnostic flow: it does not build or package the Phoenix release, boot or shut down a Simulator, configure IEx, or change a native project.

## Controlled package A/B comparison

`mix desktop.baseline.compare` compares two already-built Release `.app` artifacts when the native executable is held constant and only the packaged `app.zip` differs. The selected Simulator must already be booted. The output directory must be a new child of an existing parent.

```bash
mix desktop.baseline.compare --os ios \
  --device SIMULATOR_UDID \
  --artifact-a /absolute/path/to/VariantA.app \
  --artifact-b /absolute/path/to/VariantB.app \
  --app-id com.example.yourapp \
  --build-mode release \
  --source-revision uncommitted \
  --output-dir /absolute/path/to/new-comparison-directory \
  --rss-idle-seconds 60 \
  --ready-label "LiveView ready" \
  --action-label "Increment" \
  --response-before 0 \
  --response-after 1 \
  --state-semantics not_measured \
  --plan
```

Remove `--plan` to execute the fixed order `A, B, B, A, B, A, A, B` (four trials per variant). Each trial installs one artifact under the shared bundle ID, verifies the ready label and LiveView response, then measures a fresh app-process RSS sample after the configured no-input interval. It verifies the PID, process start time, and expected executable across that interval, uninstalls only the app installed by that trial, and confirms the app container is absent. A failure stops the sequence and marks later trials `not_run`. The result contains `comparison.json` and one `baseline.json` per completed trial.

Preflight requires equal bundle IDs, executable names, and native executable SHA-256 values, and requires different `app.zip` SHA-256 values. The report records the fixed schedule, per-trial results, medians, and artifact hashes. The no-input interval does not establish CPU idle; app RSS excludes WebKit, OS caches are not cleared, and XCTest launch/accessibility probes are included in launch timing. This workflow does not measure physical-device power.

## Run contract

Every input is explicit. The selected Simulator must already be booted, the output directory must not exist, and its parent directory must exist. The app identifier read from the artifact's `Info.plist` must equal `--app-id`.

```bash
mix desktop.baseline --os ios \
  --device SIMULATOR_UDID \
  --artifact /absolute/path/to/YourApp.app \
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

`--samples` accepts 1 through 20. `--state-semantics` accepts `reset_on_launch` or `not_measured`; the value labels must be numeric accessibility labels. The supplied build mode and source revision describe the app artifact's provenance and are not inferred from the `.app`. The XCTest harness is separately fixed to Debug and that is recorded as `xctest_harness_build_mode`.

`--plan` validates the local inputs and emits Observation v1 with all measurements `not_run`; it does not invoke Simulator commands, XcodeGen, or Xcodebuild. An actual run writes `baseline.json` and the optional sanitized `bridge-lifecycle.json` to the new output directory. Xcodebuild's full output and its temporary `.xcresult` bundle stay in a temporary directory and are removed after the run.

An actual run counts as successful only when every requested app sample and the complete fixed-delay WKWebView harness calibration (100, 250, 500, and 1000ms) succeed. A missing or partial calibration remains visible as `not_run` or `failure` and fails the overall baseline, so event timings are not presented without the harness observation check.

### Optional Debug clock-domain probe

`--clock-domain-probe` enables an additional, fixed LiveView probe. It requires `--build-mode debug` and at least three `--samples`; when enabled, missing or invalid probe records fail the baseline. The app must expose the fixed accessibility and DOM contract below. This does not run in a default baseline.

| Element | Contract |
| --- | --- |
| Normal action | Accessible button label from `--action-label`; includes `data-desktop-clock-probe-event` and `data-probe-next-seq` |
| Calibration actions | Accessible labels `Calibrate 100 ms`, `Calibrate 250 ms`, and `Calibrate 500 ms`; use the same two data attributes |
| Patched counter | `#desktop-probe-counter` updates `data-probe-seq` and `data-probe-beam-handler-us` for each accepted event |
| Result | `#desktop-probe-result` exposes `Probe result seq=N browser_us=U beam_handler_us=V` after that patch |

The browser timer starts in a capture-phase click listener with `window.performance.now()` and stops in a `MutationObserver` after the matching LiveView patch. The app-side handler duration is separately measured around `handle_event/3` with `System.monotonic_time/0`; it excludes Phoenix render and transport. XCTest's tap-start to accessible-result observation is a third interval and includes automation/accessibility overhead. These intervals use different clock domains and must not be subtracted from one another. The probe records `--samples` normal events plus three repetitions at each fixed 100/250/500ms server delay. Compare each timer to its requested fixed delay to check calibration. Browser values are quantized at the browser timer's effective resolution; a small reported duration is not zero work.

The normal probe requires the server patch sequence to advance across its sampled events. The optional background/resume check instead verifies that a new matching LiveView result appears after foreground recovery and records that result's actual positive `server_patch_sequence`; it does not assume the sequence continues across a reconnect or LiveView remount. This allows a remounted LiveView process to start a new sequence while still proving a post-resume event response.

## Installation and repeatability

By default, execution queries the exact Simulator and refuses if the selected app bundle is already installed or its state cannot be determined. It installs with `xcrun simctl install DEVICE ARTIFACT` without a replace option, and removes only the exact target bundle that this run installed. It does not install over, terminate, uninstall, boot, or shut down any other app/device. It checks for an app-ID collision again immediately before installation.

For a repeatable series that keeps one bundle ID installed, pass `--keep-installed` on the first run. The result records a local ownership receipt with the app ID, Simulator ID, artifact tree SHA-256, source revision, declared build mode, and a SHA-256 of the measurement contract. A later run must pass that result file using `--reuse-from`. Reuse is allowed only if the receipt is a successful baseline; the receipt configuration, target ID, source revision and build mode match; and both the selected source `.app` and Simulator-installed `.app` tree hashes match the receipt. Reuse does not reinstall the app. The UI test terminates only that receipt-verified app before its first sample.

The receipt is an integrity check over the installed artifact and selected experiment, not a cryptographic signature. Its purpose is to reject accidental bundle collisions, stale artifacts, and changed measurement inputs. A mismatched or unreadable receipt blocks reuse.

## Measurement definitions

The XCTest fixture is in `priv/ios_baseline`. Each run renders the validated inputs into `BaselineConfiguration.swift` inside the test target's source tree, so no runtime test-bundle resource lookup is needed. It launches the selected bundle by ID and records a sample only when the configured labels and response are found.

| Metric | Start | Stop | Coverage |
| --- | --- | --- | --- |
| `launch_to_visible` | Immediately before `XCUIApplication.launch()` | The configured ready label first exists | Native app launch through the visible ready signal |
| `liveview_event_round_trip` | Immediately before tapping the configured button | The configured after-value first exists | The selected UI event through its visible response |

In addition to the two durations, XCTest records its Simulator monotonic uptime at launch request, first ready-label observation, tap, and first after-value observation, plus the launched app PID. Debug app templates emit fixed `BridgeLifecycle` markers with the same uptime clock for native app init, SwiftUI root appearance, `nw_listener_ready_callback` (Network.framework's `.ready` callback queue), `listener_ready_main_handler` (the later main-queue `stateDidChange` handler), the `start_erlang` request, the first BEAM-to-native endpoint URL signal, and WebView navigation finish. Both listener markers precede BEAM startup; neither means the BEAM or Phoenix endpoint is ready. The sanitized report pairs markers only with the matching PID and reports each nonnegative adjacent interval, its median/max, and missing-stage count. It separately reports root-to-Network.framework callback and callback-to-main-handler intervals. `largest_startup_stage` is selected from startup transitions and excludes the event interval. `missing_stage_count` counts only the required marker pairs and XCTest intervals. Historical `beam_listener_ready` log entries are accepted when reading older reports, but new templates emit `listener_ready_main_handler`. `http_endpoint_ready` and `liveview_channel_joined` are optional recovery-path markers and their absence does not fail the timeline. A reported `0ms` means the integer-millisecond timestamps were equal or the interval fell below their stored resolution; it is not evidence of zero work.

The BEAM startup marker is a request boundary: `start_erlang` runs synchronously and has no separate VM-ready callback. On initial launch, the template receives `endpoint_url_received` from the BEAM bridge; it does not run the HTTP readiness retry used by recovery. The interval from `beam_start_requested` to `endpoint_url_received` therefore combines VM/Phoenix startup and the bridge callback. It does not prove HTTP 2xx readiness or an exact Phoenix start time. Initial launch also has no LiveView-channel-joined callback; the existing joined marker is emitted by the reconnect verifier. The timeline therefore ends that startup path at XCTest's first ready-label observation and does not claim a server-side LiveView handler timestamp.

The harness also launches a disposable WKWebView host with a fixed local HTML fixture. XCTest taps its start button, and the page changes a status text after one of four fixed `performance.now()` timers (100, 250, 500, and 1000ms). It records the XCTest monotonic interval from before the tap to first accessibility observation and the in-page timer's elapsed duration. `total_overrun_ms` is their difference, with `tap_call_duration_ms` and `app_timer_overshoot_ms` retained per trial. This matches the target's WebView accessibility path more closely than a native SwiftUI label; it still does not measure the target app's event-handler time. The host is terminated after each delay. The fixture is local and temporary; it does not add a persistent Bridge listener or call `evaluateJavaScript` in the target app.

The two durations are emitted separately for each sample. The first sample is marked `initial_after_install`, or `first_launch_reuse_owned_install` when reusing a receipt. Sample 2 is `first_relaunch_same_install`; samples 3 onward are `subsequent_relaunch_same_install`. When startup timeline markers are present, each sample also records `app_extraction_path` (`cache_miss`, `version_mismatch`, or `cache_hit`) and the `app_zip_unzip_duration` substage. Trial order is fixed to `initial-then-relaunch`; sample count and order are recorded. These fields keep initial install, first same-install relaunch, and later relaunches separately comparable.

`state_behavior` reports the configured initial numeric label on relaunch when that label is visible. A value marked `reset_on_launch` means the selected reset value was observed on the app's relaunch. It does not show that state was preserved through a background interval. A missing or ambiguous value fails that sample; absent observations remain `not_run`.

The report records artifact tree hash, declared app build mode, source revision, selected Simulator model/runtime, host OS and architecture, Xcode, Elixir and OTP under `baseline.environment_fingerprint`. The artifact hash is computed from the `.app` directory tree. `build_mode_source` states that the app mode is operator-declared.

## Memory and logs

After the UI samples, the runner makes a separate selected-app launch to read its PID and process RSS with `ps`. It records that one app process value in bytes, converted from macOS `ps` RSS kilobytes. This is a post-sample diagnostic and is not mixed into launch timing.

WebKit runs out of process and this MVP does not prove a reliable parent/attribution relationship for WebKit or other Simulator processes. `memory_rss.app`, `memory_rss.webkit_attributed`, and `memory_rss.unknown_processes` are separate categories; unavailable categories stay `not_run`, and there is no total RSS field or component sum. Separately, `mix desktop.dev.status` returns one global BEAM snapshot per status request; it is not RSS and does not identify individual processes. A repeated Simulator check measured one app-process RSS sample after a fixed 60-second no-input interval in each fresh process, but that is a separate normal-launch series. This baseline task itself takes no post-idle BEAM sample. Do not combine BEAM memory with app RSS or WebKit RSS.

Static native lifecycle logs are requested for the app executable, app bundle subsystem, and `BridgeLifecycle` category. The persisted file contains only the timestamp, PID, allowlisted `event=` value, and (for fixed timing events) bounded numeric `uptime_ms`. For `runtime_config_loaded`, it may also contain `config_keys` when every key matches the fixed runtime allowlist; arbitrary log message text and config values are never written into the report. Raw log output is kept in bounded process memory only.

## Observation and verification state

The root result keeps the legacy `schema_version`, `operation`, `target`, `status`, `steps`, and artifact/log references, and `observation` adds schema version 1. Verification evidence distinguishes native launch readiness, LiveView event response, app RSS, WebKit-attributed RSS, unknown process RSS, and static logs. Missing or failed samples are not represented as successful evidence. No component RSS is summed.

`test/desktop_setup/devex/baseline_test.exs` covers plan-only `not_run`, input bounds, metric separation, missing metrics, static-log filtering, refusal to touch a pre-existing app, and a two-run fake-device series in which the second run validates and reuses the exact kept artifact without a second install.

This workflow does not measure physical-device power, Android, idle BEAM memory, Phoenix/LiveView server timing separate from visible event response, or IEx/reload. A Simulator result is not evidence of physical-device power draw. The separate status series and 60-second app-process RSS series are not ready/idle timing or before/after performance comparisons.

## Decisions before extending measurements

- **IEx/reload:** identify an already-running development BEAM node and the project's existing transport/authentication source; choose the session lifetime and cleanup behavior. Separately select the reload layer: JS/CSS assets, BEAM/LiveView, or native Swift/Kotlin, and say whether VM restart or app reinstall is acceptable.
- **Android:** select the exact emulator/device serial and a valid Java 17 installation. The current host has Java 25 active and no usable Java 17 home.
- **Physical iPhone power:** select the model/iOS version, plugged-in or battery state, display brightness, network conditions, and the approved power-measurement instrument/method. No power claim should be made from Simulator RSS or elapsed time.
