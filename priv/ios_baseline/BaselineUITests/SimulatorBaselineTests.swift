import XCTest

final class SimulatorBaselineTests: XCTestCase {
    func testLaunchReadyAndLiveViewEvent() throws {
        let config = BaselineConfiguration.self
        let app = XCUIApplication(bundleIdentifier: config.targetAppID)
        var failedSamples: [Int] = []

        if config.reuseMode {
            app.terminate()
        }

        for sample in 1...config.sampleCount {
            let kind: String
            switch sample {
            case 1:
                kind = config.reuseMode ? "first_launch_reuse_owned_install" : "initial_after_install"
            case 2:
                kind = "first_relaunch_same_install"
            default:
                kind = "subsequent_relaunch_same_install"
            }
            let launchStartedUptimeMs = uptimeMilliseconds()
            var launchStatus = "not_run"
            var launchDurationMs: Int? = nil
            var readyObservedUptimeMs: Int64? = nil
            var eventStatus = "not_run"
            var eventDurationMs: Int? = nil
            var eventTappedUptimeMs: Int64? = nil
            var eventResponseObservedUptimeMs: Int64? = nil
            var stateBehavior = "not_run"

            app.launch()
            let ready = app.staticTexts[config.readyLabel]

            if ready.waitForExistence(timeout: 60) {
                launchStatus = "success"
                let observed = uptimeMilliseconds()
                readyObservedUptimeMs = observed
                launchDurationMs = Int(observed - launchStartedUptimeMs)

                let action = app.buttons[config.actionLabel]
                let before = app.staticTexts[config.responseBefore]
                let after = app.staticTexts[config.responseAfter]
                let beforeExists = before.waitForExistence(timeout: 10)
                let afterWasAlreadyVisible = after.exists

                if beforeExists && !afterWasAlreadyVisible && action.waitForExistence(timeout: 15) {
                    stateBehavior = sample == 1
                        ? (config.reuseMode ? "first_launch_reuse_owned_install" : "initial_value")
                        : config.stateSemantics
                    eventTappedUptimeMs = uptimeMilliseconds()
                    action.tap()

                    if after.waitForExistence(timeout: 20) {
                        eventStatus = "success"
                        let observed = uptimeMilliseconds()
                        eventResponseObservedUptimeMs = observed
                        if let tapped = eventTappedUptimeMs {
                            eventDurationMs = Int(observed - tapped)
                        }
                    } else {
                        eventStatus = "failure"
                    }
                } else {
                    eventStatus = "failure"
                    stateBehavior = beforeExists ? "response_ambiguous" : "initial_value_missing"
                }
            } else {
                launchStatus = "failure"
            }

            let sampleResult: [String: Any] = [
                "sample_index": sample,
                "launch_kind": kind,
                "launch_requested_uptime_ms": launchStartedUptimeMs,
                "ready_observed_uptime_ms": readyObservedUptimeMs.map { $0 as Any } ?? NSNull(),
                "event_tapped_uptime_ms": eventTappedUptimeMs.map { $0 as Any } ?? NSNull(),
                "event_response_observed_uptime_ms": eventResponseObservedUptimeMs.map { $0 as Any } ?? NSNull(),
                "launch_to_visible": [
                    "status": launchStatus,
                    "duration_ms": launchDurationMs.map { $0 as Any } ?? NSNull()
                ],
                "liveview_event_round_trip": [
                    "status": eventStatus,
                    "duration_ms": eventDurationMs.map { $0 as Any } ?? NSNull()
                ],
                "state_behavior": stateBehavior
            ]

            emit(sampleResult)

            if launchStatus != "success" || eventStatus != "success" {
                failedSamples.append(sample)
            }

            if sample < config.sampleCount {
                app.terminate()
            }
        }

        XCTAssertTrue(failedSamples.isEmpty, "One or more baseline samples failed")
    }

    func testFixedDelayHarnessCalibration() throws {
        runHarnessCalibration()
    }

    func testLiveViewClockDomainProbe() throws {
        guard BaselineConfiguration.clockDomainProbeEnabled else {
            throw XCTSkip("The app clock-domain probe was not requested")
        }

        let app = XCUIApplication(bundleIdentifier: BaselineConfiguration.targetAppID)
        if app.state != .notRunning {
            app.terminate()
        }
        app.launch()

        let ready = app.staticTexts[BaselineConfiguration.readyLabel]
        XCTAssertTrue(ready.waitForExistence(timeout: 60), "LiveView did not become ready")

        var eventSequence = 0
        var failedTrials = 0

        for sampleIndex in 1...BaselineConfiguration.sampleCount {
            eventSequence += 1
            let result = clockProbeResult(
                app: app,
                button: app.buttons[BaselineConfiguration.actionLabel],
                kind: "sample",
                requestedDelayMs: 0,
                sampleIndex: sampleIndex,
                repetition: 0,
                eventSequence: eventSequence
            )
            emitLiveViewProbe(result.record)
            if !result.succeeded { failedTrials += 1 }
        }

        for delayMs in [100, 250, 500] {
            for repetition in 1...3 {
                eventSequence += 1
                let result = clockProbeResult(
                    app: app,
                    button: app.buttons["Calibrate \(delayMs) ms"],
                    kind: "calibration",
                    requestedDelayMs: delayMs,
                    sampleIndex: 0,
                    repetition: repetition,
                    eventSequence: eventSequence
                )
                emitLiveViewProbe(result.record)
                if !result.succeeded { failedTrials += 1 }
            }
        }

        XCUIDevice.shared.press(.home)
        let backgroundObserved = app.wait(for: .runningBackground, timeout: 10)
        var foregroundObserved = false
        var recoveryEventStatus = "not_run"
        var recoveryPatchSequence: Int? = nil

        if backgroundObserved {
            app.activate()
            foregroundObserved = app.wait(for: .runningForeground, timeout: 15)
                && ready.waitForExistence(timeout: 15)

            if foregroundObserved {
                eventSequence += 1
                let recovery = clockProbeResult(
                    app: app,
                    button: app.buttons[BaselineConfiguration.actionLabel],
                    kind: "recovery",
                    requestedDelayMs: 0,
                    sampleIndex: 0,
                    repetition: 0,
                    eventSequence: eventSequence
                )
                recoveryEventStatus = recovery.succeeded ? "success" : "failure"
                recoveryPatchSequence = recovery.record["server_patch_sequence"] as? Int
            }
        }

        emitStartupRecoveryCheck([
            "status": backgroundObserved && foregroundObserved && recoveryEventStatus == "success"
                ? "success" : "failure",
            "background_observed": backgroundObserved,
            "foreground_observed": foregroundObserved,
            "liveview_event_status": recoveryEventStatus,
            "server_patch_sequence": recoveryPatchSequence.map { $0 as Any } ?? NSNull()
        ])

        app.terminate()
        XCTAssertEqual(failedTrials, 0, "One or more app clock-domain probe taps failed")
        XCTAssertTrue(backgroundObserved, "App did not enter the background")
        XCTAssertTrue(foregroundObserved, "App did not return to the foreground")
        XCTAssertEqual(recoveryEventStatus, "success", "LiveView event failed after resume")
    }

    private func runHarnessCalibration() {
        var failedDelays: [Int] = []

        for delayMs in [100, 250, 500, 1_000] {
            let probe = XCUIApplication(bundleIdentifier: BaselineConfiguration.hostAppID)
            probe.launchArguments = ["--baseline-probe-delay-ms=\(delayMs)"]
            probe.launch()

            let start = probe.buttons["Start probe"]
            let ready = probe.staticTexts.matching(
                NSPredicate(format: "label BEGINSWITH %@", "Probe ready ")
            ).firstMatch
            var xctestStartedUptimeMs: Int64? = nil
            var tapReturnedUptimeMs: Int64? = nil
            var didObserveReady = false

            if start.waitForExistence(timeout: 15) {
                xctestStartedUptimeMs = uptimeMilliseconds()
                start.tap()
                tapReturnedUptimeMs = uptimeMilliseconds()
                didObserveReady = ready.waitForExistence(timeout: Double(delayMs) / 1_000 + 10)
            }

            let observedUptimeMs = uptimeMilliseconds()
            let appElapsedMs = ready.label.split(separator: " ").last.flatMap { Int64($0) }

            if didObserveReady,
                let xctestStartedUptimeMs,
                let tapReturnedUptimeMs,
                let appElapsedMs
            {
                emitCalibration([
                    "status": "success",
                    "requested_delay_ms": delayMs,
                    "xctest_started_uptime_ms": xctestStartedUptimeMs,
                    "tap_returned_uptime_ms": tapReturnedUptimeMs,
                    "app_elapsed_ms": appElapsedMs,
                    "observed_uptime_ms": observedUptimeMs
                ])
            } else {
                failedDelays.append(delayMs)
                emitCalibration([
                    "status": "failure",
                    "requested_delay_ms": delayMs,
                    "xctest_started_uptime_ms": xctestStartedUptimeMs.map { $0 as Any } ?? NSNull(),
                    "tap_returned_uptime_ms": tapReturnedUptimeMs.map { $0 as Any } ?? NSNull(),
                    "app_elapsed_ms": NSNull(),
                    "observed_uptime_ms": observedUptimeMs
                ])
            }

            probe.terminate()
        }

        XCTAssertTrue(failedDelays.isEmpty, "Harness calibration failed for one or more fixed delays")
    }

    private func uptimeMilliseconds() -> Int64 {
        Int64(ProcessInfo.processInfo.systemUptime * 1_000)
    }

    private func emit(_ result: [String: Any]) {
        guard
            let data = try? JSONSerialization.data(withJSONObject: result, options: [.sortedKeys]),
            let json = String(data: data, encoding: .utf8)
        else {
            print("BASELINE_SAMPLE_JSON:{\"status\":\"encoding_failure\"}")
            return
        }

        print("BASELINE_SAMPLE_JSON:\(json)")
    }

    private func emitCalibration(_ result: [String: Any]) {
        guard
            let data = try? JSONSerialization.data(withJSONObject: result, options: [.sortedKeys]),
            let json = String(data: data, encoding: .utf8)
        else {
            print("BASELINE_CALIBRATION_JSON:{\"status\":\"encoding_failure\"}")
            return
        }

        print("BASELINE_CALIBRATION_JSON:\(json)")
    }

    private func clockProbeResult(
        app: XCUIApplication,
        button: XCUIElement,
        kind: String,
        requestedDelayMs: Int,
        sampleIndex: Int,
        repetition: Int,
        eventSequence: Int
    ) -> (record: [String: Any], succeeded: Bool) {
        let tapStarted = uptimeMilliseconds()
        var tapReturned: Int64? = nil
        var observed: Int64? = nil
        var browserDurationUs: Int? = nil
        var beamDurationUs: Int? = nil
        var serverPatchSequence: Int? = nil

        if button.waitForExistence(timeout: 15) {
            let resultPrefix = "Probe result seq="
            let priorResult = app.descendants(matching: .any)
                .matching(NSPredicate(format: "label BEGINSWITH %@", resultPrefix))
                .firstMatch
            let priorResultLabel = priorResult.exists ? priorResult.label : nil

            button.tap()
            tapReturned = uptimeMilliseconds()

            let resultPredicate: NSPredicate
            if kind == "recovery", let priorResultLabel {
                resultPredicate = NSPredicate(
                    format: "label BEGINSWITH %@ AND label != %@",
                    resultPrefix,
                    priorResultLabel
                )
            } else if kind == "recovery" {
                resultPredicate = NSPredicate(format: "label BEGINSWITH %@", resultPrefix)
            } else {
                resultPredicate = NSPredicate(
                    format: "label BEGINSWITH %@",
                    "\(resultPrefix)\(eventSequence) "
                )
            }

            let result = app.descendants(matching: .any)
                .matching(resultPredicate)
                .firstMatch

            if result.waitForExistence(timeout: 20) {
                observed = uptimeMilliseconds()
                let values = Dictionary(uniqueKeysWithValues: result.label
                    .split(separator: " ")
                    .compactMap { token -> (String, String)? in
                        let parts = token.split(separator: "=", maxSplits: 1)
                        guard parts.count == 2 else { return nil }
                        return (String(parts[0]), String(parts[1]))
                    })

                if let browser = values["browser_us"].flatMap(Int.init),
                    let beam = values["beam_handler_us"].flatMap(Int.init),
                    let patchSequence = values["seq"].flatMap(Int.init)
                {
                    browserDurationUs = browser
                    beamDurationUs = beam
                    serverPatchSequence = patchSequence
                }
            }
        }

        let monotonicOrderIsValid =
            tapReturned.map { tapStarted <= $0 } == true &&
            observed.map { tapReturned! <= $0 } == true
        let patchSequenceIsValid =
            kind == "recovery"
                ? serverPatchSequence.map { $0 > 0 } == true
                : serverPatchSequence == eventSequence
        let succeeded = monotonicOrderIsValid && browserDurationUs != nil && beamDurationUs != nil
            && patchSequenceIsValid

        var record: [String: Any] = [
            "status": succeeded ? "success" : "failure",
            "kind": kind,
            "requested_delay_ms": requestedDelayMs,
            "sample_index": sampleIndex,
            "repetition": repetition,
            "event_sequence": eventSequence,
            "server_patch_sequence": serverPatchSequence.map { $0 as Any } ?? NSNull(),
            "xctest_tap_started_uptime_ms": tapStarted,
            "xctest_tap_returned_uptime_ms": tapReturned.map { $0 as Any } ?? NSNull(),
            "xctest_dom_observed_uptime_ms": observed.map { $0 as Any } ?? NSNull(),
            "browser_event_to_dom_us": browserDurationUs.map { $0 as Any } ?? NSNull(),
            "beam_handle_event_us": beamDurationUs.map { $0 as Any } ?? NSNull()
        ]

        if kind == "sample" {
            record["sample_index"] = sampleIndex
        }

        return (record, succeeded)
    }

    private func emitLiveViewProbe(_ result: [String: Any]) {
        guard
            let data = try? JSONSerialization.data(withJSONObject: result, options: [.sortedKeys]),
            let json = String(data: data, encoding: .utf8)
        else {
            print("BASELINE_LIVEVIEW_PROBE_JSON:{\"status\":\"encoding_failure\"}")
            return
        }

        print("BASELINE_LIVEVIEW_PROBE_JSON:\(json)")
    }

    private func emitStartupRecoveryCheck(_ result: [String: Any]) {
        guard
            let data = try? JSONSerialization.data(withJSONObject: result, options: [.sortedKeys]),
            let json = String(data: data, encoding: .utf8)
        else {
            print("BASELINE_RECOVERY_CHECK_JSON:{\"status\":\"encoding_failure\"}")
            return
        }

        print("BASELINE_RECOVERY_CHECK_JSON:\(json)")
    }
}
