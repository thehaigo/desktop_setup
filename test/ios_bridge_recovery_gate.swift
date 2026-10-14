import Foundation

@main
struct BridgeRecoveryGateTests {
    static func main() {
        testRapidInactiveActiveInvalidatesOlderAttempts()
        testRebackgroundRejectsPendingNavigation()
        testNavigationCompletionRequiresCurrentWebViewAndNavigation()
        testNavigationFailuresStopAfterConfiguredRetries()
        print("BridgeRecoveryGate: 4 scenarios passed")
    }

    private static func testRapidInactiveActiveInvalidatesOlderAttempts() {
        var gate = BridgeRecoveryGate()
        let inactiveGeneration = gate.invalidate()
        let firstActiveGeneration = gate.beginAttempt()
        let secondActiveGeneration = gate.beginAttempt()

        precondition(!gate.accepts(inactiveGeneration), "inactive work must be stale after foreground")
        precondition(!gate.accepts(firstActiveGeneration), "the earlier activation must be stale")
        precondition(gate.accepts(secondActiveGeneration), "the latest activation must remain current")
    }

    private static func testRebackgroundRejectsPendingNavigation() {
        var gate = BridgeRecoveryGate()
        let activeGeneration = gate.beginAttempt()
        let activeGenerationWasQueued = gate.queueNavigation(
            reason: "foreground",
            generation: activeGeneration
        )
        precondition(activeGenerationWasQueued)

        let backgroundGeneration = gate.invalidate()
        precondition(!gate.accepts(activeGeneration), "backgrounding must invalidate active callbacks")
        precondition(gate.accepts(backgroundGeneration), "background generation must be current")
        precondition(gate.pendingNavigation == nil, "backgrounding must clear pending navigation")
    }

    private static func testNavigationCompletionRequiresCurrentWebViewAndNavigation() {
        var gate = BridgeRecoveryGate()
        let generation = gate.beginAttempt()
        let oldView = NSObject()
        let currentView = NSObject()
        let oldNavigation = NSObject()
        let currentNavigation = NSObject()
        let queued = gate.queueNavigation(reason: "endpoint-ready", generation: generation)
        precondition(queued)
        precondition(gate.bindWebView(ObjectIdentifier(currentView), generation: generation))
        precondition(gate.bindNavigation(ObjectIdentifier(currentNavigation), generation: generation))

        precondition(
            gate.consumeFinishedNavigation(
                webViewID: ObjectIdentifier(oldView),
                navigationID: ObjectIdentifier(currentNavigation),
                generation: generation
            ) == nil,
            "a previous WebView must not complete the recovery"
        )
        precondition(
            gate.consumeFinishedNavigation(
                webViewID: ObjectIdentifier(currentView),
                navigationID: ObjectIdentifier(oldNavigation),
                generation: generation
            ) == nil,
            "a previous navigation on the current WebView must not complete the recovery"
        )
        precondition(
            gate.consumeFinishedNavigation(
                webViewID: ObjectIdentifier(currentView),
                navigationID: ObjectIdentifier(currentNavigation),
                generation: generation
            ) == "endpoint-ready"
        )
    }

    private static func testNavigationFailuresStopAfterConfiguredRetries() {
        var gate = BridgeRecoveryGate()
        let generation = gate.beginAttempt()
        let view = NSObject()
        let firstNavigation = NSObject()
        precondition(gate.queueNavigation(reason: "reload", generation: generation))
        precondition(gate.bindWebView(ObjectIdentifier(view), generation: generation))
        precondition(gate.bindNavigation(ObjectIdentifier(firstNavigation), generation: generation))

        let firstRetry = gate.prepareNavigationRetry(
            webViewID: ObjectIdentifier(view),
            navigationID: ObjectIdentifier(firstNavigation),
            generation: generation,
            maximumRetries: 2
        )
        precondition(firstRetry == 1)

        let secondNavigation = NSObject()
        precondition(gate.bindNavigation(ObjectIdentifier(secondNavigation), generation: generation))
        let secondRetry = gate.prepareNavigationRetry(
            webViewID: ObjectIdentifier(view),
            navigationID: ObjectIdentifier(secondNavigation),
            generation: generation,
            maximumRetries: 2
        )
        precondition(secondRetry == 2)

        let thirdNavigation = NSObject()
        precondition(gate.bindNavigation(ObjectIdentifier(thirdNavigation), generation: generation))
        let exhausted = gate.prepareNavigationRetry(
            webViewID: ObjectIdentifier(view),
            navigationID: ObjectIdentifier(thirdNavigation),
            generation: generation,
            maximumRetries: 2
        )
        precondition(exhausted == nil, "navigation retries must be bounded")
        gate.clearNavigation(generation: generation)
        precondition(gate.pendingNavigation == nil, "exhaustion must leave no background retry queued")
    }
}
