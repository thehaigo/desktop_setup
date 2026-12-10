//
//  Bridge.swift
//  TemplateApp
//
//  Created by Dominic Letz on 25.09.21.
//

import Foundation
import Network
import ZIPFoundation
import SwiftUI
import OSLog
import WebKit

enum BridgeError: LocalizedError {
    case missingAppZip
    case missingBundleIdentifier

    var errorDescription: String? {
        switch self {
        case .missingAppZip:
            return "app.zip not found in application bundle"
        case .missingBundleIdentifier:
            return "Bundle identifier is missing"
        }
    }
}

class Bridge {
    private let lifecycleLogger = Logger(
        subsystem: Bundle.main.bundleIdentifier ?? "elixir-mobile",
        category: "BridgeLifecycle"
    )

    var webview: WebViewController?
    var listener: NWListener?
    var recreateWebView: (() -> Void)?
    var webViewRecoveryFailed: ((String) -> Void)?
    var webViewRecoverySucceeded: (() -> Void)?
    let home: URL
    var lastURL: URL?
    static public var instance: Bridge?
    var erlangStarted = false
    private var isReinitializing = false
    private var appWasSuspended = false
    private var pendingReconnectOnBridgeAccept = false
    private var recoveryGate = BridgeRecoveryGate()
    private var listenerGeneration = UUID()
    private let mobilePluginToken = MobilePluginWire.makeSessionToken()
    private var isReconnectAttemptInProgress = false
    private var isForceReconnectInProgress = false
    private var backgroundEnteredAt: Date?
    private var liveViewVerification: Task<Void, Never>?
    private let listenerRestartDelay: TimeInterval = 0.1
    private let bridgeAcceptReconnectDelay: TimeInterval = 0.05
    private let maximumNavigationRetries = 2
    private let navigationRetryDelay: TimeInterval = 0.5
    private let navigationTimeout: TimeInterval = 15

    func setWebView(view: WebViewController) {
        if !isCurrentWebView(view.webview.webview) {
            liveViewVerification?.cancel()
            cancelWebViewRecoveryScript()
        }
        self.webview = view
        if let pending = recoveryGate.pendingNavigation {
            _ = recoveryGate.bindWebView(
                ObjectIdentifier(view.webview.webview),
                generation: pending.generation
            )
        }
        lifecycleLogger.info("event=webview_bound")
        loadURL()
    }

    func setURL(url: String) {
        lastURL = normalizedURL(URL(string: url))
        DesktopStartupTimeline.mark(.endpointURLReceived)
        loadURL()
    }

    private func currentWebViewURL() -> URL? {
        normalizedURL(webview?.webview.webview.url) ?? lastURL
    }

    private func currentWebViewID() -> ObjectIdentifier? {
        webview.map { ObjectIdentifier($0.webview.webview) }
    }

    func isCurrentWebView(_ candidate: WKWebView) -> Bool {
        webview?.webview.webview === candidate
    }

    private func normalizedURL(_ url: URL?) -> URL? {
        guard let url = url else { return nil }
        guard var components = URLComponents(url: url, resolvingAgainstBaseURL: false) else {
            return url
        }

        let filteredItems = components.queryItems?.filter { $0.name != "k" } ?? []
        components.queryItems = filteredItems.isEmpty ? nil : filteredItems

        return components.url ?? url
    }

    func loadURL() {
        if let view = self.webview, let url = self.lastURL {
            lifecycleLogger.info("event=webview_load_requested")
            print("Bridge: loading \(url)")
            let generation = recoveryGate.generation
            if let navigation = view.loadURL(url: url) {
                let webView = view.webview.webview
                let webViewID = ObjectIdentifier(webView)
                let navigationID = ObjectIdentifier(navigation)
                _ = recoveryGate.bindNavigation(
                    navigationID,
                    generation: generation
                )
                if recoveryGate.matchesNavigation(
                    webViewID: webViewID,
                    navigationID: navigationID,
                    generation: generation
                ) {
                    scheduleNavigationTimeout(
                        webView: webView,
                        navigationID: navigationID,
                        generation: generation
                    )
                }
            } else if recoveryGate.pendingNavigation?.generation == generation {
                finishRecoveryFailure("WKWebView did not create a navigation", generation: generation)
            }
        }
    }

    private var connectionsByID: [Int: ServerConnection] = [:]
    private let connectionsQueue = DispatchQueue(label: "bridge.connections")

    init() throws {
        guard let bundleID = Bundle.main.bundleIdentifier else {
            throw BridgeError.missingBundleIdentifier
        }
        home = FileManager.default.urls(for: .libraryDirectory, in: .userDomainMask)[0]
            .appendingPathComponent(bundleID)

        Bridge.instance = self
    }

    /// Extract app.zip and write inetrc. Safe to call from a background thread.
    func extractAppIfNeeded() throws {
        let zipURL = try zipFile()
        let infoAttr = try FileManager.default.attributesOfItem(atPath: zipURL.path)
        let infoDate = (infoAttr[FileAttributeKey.creationDate] as? Date) ?? Date.distantPast
        let build = UserDefaults.standard.string(forKey: "app_build_date")

        let appdir = home.appendingPathComponent("app")
        let info = appdir.appendingPathComponent("releases").appendingPathComponent("start_erl.data")

        let extractionDecision = AppArchiveCache.decision(
            infoFileExists: FileManager.default.fileExists(atPath: info.path),
            storedBuild: build,
            currentBuild: infoDate.description
        )

        switch extractionDecision {
        case .cacheMiss:
            DesktopStartupTimeline.mark(.appExtractionCacheMiss)
        case .versionMismatch:
            DesktopStartupTimeline.mark(.appExtractionVersionMismatch)
        case .cacheHit:
            DesktopStartupTimeline.mark(.appExtractionCacheHit)
        }

        try AppArchiveCache.extractIfNeeded(
            decision: extractionDecision,
            currentBuild: infoDate.description,
            prepareExtraction: {
                if FileManager.default.fileExists(atPath: appdir.path) {
                    try FileManager.default.removeItem(atPath: appdir.path)
                }
            },
            unzip: {
                DesktopStartupTimeline.mark(.appUnzipStarted)
                try unzipApp(dest: appdir)
                DesktopStartupTimeline.mark(.appUnzipCompleted)
            },
            saveBuild: { buildDate in
                UserDefaults.standard.set(buildDate, forKey: "app_build_date")
            }
        )

        let inet_rc = appdir.appendingPathComponent("inetrc")
        setEnv(name: "ERL_INETRC", value: inet_rc.path)
        let rc = #"""
        %% enable EDNS, 0 means enable YES!
        {edns,0}.
        {alt_nameserver, {8,8,8,8}}.
        %% specify lookup method
        {lookup, [dns]}.
        """#
        try rc.write(to: inet_rc, atomically: true, encoding: .utf8)
    }

    func setupListener() {
        if listener != nil {
            print("Bridge: setupListener skipped — listener already exists")
            return
        }
        do {
            let parameters = NWParameters.tcp
            parameters.requiredLocalEndpoint = .hostPort(host: "127.0.0.1", port: Bridge.port())
            let l = try NWListener(using: parameters)
            let listenerID = UUID()
            listenerGeneration = listenerID
            l.stateUpdateHandler = { [weak self] state in
                if case .ready = state {
                    DesktopStartupTimeline.mark(.nwListenerReadyCallback)
                }
                DispatchQueue.main.async {
                    self?.stateDidChange(to: state, listenerGeneration: listenerID)
                }
            }
            l.newConnectionHandler = { [weak self] connection in
                DispatchQueue.main.async {
                    self?.didAccept(nwConnection: connection, listenerGeneration: listenerID)
                }
            }
            DesktopStartupTimeline.mark(.nwListenerStartCalled)
            l.start(queue: .global())
            listener = l
        } catch {
            print("Bridge: failed to create TCP listener: \(error)")
        }
    }

    /// Disconnect LiveView WebSocket before going to background.
    /// This prevents the LiveView JS from attempting reconnections
    /// while iOS has suspended the app's network connections.
    func suspendWebSocket() {
        appWasSuspended = true
        _ = recoveryGate.invalidate()
        isReinitializing = false
        pendingReconnectOnBridgeAccept = false
        isReconnectAttemptInProgress = false
        isForceReconnectInProgress = false
        liveViewVerification?.cancel()
        disconnectWebSocketInWebView()
    }

    private func cancelWebViewRecoveryScript() {
        webview?.evaluateJavaScript("window.__bridgeCancelRecovery && window.__bridgeCancelRecovery()")
    }

    private func disconnectWebSocketInWebView() {
        webview?.evaluateJavaScript("""
            if (window.__bridgeCancelRecovery) window.__bridgeCancelRecovery();
            if (!window.__bridgeSuspended) {
                window.__bridgeSuspended = true;
                if (window.liveSocket) {
                    window.liveSocket.disconnect();
                }
            }
            window.__bridgeRecoveryAttempt = null;
        """)
    }

    /// Tear down native bridge sockets before the app is backgrounded.
    /// We only suspend the WebSocket here. Closing the native bridge listener
    /// while the app is backgrounded causes the Elixir bridge to spin in
    /// reconnect loops (`:econnrefused`) until foreground.
    ///
    /// The actual bridge reset is deferred to `reinit()` on foreground.
    func suspendForBackground() {
        backgroundEnteredAt = Date()

        if let currentURL = currentWebViewURL() {
            lastURL = currentURL
        }

        suspendWebSocket()
    }

    /// Re-initialize the Bridge TCP listener after returning to foreground.
    /// After the TCP connection is re-established and the Elixir-side ranch
    /// listener has been resumed, triggers a LiveView reconnect via JS injection.
    func reinit() {
        // Skip reinit if Erlang hasn't started yet (initial .active on app launch)
        guard erlangStarted else {
            print("Bridge: reinit skipped — Erlang not started yet")
            return
        }
        guard !isReinitializing else { return }

        lifecycleLogger.info("event=foreground_reinit")
        print("Bridge: reinit start lastURL=\(String(describing: lastURL)) currentURL=\(String(describing: webview?.webview.webview.url))")

        // Returning from .inactive (for example Control Center) is not a resume
        // after suspension. Do not disturb a healthy page or transport.
        guard appWasSuspended else { return }

        // The app is active now. Keep the background duration before clearing
        // the suspension flag so the pending bridge accept can start recovery.
        appWasSuspended = false
        let generation = recoveryGate.beginAttempt()

        let backgroundDuration =
            backgroundEnteredAt.map { Date().timeIntervalSince($0) } ?? 0
        backgroundEnteredAt = nil
        lifecycleLogger.info("event=foreground_same_webview_reconnect")
        print("Bridge: resuming after \(backgroundDuration)s; trying the existing WebView first")

        isReinitializing = true
        pendingReconnectOnBridgeAccept = true
        stopBridgeConnections()
        stopListener()

        // Wait for the old listener's port to be fully released,
        // then create a new one on the same port.
        DispatchQueue.main.asyncAfter(deadline: .now() + listenerRestartDelay) { [weak self] in
            guard let self = self, self.recoveryGate.accepts(generation), !self.appWasSuspended else { return }
            self.setupListener()
        }

        // If the BEAM-side bridge never reconnects, fall back to a full reload.
        DispatchQueue.main.asyncAfter(deadline: .now() + 4.0) { [weak self] in
            guard let self = self, self.recoveryGate.accepts(generation),
                  !self.appWasSuspended, self.isReinitializing else { return }
            print("Bridge: reinit timed out, forcing reconnect")
            self.pendingReconnectOnBridgeAccept = false
            self.isReinitializing = false
            self.forceReconnect()
        }
    }

    private func attemptReconnectWithFallback(reason: String) {
        let generation = recoveryGate.beginAttempt()
        guard let target = webview?.webview.webview else {
            finishRecoveryFailure("No WebView is available for recovery", generation: generation)
            return
        }
        isReconnectAttemptInProgress = true
        reconnectWebSocket(generation: generation, expectedWebView: target) { [weak self] in
            guard let self = self, self.recoveryGate.accepts(generation, webViewID: ObjectIdentifier(target)),
                  !self.appWasSuspended else { return }
            self.scheduleReconnectVerification(
                timeout: 15,
                reason: reason,
                generation: generation,
                webView: target
            ) { [weak self] in
                self?.liveViewRecoveryDidTimeout(generation: generation)
            }
        }
    }

    private func scheduleReconnectVerification(
        timeout: TimeInterval,
        reason: String,
        generation: UUID,
        webView: WKWebView,
        onFailure: @escaping () -> Void
    ) {
        liveViewVerification?.cancel()
        liveViewVerification = Task { @MainActor [weak self, weak webView] in
            let clock = ContinuousClock()
            let deadline = clock.now.advanced(by: .seconds(timeout))
            while !Task.isCancelled {
                guard let self, let webView,
                      self.canVerifyLiveView(generation: generation, webView: webView) else { return }

                let result = try? await webView.evaluateJavaScript("""
                    !!(
                        window.liveSocket &&
                        (typeof window.liveSocket.isConnected !== 'function' || window.liveSocket.isConnected()) &&
                        window.__bridgeRecoveryVerified === true &&
                        window.liveSocket.main &&
                        typeof window.liveSocket.main.isConnected === 'function' &&
                        window.liveSocket.main.isConnected()
                    )
                """)
                guard !Task.isCancelled,
                      self.canVerifyLiveView(generation: generation, webView: webView) else { return }

                if let connected = result as? Bool, connected {
                    self.isReconnectAttemptInProgress = false
                    self.isForceReconnectInProgress = false
                    DesktopStartupTimeline.mark(.liveviewChannelJoined)
                    print("Bridge: LiveView channel joined (\(reason))")
                    self.webViewRecoverySucceeded?()
                    return
                }

                guard clock.now < deadline else {
                    self.lifecycleLogger.error("event=liveview_reconnect_timeout")
                    onFailure()
                    return
                }

                do {
                    try await Task.sleep(for: .milliseconds(500))
                } catch {
                    return
                }
            }
        }
    }

    private func canVerifyLiveView(generation: UUID, webView: WKWebView) -> Bool {
        recoveryGate.accepts(generation, webViewID: ObjectIdentifier(webView)) &&
            !appWasSuspended && isCurrentWebView(webView)
    }

    /// Wait for WebView recreation or reload to finish before starting recovery.
    func webViewDidFinishNavigation(webView target: WKWebView, navigation: WKNavigation?) {
        let webViewID = ObjectIdentifier(target)
        let navigationID = navigation.map(ObjectIdentifier.init)
        guard isCurrentWebView(target),
              let reason = recoveryGate.consumeFinishedNavigation(
                webViewID: webViewID,
                navigationID: navigationID,
                generation: recoveryGate.generation
              ) else { return }

        let generation = recoveryGate.generation
        isReconnectAttemptInProgress = true

        reconnectWebSocket(generation: generation, expectedWebView: target) { [weak self] in
            guard let self = self, self.recoveryGate.accepts(generation, webViewID: webViewID),
                  !self.appWasSuspended else { return }
            self.scheduleReconnectVerification(
                timeout: 15,
                reason: reason,
                generation: generation,
                webView: target
            ) { [weak self] in
                self?.liveViewRecoveryDidTimeout(generation: generation)
            }
        }
    }

    func webViewDidFailNavigation(webView target: WKWebView, navigation: WKNavigation?, error _: Error) {
        guard let navigation = navigation, isCurrentWebView(target), !appWasSuspended else { return }
        let generation = recoveryGate.generation
        retryRecoveryNavigation(
            webView: target,
            navigationID: ObjectIdentifier(navigation),
            generation: generation
        )
    }

    private func scheduleNavigationTimeout(
        webView target: WKWebView,
        navigationID: ObjectIdentifier,
        generation: UUID
    ) {
        DispatchQueue.main.asyncAfter(deadline: .now() + navigationTimeout) { [weak self] in
            guard let self = self, self.isCurrentWebView(target), !self.appWasSuspended,
                  self.recoveryGate.matchesNavigation(
                    webViewID: ObjectIdentifier(target),
                    navigationID: navigationID,
                    generation: generation
                  ) else { return }

            self.lifecycleLogger.error("event=webview_recovery_navigation_timeout")
            self.retryRecoveryNavigation(
                webView: target,
                navigationID: navigationID,
                generation: generation
            )
        }
    }

    private func retryRecoveryNavigation(
        webView target: WKWebView,
        navigationID: ObjectIdentifier,
        generation: UUID
    ) {
        let webViewID = ObjectIdentifier(target)
        guard recoveryGate.matchesNavigation(
            webViewID: webViewID,
            navigationID: navigationID,
            generation: generation
        ) else { return }

        guard let retry = recoveryGate.prepareNavigationRetry(
            webViewID: webViewID,
            navigationID: navigationID,
            generation: generation,
            maximumRetries: maximumNavigationRetries
        ) else {
            finishRecoveryFailure("WebView navigation failed after bounded retries", generation: generation)
            return
        }

        lifecycleLogger.warning("event=webview_recovery_navigation_retry attempt=\(retry, privacy: .public)")
        DispatchQueue.main.asyncAfter(deadline: .now() + navigationRetryDelay) { [weak self] in
            guard let self = self,
                  self.recoveryGate.accepts(generation, webViewID: webViewID),
                  !self.appWasSuspended, self.isCurrentWebView(target),
                  let pending = self.recoveryGate.pendingNavigation,
                  pending.generation == generation,
                  pending.webViewID == webViewID,
                  pending.navigationID == nil,
                  pending.failureCount == retry else { return }

            self.loadURL()

            if self.recoveryGate.pendingNavigation?.navigationID == nil {
                self.finishRecoveryFailure("WebView retry could not start navigation", generation: generation)
            }
        }
    }

    private func waitForEndpointReady(
        at url: URL,
        generation: UUID,
        webViewID: ObjectIdentifier,
        deadline: Date,
        completion: @escaping (Bool) -> Void
    ) {
        guard recoveryGate.accepts(generation, webViewID: webViewID), !appWasSuspended,
              currentWebViewID() == webViewID else { return }

        var request = URLRequest(
            url: url,
            cachePolicy: .reloadIgnoringLocalCacheData,
            timeoutInterval: 1.0
        )
        request.httpMethod = "HEAD"

        URLSession.shared.dataTask(with: request) { [weak self] _, response, _ in
            let isReady = (response as? HTTPURLResponse).map { (200..<400).contains($0.statusCode) } ?? false

            DispatchQueue.main.async {
                guard let self = self else { return }
                guard self.recoveryGate.accepts(generation, webViewID: webViewID),
                      !self.appWasSuspended, self.currentWebViewID() == webViewID else { return }

                if isReady {
                    DesktopStartupTimeline.mark(.httpEndpointReady)
                    completion(true)
                } else if Date() >= deadline {
                    self.lifecycleLogger.error("event=http_endpoint_readiness_timeout")
                    completion(false)
                } else {
                    DispatchQueue.main.asyncAfter(deadline: .now() + 0.25) { [weak self] in
                        self?.waitForEndpointReady(
                            at: url,
                            generation: generation,
                            webViewID: webViewID,
                            deadline: deadline,
                            completion: completion
                        )
                    }
                }
            }
        }.resume()
    }

    private func finishRecoveryFailure(_ message: String, generation: UUID) {
        guard recoveryGate.accepts(generation) else { return }
        recoveryGate.clearNavigation(generation: generation)
        isReconnectAttemptInProgress = false
        isForceReconnectInProgress = false
        isReinitializing = false
        lifecycleLogger.error("event=webview_recovery_failed")
        print("Bridge: recovery failed: \(message)")

        let notificationGeneration = recoveryGate.invalidate()
        DispatchQueue.main.async { [weak self] in
            guard let self = self,
                  self.recoveryGate.accepts(notificationGeneration), !self.appWasSuspended else { return }
            self.webViewRecoveryFailed?(message)
        }
    }

    private func queueWebViewRecreation(reason: String, generation: UUID) {
        guard let recreateWebView = recreateWebView else {
            finishRecoveryFailure("WebView recreation is unavailable", generation: generation)
            return
        }

        guard recoveryGate.queueNavigation(reason: reason, generation: generation) else { return }
        recreateWebView()
    }

    /// Inject JavaScript to reconnect the LiveView WebSocket.
    /// Polls the Phoenix HTTP server until it's ready, then triggers
    /// the LiveSocket connect to avoid "reconnect" / "something went wrong" flashes.
    private func reconnectWebSocket(
        generation: UUID,
        expectedWebView: WKWebView,
        onInjected: @escaping () -> Void
    ) {
        let webViewID = ObjectIdentifier(expectedWebView)
        guard recoveryGate.accepts(generation, webViewID: webViewID), !appWasSuspended,
              isCurrentWebView(expectedWebView), let url = currentWebViewURL(),
              let controller = webview else { return }

        appWasSuspended = false
        print("Bridge: reconnecting via \(url)")
        let jsGeneration = generation.uuidString
        controller.evaluateJavaScript("""
            (function reconnectLiveView() {
                // Keep this token in the closure. A global var lets old callbacks
                // adopt the token of a newer foreground attempt.
                var attemptToken = '\(jsGeneration)';
                if (window.__bridgeCancelRecovery) window.__bridgeCancelRecovery();
                window.__bridgeRecoveryAttempt = attemptToken;
                window.__bridgeSuspended = false;
                window.__bridgeRecoveryVerified = false;
                var attempt = 0;
                var maxAttempts = 60;
                var requestTimeoutMs = 1000;
                var retryDelayMs = 250;
                var recoveryDeadline = Date.now() + 15000;
                var didNotifyTimeout = false;
                var retryTimer;
                var requestTimer;
                var pendingRequest;
                window.__bridgeCancelRecovery = function() {
                    window.__bridgeRecoveryAttempt = null;
                    clearTimeout(retryTimer);
                    clearTimeout(requestTimer);
                    if (pendingRequest) pendingRequest.abort();
                    window.__bridgeCancelRecovery = null;
                };

                function isCurrentAttempt() {
                    return !window.__bridgeSuspended &&
                        window.__bridgeRecoveryAttempt === attemptToken;
                }

                function notifyTimeout() {
                    if (isCurrentAttempt() && !didNotifyTimeout && window.webkit && window.webkit.messageHandlers.forceReconnect) {
                        didNotifyTimeout = true;
                        window.webkit.messageHandlers.forceReconnect.postMessage({generation: attemptToken});
                    }
                }

                function scheduleRetry() {
                    if (!isCurrentAttempt()) return;
                    attempt += 1;
                    if (attempt >= maxAttempts || Date.now() >= recoveryDeadline) {
                        notifyTimeout();
                        return;
                    }

                    retryTimer = setTimeout(checkServer, retryDelayMs);
                }

                function isLiveViewConnected() {
                    return !!(
                        window.liveSocket &&
                        (typeof window.liveSocket.isConnected !== 'function' || window.liveSocket.isConnected()) &&
                        window.liveSocket.main &&
                        typeof window.liveSocket.main.isConnected === 'function' &&
                        window.liveSocket.main.isConnected()
                    );
                }

                function waitForLiveViewJoin() {
                    if (!isCurrentAttempt()) return;
                    if (isLiveViewConnected()) {
                        window.__bridgeRecoveryVerified = true;
                        return;
                    }

                    if (Date.now() >= recoveryDeadline) {
                        notifyTimeout();
                        return;
                    }

                    retryTimer = setTimeout(waitForLiveViewJoin, retryDelayMs);
                }

                function connectLiveView() {
                    if (!isCurrentAttempt()) return;
                    // Finish tearing down any old transport first. connect() can be a no-op while
                    // Phoenix still has the closing connection assigned to the socket.
                    window.liveSocket.disconnect(function() {
                        if (!isCurrentAttempt()) return;
                        if (Date.now() >= recoveryDeadline) {
                            notifyTimeout();
                            return;
                        }
                        window.liveSocket.connect();
                        waitForLiveViewJoin();
                    });
                }

                function checkServer() {
                    if (!isCurrentAttempt()) return;
                    if (Date.now() >= recoveryDeadline) {
                        notifyTimeout();
                        return;
                    }

                    if (!window.liveSocket) {
                        scheduleRetry();
                        return;
                    }

                    pendingRequest = new AbortController();
                    requestTimer = setTimeout(function() {
                        pendingRequest.abort();
                    }, requestTimeoutMs);

                    fetch('\(url.absoluteString)', {
                        method: 'HEAD',
                        cache: 'no-store',
                        signal: pendingRequest.signal
                    })
                        .then(function(response) {
                            clearTimeout(requestTimer);
                            pendingRequest = null;
                            if (!isCurrentAttempt()) return;
                            if (!response.ok) {
                                scheduleRetry();
                                return;
                            }

                            connectLiveView();
                        })
                        .catch(function() {
                            clearTimeout(requestTimer);
                            pendingRequest = null;
                            if (!isCurrentAttempt()) return;
                            scheduleRetry();
                        });
                }

                // A transient inactive state or a successful automatic reconnect
                // must not tear down a joined channel.
                if (isLiveViewConnected()) {
                    window.__bridgeRecoveryVerified = true;
                    return;
                }
                checkServer();
            })();
        """) { [weak self] _, error in
            guard let self = self,
                  self.recoveryGate.accepts(generation, webViewID: webViewID),
                  !self.appWasSuspended, self.isCurrentWebView(expectedWebView) else { return }
            if let error = error {
                print("Bridge: reconnect script injection failed: \(error.localizedDescription)")
                self.lifecycleLogger.error("event=liveview_reconnect_script_error")
            }
            onInjected()
        }
    }

    /// Force-reset all connections and reload the page.
    /// Called from JavaScript via the `forceReconnect` message handler
    /// when the WebView detects an unrecoverable connection issue.
    func forceReconnect() {
        guard !appWasSuspended else { return }
        guard !isForceReconnectInProgress else {
            print("Bridge: forceReconnect skipped — already in progress")
            return
        }
        let generation = recoveryGate.beginAttempt()
        forceReconnect(generation: generation)
    }

    func forceReconnect(generationID: String, sourceWebView: WKWebView?) {
        guard let sourceWebView = sourceWebView,
              UUID(uuidString: generationID) == recoveryGate.generation,
              isCurrentWebView(sourceWebView), !appWasSuspended else { return }
        liveViewRecoveryDidTimeout(generation: recoveryGate.generation)
    }

    private func liveViewRecoveryDidTimeout(generation: UUID) {
        guard recoveryGate.accepts(generation), !appWasSuspended else { return }

        liveViewVerification?.cancel()
        cancelWebViewRecoveryScript()
        if isForceReconnectInProgress {
            finishRecoveryFailure("LiveView did not rejoin after recovery", generation: generation)
        } else {
            forceReconnect()
        }
    }

    private func forceReconnect(generation: UUID) {
        guard recoveryGate.accepts(generation), !appWasSuspended else { return }
        guard !isForceReconnectInProgress else {
            print("Bridge: forceReconnect skipped — already in progress")
            return
        }

        print("Bridge: forceReconnect — tearing down all connections")
        lifecycleLogger.warning("event=force_reconnect_started")
        isReconnectAttemptInProgress = false
        isReinitializing = false
        isForceReconnectInProgress = true
        pendingReconnectOnBridgeAccept = false
        liveViewVerification?.cancel()
        cancelWebViewRecoveryScript()

        if let currentURL = currentWebViewURL() {
            lastURL = currentURL
        }
        connectionsQueue.sync {
            for connection in self.connectionsByID.values {
                connection.didStopCallback = nil
                connection.stop()
            }
            self.connectionsByID.removeAll()
        }

        stopListener()

        // Wait for the old listener's port to be fully released
        DispatchQueue.main.asyncAfter(deadline: .now() + listenerRestartDelay) { [weak self] in
            guard let self = self, self.recoveryGate.accepts(generation), !self.appWasSuspended else { return }
            self.setupListener()

            DispatchQueue.main.asyncAfter(deadline: .now() + 0.3) { [weak self] in
                guard let self = self, self.recoveryGate.accepts(generation),
                      !self.appWasSuspended else { return }
                guard let url = self.lastURL else {
                    self.lifecycleLogger.error("event=http_endpoint_readiness_timeout")
                    self.finishRecoveryFailure("No endpoint URL is available", generation: generation)
                    return
                }

                guard let webViewID = self.currentWebViewID() else {
                    self.finishRecoveryFailure("No WebView is available", generation: generation)
                    return
                }

                self.waitForEndpointReady(
                    at: url,
                    generation: generation,
                    webViewID: webViewID,
                    deadline: Date().addingTimeInterval(15)
                ) { [weak self] isReady in
                    guard let self = self else { return }
                    guard self.recoveryGate.accepts(generation, webViewID: webViewID),
                          !self.appWasSuspended else { return }

                    guard isReady else {
                        self.queueWebViewRecreation(reason: "force-reconnect", generation: generation)
                        return
                    }

                    guard self.recoveryGate.queueNavigation(
                        reason: "force-reconnect",
                        generation: generation,
                        expectedWebViewID: webViewID
                    ) else { return }
                    self.loadURL()
                }
            }
        }
    }

    func shouldSuppressTransientJavaScriptError(_ message: String) -> Bool {
        let normalized = message.trimmingCharacters(in: .whitespacesAndNewlines)
        let isKnownTransientScriptError =
            normalized == "Script error. (:0:0)" ||
            normalized == "Script error."

        guard isKnownTransientScriptError else { return false }

        return appWasSuspended ||
            isReinitializing ||
            pendingReconnectOnBridgeAccept ||
            isReconnectAttemptInProgress ||
            isForceReconnectInProgress
    }

    /// Open a URL in the system default browser (Safari).
    func launchDefaultBrowser(urlString: String) {
        guard let url = URL(string: urlString) else { return }
        DispatchQueue.main.async {
            UIApplication.shared.open(url)
        }
    }

    /// Return the current device locale in the format "language_COUNTRY" (e.g. "en_US").
    func currentLocaleIdentifier() -> String {
        let locale = Locale.current
        let language = locale.language.languageCode?.identifier ?? "en"
        let country = locale.region?.identifier ?? "US"
        return "\(language)_\(country)"
    }

    static func port() -> NWEndpoint.Port {
        let port = UserDefaults.standard.string(forKey: "port")
            ?? {
                let p = String(20000 + Int.random(in: 1...20000))
                UserDefaults.standard.set(p, forKey: "port")
                return p
            }()
        guard let nwPort = NWEndpoint.Port(port) else {
            let fallback = String(20000 + Int.random(in: 1...20000))
            UserDefaults.standard.set(fallback, forKey: "port")
            return NWEndpoint.Port(fallback)!
        }
        return nwPort
    }

    func setEnv(name: String, value: String) {
        setenv(name, value, 1)
    }

    func zipFile() throws -> URL {
        guard let url = Bundle.main.url(forResource: "app", withExtension: "zip") else {
            throw BridgeError.missingAppZip
        }
        return url
    }

    func unzipApp(dest: URL) throws {
        try FileManager.default.createDirectory(at: dest, withIntermediateDirectories: true, attributes: nil)
        try FileManager.default.unzipItem(at: try zipFile(), to: dest)
    }

    func stateDidChange(to newState: NWListener.State, listenerGeneration candidate: UUID) {
        guard listenerGeneration == candidate, listener != nil else { return }
        switch newState {
        case .ready:
            if erlangStarted { break }
            erlangStarted = true
            DesktopStartupTimeline.mark(.listenerReadyMainHandler)
            print("Bridge: listener ready, starting Erlang")

            guard let portValue = listener?.port?.rawValue else {
                print("Bridge: ERROR — listener port is nil, cannot start Erlang")
                return
            }

            setEnv(name: "ELIXIR_DESKTOP_OS", value: "ios")
            setEnv(name: "BRIDGE_PORT", value: String(portValue))
            if let mobilePluginToken {
                setEnv(name: "MOBILE_PLUGIN_TOKEN", value: mobilePluginToken)
            } else {
                unsetenv("MOBILE_PLUGIN_TOKEN")
            }
            setEnv(name: "HOME", value: home.path)
            let bindir = home.appendingPathComponent("bin")
            setEnv(name: "BINDIR", value: bindir.path)

            let urls = FileManager.default.urls(for: .documentDirectory, in: .userDomainMask)
            let logdir = urls[0].path
            let appdir = home.appendingPathComponent("app")
            DesktopStartupTimeline.mark(.beamStartRequested)
            let ret = start_erlang(appdir.path, logdir)
            let result = ret.map { String(cString: $0) } ?? "nil"

            if result.hasPrefix("runtime_config_loaded:") {
                let keys = String(result.dropFirst("runtime_config_loaded:".count))
                lifecycleLogger.info("event=runtime_config_loaded config_keys=\(keys, privacy: .public)")
            } else if result.hasPrefix("runtime_config_error:") {
                lifecycleLogger.error("event=runtime_config_rejected")
                print("Bridge: runtime configuration rejected: " + result)
            }

            lifecycleLogger.info("event=beam_start_returned")
            print("Bridge: erlang start returned: " + result)

        case .failed(let error):
            print("Bridge: server failure: \(error.localizedDescription)")
        case .cancelled:
            print("Bridge: server cancelled")
        default:
            break
        }
    }

    private func didAccept(nwConnection: NWConnection, listenerGeneration candidate: UUID) {
        guard listenerGeneration == candidate, listener != nil, !appWasSuspended else {
            nwConnection.cancel()
            return
        }

        let connection = ServerConnection(
            nwConnection: nwConnection,
            bridge: self,
            pluginToken: mobilePluginToken,
            onLegacyRequest: { [weak self] in
                self?.didReceiveLegacyRequest(listenerGeneration: candidate)
            }
        )
        connectionsQueue.sync {
            self.connectionsByID[connection.id] = connection
        }
        connection.didStopCallback = { _ in
            self.connectionDidStop(connection)
        }
        connection.start()
        let payload = "\0\0\0\0\0\0\0\0\":reconnect\"".data(using: .utf8)!

        let size: UInt32 = CFSwapInt32(UInt32(payload.count))
        var message = withUnsafeBytes(of: size) { Data($0) }
        message.append(payload)
        connection.send(data: message)
    }

    private func didReceiveLegacyRequest(listenerGeneration candidate: UUID) {
        // The wx bridge resends its URL on reconnect. Plugin-only sockets must not
        // trigger or complete the WebView recovery flow.
        if listenerGeneration == candidate && pendingReconnectOnBridgeAccept {
            lifecycleLogger.info("event=bridge_connection_accepted")
            pendingReconnectOnBridgeAccept = false
            let generation = recoveryGate.generation
            DispatchQueue.main.asyncAfter(deadline: .now() + bridgeAcceptReconnectDelay) { [weak self] in
                guard let self = self, self.listenerGeneration == candidate,
                      self.recoveryGate.accepts(generation), !self.appWasSuspended else { return }
                self.isReinitializing = false
                self.attemptReconnectWithFallback(reason: "bridge-accept")
            }
        }
    }

    private func connectionDidStop(_ connection: ServerConnection) {
        connectionsQueue.sync {
            self.connectionsByID.removeValue(forKey: connection.id)
        }
    }

    private func stopListener() {
        listenerGeneration = UUID()
        if let l = listener {
            l.stateUpdateHandler = nil
            l.newConnectionHandler = nil
            l.cancel()
            listener = nil
        }
    }

    private func stopBridgeConnections() {
        connectionsQueue.sync {
            for connection in self.connectionsByID.values {
                connection.didStopCallback = nil
                connection.stop()
            }
            self.connectionsByID.removeAll()
        }
    }

    private func stop() {
        stopListener()
        stopBridgeConnections()
    }
}

class ServerConnection {
    private enum Channel {
        case unclassified, legacy, plugins
    }

    private static let maximumFrameBytes = 4 * 1024 * 1024
    private static let maximumPendingPluginRequests = 8
    private static var nextID: Int = 0
    private static let idLock = NSLock()
    let connection: NWConnection
    let id: Int
    private let bridge: Bridge
    private let pluginToken: String?
    private let onLegacyRequest: () -> Void
    private var channel = Channel.unclassified
    private var pendingPluginRequests: [String: UUID] = [:]
    private var hasStopped = false
    private let stopLock = NSLock()

    init(nwConnection: NWConnection, bridge: Bridge, pluginToken: String?, onLegacyRequest: @escaping () -> Void) {
        self.bridge = bridge
        self.pluginToken = pluginToken
        self.onLegacyRequest = onLegacyRequest
        connection = nwConnection
        ServerConnection.idLock.lock()
        id = ServerConnection.nextID
        ServerConnection.nextID += 1
        ServerConnection.idLock.unlock()
    }

    var didStopCallback: ((Error?) -> Void)? = nil

    func start() {
        connection.stateUpdateHandler = self.stateDidChange(to:)
        setupReceive()
        connection.start(queue: .main)
    }

    private func stateDidChange(to state: NWConnection.State) {
        switch state {
        case .waiting(let error):
            connectionDidFail(error: error)
        case .failed(let error):
            connectionDidFail(error: error)
        case .ready:
            break
        default:
            break
        }
    }

    private func setupReceive() {
        connection.receive(minimumIncompleteLength: 4, maximumLength: 4) { (header, _, isComplete, error) in
            if let error {
                self.connectionDidFail(error: error)
                return
            }
            guard !isComplete, let header, header.count == 4 else {
                self.connectionDidEnd()
                return
            }
            let length = header.reduce(0) { ($0 << 8) | Int($1) }
            let limit = self.channel == .plugins ? MobilePluginWire.maximumFrameBytes : Self.maximumFrameBytes
            guard (9...limit).contains(length) else {
                self.connectionDidEnd()
                return
            }

            self.connection.receive(minimumIncompleteLength: length, maximumLength: length) { (body, _, isComplete, error) in
                if let error {
                    self.connectionDidFail(error: error)
                    return
                }
                guard !isComplete, let body, body.count == length else {
                    self.connectionDidEnd()
                    return
                }
                self.handleFrame(body)
                if self.isActive { self.setupReceive() }
            }
        }
    }

    private func handleFrame(_ body: Data) {
        let ref = body.prefix(8)
        guard let json = try? JSONSerialization.jsonObject(with: body.dropFirst(8)),
              let message = json as? [Any], message.count == 3,
              let module = message[0] as? String,
              let method = message[1] as? String,
              let arguments = message[2] as? [Any] else {
            connectionDidEnd()
            return
        }

        if module == ":mobile_plugin" {
            guard channel != .legacy else {
                acknowledgePlugin(ref: ref, "unauthorized")
                return
            }
            channel = .plugins
            handlePlugin(ref: ref, method: method, arguments: arguments, frameBytes: body.count)
            return
        }

        guard channel != .plugins else {
            connectionDidEnd()
            return
        }
        if channel == .unclassified {
            channel = .legacy
            onLegacyRequest()
        }
        if method == ":loadURL", let url = arguments[safe: 1] as? String {
            bridge.setURL(url: url)
        }
        if method == ":launchDefaultBrowser", let url = arguments.first as? String {
            bridge.launchDefaultBrowser(urlString: url)
        }

        let response: Data
        switch method {
        case ":getOsDescription":
            response = dataToList(string: "iOS \(UIDevice().model)")
        case ":getCanonicalName":
            response = dataToList(string: bridge.currentLocaleIdentifier())
        default:
            response = Data("use_mock".utf8)
        }
        sendFrame(ref: ref, payload: response)
    }

    private func handlePlugin(ref: Data, method: String, arguments: [Any], frameBytes: Int) {
        guard frameBytes <= MobilePluginWire.maximumFrameBytes, method == ":request",
              arguments.count == 5,
              let name = arguments[0] as? String, MobilePluginWire.validIdentifier(name),
              let action = arguments[1] as? String, MobilePluginWire.validIdentifier(action),
              let requestID = arguments[2] as? String, MobilePluginWire.validIdentifier(requestID),
              let encoded = arguments[3] as? String, let token = arguments[4] as? String else {
            acknowledgePlugin(ref: ref, "invalid_request")
            return
        }
        guard MobilePluginWire.isAuthorized(token, expectedToken: pluginToken) else {
            acknowledgePlugin(ref: ref, "unauthorized")
            return
        }
        guard let entry = MobilePluginRegistry.plugins[name], entry.actions.contains(action) else {
            acknowledgePlugin(ref: ref, "unsupported")
            return
        }
        guard let input = MobilePluginWire.decodeInput(encoded),
              pendingPluginRequests[requestID] == nil,
              pendingPluginRequests.count < Self.maximumPendingPluginRequests else {
            acknowledgePlugin(ref: ref, "invalid_request")
            return
        }

        let generation = UUID()
        pendingPluginRequests[requestID] = generation
        acknowledgePlugin(ref: ref, "accepted") { [weak self] in
            guard self?.isActive == true else { return }
            entry.plugin.invoke(action, input: input) { [weak self] result in
                DispatchQueue.main.async {
                    guard let self, self.isActive,
                          self.pendingPluginRequests[requestID] == generation else { return }
                    self.pendingPluginRequests.removeValue(forKey: requestID)
                    if let payload = MobilePluginWire.resultEvent(requestID: requestID, result: result) {
                        self.sendFrame(ref: Data(repeating: 0, count: 8), payload: payload)
                    }
                }
            }
        }
    }

    private func acknowledgePlugin(ref: Data, _ status: String, delivered: (() -> Void)? = nil) {
        // Status strings here are closed constants; no request data is reflected in an acknowledgement.
        sendFrame(ref: ref, payload: Data(#""\#(status)""#.utf8), delivered: delivered)
    }

    private func sendFrame(ref: Data, payload: Data, delivered: (() -> Void)? = nil) {
        let size = UInt32(ref.count + payload.count).bigEndian
        var message = withUnsafeBytes(of: size) { Data($0) }
        message.append(ref)
        message.append(payload)
        send(data: message, delivered: delivered)
    }

    private var isActive: Bool {
        stopLock.lock()
        defer { stopLock.unlock() }
        return !hasStopped
    }

    func dataToList(string: String) -> Data {
        return dataToList(data: string.data(using: .utf8)!)
    }
    func dataToList(data: Data) -> Data {
        let numbers = data.map { "\($0)" }
        return "[\(numbers.joined(separator: ","))]".data(using: .utf8)!
    }

    func send(data: Data, delivered: (() -> Void)? = nil) {
        connection.send(content: data, completion: .contentProcessed({ error in
            if let error {
                self.connectionDidFail(error: error)
            } else {
                delivered?()
            }
        }))
    }

    func stop() {
        stop(error: nil)
    }

    private func connectionDidFail(error: Error) {
        print("Bridge: connection \(id) failed: \(error)")
        stop(error: error)
    }

    private func connectionDidEnd() {
        stop(error: nil)
    }

    private func stop(error: Error?) {
        stopLock.lock()
        if hasStopped {
            stopLock.unlock()
            return
        }
        hasStopped = true
        let callback = didStopCallback
        didStopCallback = nil
        stopLock.unlock()

        connection.stateUpdateHandler = nil
        connection.cancel()
        if let callback = callback {
            callback(error)
        }
    }
}

extension Array {
    subscript(safe index: Int) -> Element? {
        return indices.contains(index) ? self[index] : nil
    }
}
