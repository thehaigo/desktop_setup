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
    var webview: WebViewController?
    var listener: NWListener?
    var recreateWebView: (() -> Void)?
    let home: URL
    var lastURL: URL?
    static public var instance: Bridge?
    var erlangStarted = false
    private var isReinitializing = false
    private var appWasSuspended = false
    private var pendingReconnectOnBridgeAccept = false
    private var reconnectVerificationToken = UUID()
    private var isReconnectAttemptInProgress = false
    private var isForceReconnectInProgress = false
    private var backgroundEnteredAt: Date?
    private var shouldRecreateWebViewOnBridgeAccept = false
    private var deferURLLoadsUntilWebViewRecreated = false
    private let longSleepThreshold: TimeInterval = 20
    private let listenerRestartDelay: TimeInterval = 0.1
    private let bridgeAcceptReconnectDelay: TimeInterval = 0.05

    func setWebView(view: WebViewController) {
        self.webview = view
        loadURL()
    }

    func setURL(url: String) {
        lastURL = normalizedURL(URL(string: url))
        guard !deferURLLoadsUntilWebViewRecreated else {
            print("Bridge: deferring load of \(lastURL?.absoluteString ?? url) until WebView recreation completes")
            return
        }
        loadURL()
    }

    private func currentWebViewURL() -> URL? {
        normalizedURL(webview?.webview.webview.url) ?? lastURL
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
            print("Bridge: loading \(url)")
            view.loadURL(url: url)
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

        if !FileManager.default.fileExists(atPath: info.path) {
            try unzipApp(dest: appdir)
        } else if infoDate.description != build {
            try FileManager.default.removeItem(atPath: appdir.path)
            try unzipApp(dest: appdir)
            UserDefaults.standard.set(infoDate.description, forKey: "app_build_date")
        }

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
            let l = try NWListener(using: .tcp, on: Bridge.port())
            l.stateUpdateHandler = self.stateDidChange(to:)
            l.newConnectionHandler = self.didAccept(nwConnection:)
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
        disconnectWebSocketInWebView()
    }

    private func disconnectWebSocketInWebView() {
        webview?.evaluateJavaScript("""
            if (!window.__bridgeSuspended) {
                window.__bridgeSuspended = true;
                if (window.liveSocket) {
                    window.liveSocket.disconnect();
                }
            }
        """)
    }

    /// Tear down native bridge sockets before the app is backgrounded.
    /// We only suspend the WebSocket here. Closing the native bridge listener
    /// while the app is backgrounded causes the Elixir bridge to spin in
    /// reconnect loops (`:econnrefused`) until foreground.
    ///
    /// The actual bridge reset is deferred to `reinit()` on foreground.
    func suspendForBackground() {
        appWasSuspended = true
        isReinitializing = false
        pendingReconnectOnBridgeAccept = false
        reconnectVerificationToken = UUID()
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

        print("Bridge: reinit start lastURL=\(String(describing: lastURL)) currentURL=\(String(describing: webview?.webview.webview.url))")

        if !appWasSuspended {
            attemptReconnectWithFallback(reason: "active-no-suspend")
            return
        }

        let backgroundDuration =
            backgroundEnteredAt.map { Date().timeIntervalSince($0) } ?? 0
        shouldRecreateWebViewOnBridgeAccept = backgroundDuration >= longSleepThreshold
        deferURLLoadsUntilWebViewRecreated = shouldRecreateWebViewOnBridgeAccept
        backgroundEnteredAt = nil

        if shouldRecreateWebViewOnBridgeAccept {
            print("Bridge: long background detected (\(backgroundDuration)s) — escalating to WebView recreation after bridge accept")
        }

        isReinitializing = true
        pendingReconnectOnBridgeAccept = true
        stopBridgeConnections()
        stopListener()

        // Wait for the old listener's port to be fully released,
        // then create a new one on the same port.
        DispatchQueue.main.asyncAfter(deadline: .now() + listenerRestartDelay) { [weak self] in
            self?.setupListener()
        }

        // If the BEAM-side bridge never reconnects, fall back to a full reload.
        DispatchQueue.main.asyncAfter(deadline: .now() + 4.0) { [weak self] in
            guard let self = self, self.isReinitializing else { return }
            print("Bridge: reinit timed out, forcing reconnect")
            self.pendingReconnectOnBridgeAccept = false
            self.isReinitializing = false
            self.forceReconnect()
        }
    }

    private func attemptReconnectWithFallback(reason: String) {
        isReconnectAttemptInProgress = true
        reconnectWebSocket()
        scheduleReconnectVerification(after: 2.5, reason: reason) { [weak self] in
            self?.forceReconnect()
        }
    }

    private func scheduleReconnectVerification(
        after delay: TimeInterval,
        reason: String,
        onFailure: @escaping () -> Void
    ) {
        let token = UUID()
        reconnectVerificationToken = token

        DispatchQueue.main.asyncAfter(deadline: .now() + delay) { [weak self] in
            guard let self = self else { return }
            guard self.reconnectVerificationToken == token else { return }
            guard !self.appWasSuspended else { return }

            self.webview?.evaluateJavaScript("""
                !!(
                    window.liveSocket &&
                    typeof window.liveSocket.isConnected === 'function' &&
                    window.liveSocket.isConnected()
                )
            """) { result, error in
                guard self.reconnectVerificationToken == token else { return }
                guard !self.appWasSuspended else { return }

                if let connected = result as? Bool, connected, error == nil {
                    self.isReconnectAttemptInProgress = false
                    self.isForceReconnectInProgress = false
                    print("Bridge: reconnect verification succeeded (\(reason))")
                    return
                }

                if let error = error {
                    print("Bridge: reconnect verification JS failed (\(reason)): \(error.localizedDescription)")
                } else {
                    print("Bridge: reconnect verification failed (\(reason)), forcing reconnect")
                }

                self.reconnectVerificationToken = UUID()
                self.isReconnectAttemptInProgress = false
                self.isForceReconnectInProgress = false
                onFailure()
            }
        }
    }

    /// Inject JavaScript to reconnect the LiveView WebSocket.
    /// Polls the Phoenix HTTP server until it's ready, then triggers
    /// the LiveSocket connect to avoid "reconnect" / "something went wrong" flashes.
    private func reconnectWebSocket() {
        guard let url = currentWebViewURL() else { return }
        appWasSuspended = false
        print("Bridge: reconnecting via \(url)")
        webview?.evaluateJavaScript("""
            window.__bridgeSuspended = false;
            (function reconnectLiveView() {
                var attempt = 0;
                var maxAttempts = 20;
                var requestTimeoutMs = 800;
                var retryDelayMs = 100;

                function scheduleRetry() {
                    attempt += 1;
                    if (attempt >= maxAttempts) {
                        if (window.webkit && window.webkit.messageHandlers.forceReconnect) {
                            window.webkit.messageHandlers.forceReconnect.postMessage("reconnect-timeout");
                        }
                        return;
                    }

                    setTimeout(checkServer, retryDelayMs);
                }

                function isLiveSocketConnected() {
                    return !!(
                        window.liveSocket &&
                        typeof window.liveSocket.isConnected === 'function' &&
                        window.liveSocket.isConnected()
                    );
                }

                function connectLiveSocket() {
                    if (!window.liveSocket) {
                        scheduleRetry();
                        return;
                    }

                    window.liveSocket.disconnect();
                    window.liveSocket.connect();

                    setTimeout(function() {
                        if (!isLiveSocketConnected()) {
                            scheduleRetry();
                        }
                    }, 250);
                }

                function checkServer() {
                    if (isLiveSocketConnected()) {
                        return;
                    }

                    var controller = new AbortController();
                    var timer = setTimeout(function() {
                        controller.abort();
                    }, requestTimeoutMs);

                    fetch('\(url.absoluteString)', {
                        method: 'HEAD',
                        cache: 'no-store',
                        signal: controller.signal
                    })
                        .then(function() {
                            clearTimeout(timer);
                            connectLiveSocket();
                        })
                        .catch(function() {
                            clearTimeout(timer);
                            scheduleRetry();
                        });
                }

                checkServer();
            })();
        """)
    }

    /// Force-reset all connections and reload the page.
    /// Called from JavaScript via the `forceReconnect` message handler
    /// when the WebView detects an unrecoverable connection issue.
    func forceReconnect() {
        guard !isForceReconnectInProgress else {
            print("Bridge: forceReconnect skipped — already in progress")
            return
        }
        print("Bridge: forceReconnect — tearing down all connections")
        reconnectVerificationToken = UUID()
        isReconnectAttemptInProgress = false
        isReinitializing = false
        isForceReconnectInProgress = true
        pendingReconnectOnBridgeAccept = false
        shouldRecreateWebViewOnBridgeAccept = false
        deferURLLoadsUntilWebViewRecreated = false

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
            self?.setupListener()

            DispatchQueue.main.asyncAfter(deadline: .now() + 0.3) { [weak self] in
                guard let self = self else { return }
                self.loadURL()
                self.scheduleReconnectVerification(after: 3.0, reason: "force-reconnect") { [weak self] in
                    guard let self = self else { return }
                    self.isForceReconnectInProgress = false
                    print("Bridge: forceReconnect fallback — recreating WebView")
                    self.reconnectVerificationToken = UUID()
                    self.recreateWebView?()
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

    func stateDidChange(to newState: NWListener.State) {
        switch newState {
        case .ready:
            if erlangStarted { break }
            erlangStarted = true
            print("Bridge: server ready, starting Erlang")

            guard let portValue = listener?.port?.rawValue else {
                print("Bridge: ERROR — listener port is nil, cannot start Erlang")
                return
            }

            setEnv(name: "ELIXIR_DESKTOP_OS", value: "ios")
            setEnv(name: "BRIDGE_PORT", value: String(portValue))
            setEnv(name: "HOME", value: home.path)
            let bindir = home.appendingPathComponent("bin")
            setEnv(name: "BINDIR", value: bindir.path)

            let urls = FileManager.default.urls(for: .documentDirectory, in: .userDomainMask)
            let logdir = urls[0].path
            let appdir = home.appendingPathComponent("app")
            let ret = start_erlang(appdir.path, logdir)
            let result = ret.map { String(cString: $0) } ?? "nil"
            print("Bridge: erlang start returned: " + result)

        case .failed(let error):
            print("Bridge: server failure: \(error.localizedDescription)")
        case .cancelled:
            print("Bridge: server cancelled")
        default:
            break
        }
    }

    private func didAccept(nwConnection: NWConnection) {
        let connection = ServerConnection(nwConnection: nwConnection, bridge: self)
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

        if pendingReconnectOnBridgeAccept {
            pendingReconnectOnBridgeAccept = false
            DispatchQueue.main.asyncAfter(deadline: .now() + bridgeAcceptReconnectDelay) { [weak self] in
                guard let self = self else { return }
                self.isReinitializing = false
                if self.shouldRecreateWebViewOnBridgeAccept {
                    self.shouldRecreateWebViewOnBridgeAccept = false
                    self.isReconnectAttemptInProgress = true
                    self.isForceReconnectInProgress = false
                    self.deferURLLoadsUntilWebViewRecreated = false
                    self.disconnectWebSocketInWebView()
                    print("Bridge: long-sleep recovery — recreating WebView after bridge accept")
                    self.reconnectVerificationToken = UUID()
                    self.recreateWebView?()
                    self.scheduleReconnectVerification(after: 3.0, reason: "bridge-accept-long-sleep") { [weak self] in
                        self?.forceReconnect()
                    }
                } else {
                    self.attemptReconnectWithFallback(reason: "bridge-accept")
                }
            }
        }
    }

    private func connectionDidStop(_ connection: ServerConnection) {
        connectionsQueue.sync {
            self.connectionsByID.removeValue(forKey: connection.id)
        }
    }

    private func stopListener() {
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
    let MTU = 65536

    private static var nextID: Int = 0
    private static let idLock = NSLock()
    let connection: NWConnection
    let id: Int
    var bridge: Bridge
    private var hasStopped = false
    private let stopLock = NSLock()

    init(nwConnection: NWConnection, bridge: Bridge) {
        self.bridge = bridge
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
        connection.receive(minimumIncompleteLength: 4, maximumLength: 4) { (data, _, isComplete, error) in
            if isComplete {
                self.connectionDidEnd()
                return
            }

            if let error = error {
                self.connectionDidFail(error: error)
                return
            }

            guard let data = data else {
                self.connectionDidEnd()
                return
            }
            let length: Int = Int(CFSwapInt32(data.uint32))
            self.connection.receive(minimumIncompleteLength: length, maximumLength: length) { (datain, _, isComplete, error) in
                if isComplete {
                    self.connectionDidEnd()
                    return
                }

                if let error = error {
                    self.connectionDidFail(error: error)
                    return
                }

                guard let datain = datain, datain.count >= 8 else {
                    print("Bridge: received incomplete data")
                    self.setupReceive()
                    return
                }

                let ref = datain.prefix(8)
                let data = datain.dropFirst(8)

                guard let json = try? JSONSerialization.jsonObject(with: data, options: []),
                      let array = json as? [Any],
                      let method = array[1] as? String,
                      let args = array[2] as? [Any] else {
                    print("Bridge: failed to parse message")
                    self.setupReceive()
                    return
                }

                if method == ":loadURL" {
                    if let urlStr = args[safe: 1] as? String {
                        self.bridge.setURL(url: urlStr)
                    }
                }
                if method == ":launchDefaultBrowser" {
                    if let urlStr = args[0] as? String {
                        self.bridge.launchDefaultBrowser(urlString: urlStr)
                    }
                }

                var response = ref
                if method == ":getOsDescription" {
                    response.append(self.dataToList(string: "iOS \(UIDevice().model)"))
                } else if method == ":getCanonicalName" {
                    response.append(self.dataToList(string: self.bridge.currentLocaleIdentifier()))
                } else {
                    response.append("use_mock".data(using: .utf8)!)
                }

                let size: UInt32 = CFSwapInt32(UInt32(response.count))
                var message = withUnsafeBytes(of: size) { Data($0) }
                message.append(response)
                self.send(data: message)
                self.setupReceive()
            }
        }
    }

    func dataToList(string: String) -> Data {
        return dataToList(data: string.data(using: .utf8)!)
    }
    func dataToList(data: Data) -> Data {
        let numbers = data.map { "\($0)" }
        return "[\(numbers.joined(separator: ","))]".data(using: .utf8)!
    }

    func send(data: Data) {
        self.connection.send(content: data, completion: .contentProcessed({ error in
            if let error = error {
                self.connectionDidFail(error: error)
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

extension Data {
    var uint32: UInt32 {
        get {
            let i32array = self.withUnsafeBytes { $0.load(as: UInt32.self) }
            return i32array
        }
    }
}

extension Array {
    subscript(safe index: Int) -> Element? {
        return indices.contains(index) ? self[index] : nil
    }
}
