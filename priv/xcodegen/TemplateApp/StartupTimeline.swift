import Foundation
import OSLog

enum DesktopStartupTimeline {
    enum Event: String {
        case nativeAppEntry = "native_app_entry"
        case swiftuiRootAppeared = "swiftui_root_appeared"
        case bridgeInitializationStarted = "bridge_initialization_started"
        case bridgeInitializationCompleted = "bridge_initialization_completed"
        case appExtractionDispatchRequested = "app_extraction_dispatch_requested"
        case appExtractionWorkerStarted = "app_extraction_worker_started"
        case appExtractionCacheMiss = "app_extraction_cache_miss"
        case appExtractionVersionMismatch = "app_extraction_version_mismatch"
        case appExtractionCacheHit = "app_extraction_cache_hit"
        case appUnzipStarted = "app_unzip_started"
        case appUnzipCompleted = "app_unzip_completed"
        case appExtractionWorkerCompleted = "app_extraction_worker_completed"
        case listenerSetupDispatched = "listener_setup_dispatched"
        case listenerSetupStarted = "listener_setup_started"
        case nwListenerStartCalled = "nw_listener_start_called"
        case nwListenerReadyCallback = "nw_listener_ready_callback"
        case webViewControllerConstructionStarted = "webview_controller_construction_started"
        case webViewControllerConstructed = "webview_controller_constructed"
        case listenerReadyMainHandler = "listener_ready_main_handler"
        case beamStartRequested = "beam_start_requested"
        case endpointURLReceived = "endpoint_url_received"
        case httpEndpointReady = "http_endpoint_ready"
        case webviewNavigationFinished = "webview_navigation_finished"
        case liveviewChannelJoined = "liveview_channel_joined"
    }

    private static let logger = Logger(
        subsystem: Bundle.main.bundleIdentifier ?? "elixir-mobile",
        category: "BridgeLifecycle"
    )

    static func mark(_ event: Event) {
        #if DEBUG
        let uptimeMs = Int64(ProcessInfo.processInfo.systemUptime * 1_000)
        logger.info("event=\(event.rawValue, privacy: .public) uptime_ms=\(uptimeMs, privacy: .public)")
        #endif
    }
}
