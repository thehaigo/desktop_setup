defmodule DesktopSetup.IosTemplateTest do
  use ExUnit.Case, async: true

  test "the WebView controller exposes the JavaScript completion callback used by Bridge" do
    template =
      :desktop_setup
      |> :code.priv_dir()
      |> to_string()
      |> Path.join("xcodegen/TemplateApp/WebViewController.swift")
      |> File.read!()

    assert template =~ "func evaluateJavaScript("
    assert template =~ "completionHandler: @escaping (Any?, Error?) -> Void"

    assert template =~
             "webview.webview.evaluateJavaScript(script, completionHandler: completionHandler)"
  end

  test "Bridge emits only static lifecycle events in a dedicated log category" do
    template =
      :desktop_setup
      |> :code.priv_dir()
      |> to_string()
      |> Path.join("xcodegen/TemplateApp/Bridge.swift")
      |> File.read!()

    assert template =~ "import OSLog"
    assert template =~ "category: \"BridgeLifecycle\""
    assert template =~ "DesktopStartupTimeline.mark(.listenerReadyMainHandler)"
    assert template =~ "event=webview_bound"
    assert template =~ "event=webview_load_requested"
    assert template =~ "DesktopStartupTimeline.mark(.endpointURLReceived)"
    assert template =~ "event=foreground_reinit"
    assert template =~ "event=foreground_same_webview_reconnect"
    assert template =~ "event=bridge_connection_accepted"
    assert template =~ "window.liveSocket.main.isConnected()"
    assert template =~ "window.liveSocket.disconnect(function()"
    assert template =~ "window.liveSocket.connect()"
    assert template =~ "window.__bridgeRecoveryVerified === true"
    assert template =~ "window.__bridgeRecoveryVerified = false"
    assert template =~ "window.__bridgeRecoveryVerified = true"

    assert template =~
             "func webViewDidFinishNavigation(webView target: WKWebView, navigation: WKNavigation?)"

    assert template =~ "recoveryGate.invalidate()"
    assert template =~ "window.__bridgeRecoveryAttempt === attemptToken"
    assert template =~ "webview_recovery_navigation_retry"
    assert template =~ "webview_recovery_navigation_timeout"
    assert template =~ "webview_recovery_failed"
    assert template =~ "private let navigationTimeout: TimeInterval = 15"
    assert template =~ "scheduleNavigationTimeout"
    assert template =~ "event=liveview_reconnect_script_error"
    assert template =~ "DesktopStartupTimeline.mark(.liveviewChannelJoined)"
    assert template =~ "event=liveview_reconnect_timeout"
    assert template =~ "DesktopStartupTimeline.mark(.httpEndpointReady)"
    assert template =~ "waitForEndpointReady"
    assert template =~ "event=force_reconnect_started"
  end

  test "foreground recovery keeps the same WebView and cancels stale checks" do
    root = :desktop_setup |> :code.priv_dir() |> to_string() |> Path.join("xcodegen/TemplateApp")
    app = root |> Path.join("TemplateApp.swift") |> File.read!()
    bridge = root |> Path.join("Bridge.swift") |> File.read!()
    [_, inactive] = String.split(app, "case .inactive:", parts: 2)

    refute inactive |> String.split("case .background:") |> hd() =~ "suspendWebSocket"
    assert inactive =~ "bridge.suspendForBackground()"
    assert bridge =~ "guard appWasSuspended else { return }"
    assert bridge =~ ~s|self.attemptReconnectWithFallback(reason: "bridge-accept")|
    refute bridge =~ "shouldRecreateWebViewOnBridgeAccept"
    assert bridge =~ "liveViewVerification?.cancel()"
    assert bridge =~ "window.__bridgeCancelRecovery()"
    assert bridge =~ "Task { @MainActor"
    assert bridge =~ "canVerifyLiveView(generation: generation, webView: webView)"
  end

  test "recovery starts after the WebView navigation finishes" do
    template =
      :desktop_setup
      |> :code.priv_dir()
      |> to_string()
      |> Path.join("xcodegen/TemplateApp/ContentView.swift")
      |> File.read!()

    assert template =~ "guard bridge.isCurrentWebView(target) else { return }"

    assert template =~
             "bridge.webViewDidFinishNavigation(webView: target, navigation: navigation)"

    assert template =~
             "bridge.webViewDidFailNavigation(webView: target, navigation: navigation, error: error)"

    assert template =~ "guard bridge.isCurrentWebView(target) else { return }"
  end

  test "recreated WebViews receive a new SwiftUI identity" do
    template =
      :desktop_setup
      |> :code.priv_dir()
      |> to_string()
      |> Path.join("xcodegen/TemplateApp/ContentView.swift")
      |> File.read!()

    assert template =~ "@State private var webviewIdentity = UUID()"
    assert template =~ "self.webviewIdentity = UUID()"
    assert template =~ "wv.ignoresSafeArea().id(webviewIdentity)"
  end

  test "recovery failures can be retried and a successful current navigation clears the error" do
    template =
      :desktop_setup
      |> :code.priv_dir()
      |> to_string()
      |> Path.join("xcodegen/TemplateApp/ContentView.swift")
      |> File.read!()

    assert template =~ "@State private var canRetryRecovery = false"
    assert template =~ "Button(\"Retry Connection\")"
    assert template =~ "bridge.forceReconnect()"
    assert template =~ "self.canRetryRecovery = true"
    assert template =~ "bridge.webViewRecoverySucceeded = {"
    assert template =~ "self.errorMessage = nil"
    assert template =~ "self.canRetryRecovery = false"
  end

  test "foreground recovery clears the suspension guard before bridge accept" do
    template =
      :desktop_setup
      |> :code.priv_dir()
      |> to_string()
      |> Path.join("xcodegen/TemplateApp/Bridge.swift")
      |> File.read!()

    reinit =
      template
      |> String.split("func reinit() {", parts: 2)
      |> List.last()
      |> String.split("private func attemptReconnectWithFallback", parts: 2)
      |> hd()

    assert {resume_index, _length} = :binary.match(reinit, "appWasSuspended = false")

    assert {generation_index, _length} =
             :binary.match(reinit, "let generation = recoveryGate.beginAttempt()")

    assert resume_index < generation_index
  end

  test "startup timeline markers use a debug-only monotonic BridgeLifecycle log" do
    root = :desktop_setup |> :code.priv_dir() |> to_string() |> Path.join("xcodegen/TemplateApp")
    timeline = root |> Path.join("StartupTimeline.swift") |> File.read!()
    bridge = root |> Path.join("Bridge.swift") |> File.read!()
    content = root |> Path.join("ContentView.swift") |> File.read!()

    assert timeline =~ "#if DEBUG"
    assert timeline =~ "ProcessInfo.processInfo.systemUptime"
    assert timeline =~ "category: \"BridgeLifecycle\""
    assert timeline =~ "uptime_ms=\\(uptimeMs"
    assert timeline =~ "native_app_entry"
    assert timeline =~ "swiftui_root_appeared"
    assert timeline =~ "bridge_initialization_started"
    assert timeline =~ "app_extraction_cache_miss"
    assert timeline =~ "app_unzip_started"
    assert timeline =~ "nw_listener_ready_callback"

    assert timeline =~ "case listenerReadyMainHandler = \"listener_ready_main_handler\""

    assert timeline =~ "beam_start_requested"
    assert timeline =~ "endpoint_url_received"
    assert timeline =~ "webview_navigation_finished"
    assert bridge =~ "DesktopStartupTimeline.mark(.endpointURLReceived)"
    assert bridge =~ "DesktopStartupTimeline.mark(.beamStartRequested)"
    assert bridge =~ "DesktopStartupTimeline.mark(.appExtractionCacheMiss)"
    assert bridge =~ "DesktopStartupTimeline.mark(.appUnzipStarted)"
    assert bridge =~ "DesktopStartupTimeline.mark(.nwListenerStartCalled)"
    assert content =~ "DesktopStartupTimeline.mark(.swiftuiRootAppeared)"
    assert content =~ "DesktopStartupTimeline.mark(.appExtractionWorkerStarted)"
    assert content =~ "DesktopStartupTimeline.mark(.webViewControllerConstructionStarted)"
    assert content =~ "DesktopStartupTimeline.mark(.webviewNavigationFinished)"

    harness =
      :desktop_setup
      |> :code.priv_dir()
      |> to_string()
      |> Path.join("ios_baseline/BaselineHost/BaselineHostApp.swift")
      |> File.read!()

    assert harness =~ "WKWebView()"
    assert harness =~ "loadHTMLString"
    assert harness =~ "performance.now()"
    assert harness =~ "window.setTimeout"
    refute harness =~ "evaluateJavaScript"
  end

  test "the archive cache records build identity only after successful extraction" do
    bridge =
      :desktop_setup
      |> :code.priv_dir()
      |> to_string()
      |> Path.join("xcodegen/TemplateApp/Bridge.swift")
      |> File.read!()

    cache =
      :desktop_setup
      |> :code.priv_dir()
      |> to_string()
      |> Path.join("xcodegen/TemplateApp/AppArchiveCache.swift")
      |> File.read!()

    assert bridge =~ "AppArchiveCache.decision("
    assert bridge =~ "AppArchiveCache.extractIfNeeded("
    assert bridge =~ "if FileManager.default.fileExists(atPath: appdir.path)"
    assert bridge =~ "try FileManager.default.removeItem(atPath: appdir.path)"
    refute bridge =~ "removeItem(atPath: home.path)"
    assert bridge =~ "UserDefaults.standard.set(buildDate, forKey: \"app_build_date\")"

    assert {unzip_index, _length} = :binary.match(cache, "try unzip()")
    assert {save_index, _length} = :binary.match(cache, "saveBuild(currentBuild)")
    assert unzip_index < save_index
  end

  @tag skip: is_nil(System.find_executable("swiftc"))
  test "Swift archive-cache fixtures cover retry, version update, cache hit, fallback and user-data retention" do
    swiftc = System.find_executable("swiftc")
    assert is_binary(swiftc)

    root = :desktop_setup |> :code.priv_dir() |> to_string() |> Path.join("xcodegen/TemplateApp")
    cache_source = Path.join(root, "AppArchiveCache.swift")
    fixture_source = Path.expand("../ios_app_archive_cache.swift", __DIR__)

    binary =
      Path.join(
        System.tmp_dir!(),
        "desktop-app-archive-cache-#{System.unique_integer([:positive])}"
      )

    module_cache = binary <> "-modules"

    on_exit(fn ->
      File.rm(binary)
      File.rm_rf(module_cache)
    end)

    {compile_output, 0} =
      System.cmd(
        swiftc,
        ["-module-cache-path", module_cache, cache_source, fixture_source, "-o", binary],
        stderr_to_stdout: true
      )

    {fixture_output, 0} = System.cmd(binary, [], stderr_to_stdout: true)

    assert is_binary(compile_output)
    assert fixture_output =~ "AppArchiveCache: 6 scenarios passed"
  end
end
