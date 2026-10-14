//
//  ContentView.swift
//  TemplateApp
//

import SwiftUI
import UIKit
import WebKit

struct ContentView: View {
    @State var isActive: Bool = false
    @State var webview: WebViewController?
    @State var errorMessage: String?
    @State private var bridge: Bridge?
    @State private var canRetryRecovery = false
    @State private var didLaunch = false
    @State private var webviewIdentity = UUID()

    private func bindWebView(_ bridge: Bridge) {
        DesktopStartupTimeline.mark(.webViewControllerConstructionStarted)
        let wv = WebViewController()
        DesktopStartupTimeline.mark(.webViewControllerConstructed)
        wv.webview.onFinish { target, navigation in
            DispatchQueue.main.async {
                guard bridge.isCurrentWebView(target) else { return }
                DesktopStartupTimeline.mark(.webviewNavigationFinished)
                self.isActive = true
                bridge.webViewDidFinishNavigation(webView: target, navigation: navigation)
            }
        }
        wv.webview.onFail { target, navigation, error in
            DispatchQueue.main.async {
                bridge.webViewDidFailNavigation(webView: target, navigation: navigation, error: error)
            }
        }
        self.webviewIdentity = UUID()
        self.webview = wv
        bridge.setWebView(view: wv)
    }

    var body: some View {
        VStack {
            if let error = errorMessage {
                VStack(spacing: 12) {
                    Image(systemName: "exclamationmark.triangle")
                        .font(.largeTitle)
                        .foregroundColor(.red)
                    Text("Failed to start")
                        .font(.headline)
                    Text(error)
                        .font(.caption)
                        .foregroundColor(.secondary)
                        .multilineTextAlignment(.center)
                        .padding(.horizontal)
                    if canRetryRecovery {
                        Button("Retry Connection") {
                            guard let bridge = self.bridge else { return }
                            self.errorMessage = nil
                            self.canRetryRecovery = false
                            bridge.forceReconnect()
                        }
                        .buttonStyle(.borderedProminent)
                    }
                }
                .frame(maxWidth: .infinity, maxHeight: .infinity)
                .background(Color("SplashBackground"))
                .ignoresSafeArea()
            } else if self.isActive, let wv = webview {
                wv.ignoresSafeArea().id(webviewIdentity)
            } else {
                Color("SplashBackground")
                    .ignoresSafeArea()
            }
        }
        .onAppear {
            DesktopStartupTimeline.mark(.swiftuiRootAppeared)
            // Guard against SwiftUI calling onAppear multiple times
            guard !didLaunch else { return }
            didLaunch = true

            // Bridge init is lightweight (no I/O).
            // Heavy zip extraction runs on a background thread to
            // avoid blocking the UI and triggering the watchdog.
            DesktopStartupTimeline.mark(.bridgeInitializationStarted)
            let bridge: Bridge
            do {
                bridge = try Bridge()
            } catch {
                print("Bridge init failed: \(error)")
                self.errorMessage = error.localizedDescription
                return
            }
            DesktopStartupTimeline.mark(.bridgeInitializationCompleted)

            bridge.webViewRecoveryFailed = { message in
                self.errorMessage = message
                self.canRetryRecovery = true
            }
            bridge.webViewRecoverySucceeded = {
                self.errorMessage = nil
                self.canRetryRecovery = false
                self.isActive = true
            }
            self.bridge = bridge

            DesktopStartupTimeline.mark(.appExtractionDispatchRequested)
            DispatchQueue.global(qos: .userInitiated).async {
                DesktopStartupTimeline.mark(.appExtractionWorkerStarted)
                do {
                    try bridge.extractAppIfNeeded()
                } catch {
                    DispatchQueue.main.async {
                        print("Bridge extract failed: \(error)")
                        self.errorMessage = error.localizedDescription
                    }
                    return
                }

                DesktopStartupTimeline.mark(.appExtractionWorkerCompleted)
                DesktopStartupTimeline.mark(.listenerSetupDispatched)
                DispatchQueue.main.async {
                    DesktopStartupTimeline.mark(.listenerSetupStarted)
                    bridge.setupListener()
                    bridge.recreateWebView = {
                        DispatchQueue.main.async {
                            self.bindWebView(bridge)
                        }
                    }
                    self.bindWebView(bridge)
                }
            }
        }
    }
}

struct ContentView_Previews: PreviewProvider {
    static var previews: some View {
        ContentView()
    }
}
