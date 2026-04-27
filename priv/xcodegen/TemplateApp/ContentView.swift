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
    @State private var didLaunch = false

    private func bindWebView(_ bridge: Bridge) {
        let wv = WebViewController()
        wv.webview.onFinish {
            self.isActive = true
        }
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
                }
                .frame(maxWidth: .infinity, maxHeight: .infinity)
                .background(Color("SplashBackground"))
                .ignoresSafeArea()
            } else if self.isActive, let wv = webview {
                wv.ignoresSafeArea()
            } else {
                Color("SplashBackground")
                    .ignoresSafeArea()
            }
        }
        .onAppear {
            // Guard against SwiftUI calling onAppear multiple times
            guard !didLaunch else { return }
            didLaunch = true

            // Bridge init is lightweight (no I/O).
            // Heavy zip extraction runs on a background thread to
            // avoid blocking the UI and triggering the watchdog.
            let bridge: Bridge
            do {
                bridge = try Bridge()
            } catch {
                print("Bridge init failed: \(error)")
                self.errorMessage = error.localizedDescription
                return
            }

            DispatchQueue.global(qos: .userInitiated).async {
                do {
                    try bridge.extractAppIfNeeded()
                } catch {
                    DispatchQueue.main.async {
                        print("Bridge extract failed: \(error)")
                        self.errorMessage = error.localizedDescription
                    }
                    return
                }

                DispatchQueue.main.async {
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
