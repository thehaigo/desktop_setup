//
//  WebView.swift
//
//  Created by Dominic Letz on 19.09.22
//

import Foundation
import Combine

import SwiftUI
import UIKit
import WebKit

final class WebView: NSObject, WKNavigationDelegate, WKUIDelegate, WKScriptMessageHandler {
    var webview: WKWebView
    var finish: ((WKWebView, WKNavigation?) -> Void)?
    var fail: ((WKWebView, WKNavigation?, Error) -> Void)?
    
    override init() {
        // Enable javascript in WKWebView to interact with the web app
        let preferences = WKPreferences()
        // preferences.javaScriptEnabled = true
        
        let page = WKWebpagePreferences()
        page.allowsContentJavaScript = true
        
        let configuration = WKWebViewConfiguration()
        configuration.limitsNavigationsToAppBoundDomains = true
        configuration.preferences = preferences
        configuration.defaultWebpagePreferences = page
        
        webview = WKWebView(frame: CGRect.zero, configuration: configuration)
        // webView.navigationDelegate = context.coordinator
        webview.allowsBackForwardNavigationGestures = true
        webview.scrollView.isScrollEnabled = true
        
        super.init()
        
        configuration.userContentController.add(self, name: "openSafari")
        configuration.userContentController.add(self, name: "consoleLog")
        configuration.userContentController.add(self, name: "error")
        configuration.userContentController.add(self, name: "forceReconnect")

        // fixing the zoom level
        addScript(configuration, "var meta = document.createElement('meta');" +
            "meta.name = 'viewport';" +
            "meta.content = 'width=device-width, initial-scale=1.0, maximum-scale=1.0, user-scalable=no';" +
            "var head = document.getElementsByTagName('head')[0];" +
            "head.appendChild(meta);")
        
        // Forward JS console messages to Xcode console
        addScript(configuration, """
            (function() {
                const levels = ['log', 'warn', 'error', 'info', 'debug'];
                levels.forEach(function(level) {
                    const original = console[level];
                    console[level] = function() {
                        const args = Array.prototype.slice.call(arguments).map(function(arg) {
                            try { return typeof arg === 'object' ? JSON.stringify(arg) : String(arg); }
                            catch(e) { return String(arg); }
                        });
                        if (window.webkit && window.webkit.messageHandlers.consoleLog) {
                            window.webkit.messageHandlers.consoleLog.postMessage(
                                { level: level, message: args.join(' ') }
                            );
                        }
                        original.apply(console, arguments);
                    };
                });
                window.onerror = function(msg, url, line, column, error) {
                    if (window.webkit && window.webkit.messageHandlers.consoleLog) {
                        window.webkit.messageHandlers.consoleLog.postMessage(
                            { level: 'error', message: msg + ' (' + url + ':' + line + ':' + column + ')' }
                        );
                    }
                };
            })();
        """)
        
        
        // fixing the onlick event
        // https://stackoverflow.com/a/27525707
        addScript(configuration, """
            document.querySelectorAll('a').forEach(node => {
                node.style.cursor = "pointer";
            })
        """)
        
        webview.navigationDelegate = self
        webview.uiDelegate = self
    }
    
    func addScript(_ config: WKWebViewConfiguration, _ script: String) {
        let script: WKUserScript = WKUserScript(source: script, injectionTime: .atDocumentEnd, forMainFrameOnly: true)
        config.userContentController.addUserScript(script)
    }
    
    func onFinish(finish: @escaping (WKWebView, WKNavigation?) -> Void) {
        self.finish = finish
    }

    func onFail(fail: @escaping (WKWebView, WKNavigation?, Error) -> Void) {
        self.fail = fail
    }

    func evaluateJavaScript(_ script: String) {
        DispatchQueue.main.async { [weak self] in
            self?.webview.evaluateJavaScript(script) { _, error in
                if let error = error {
                    print("JS evaluation error: \(error.localizedDescription)")
                }
            }
        }
    }
    
    func webView(_ webView: WKWebView,
                          didFinish navigation: WKNavigation!) {
        if let fun = self.finish {
            fun(webView, navigation)
        }
    }

    func webView(_ webView: WKWebView,
                 didFail navigation: WKNavigation!,
                 withError error: Error) {
        fail?(webView, navigation, error)
    }

    func webView(_ webView: WKWebView,
                 didFailProvisionalNavigation navigation: WKNavigation!,
                 withError error: Error) {
        fail?(webView, navigation, error)
    }
    
    // MARK: - WKUIDelegate (JS alert / confirm / prompt)

    func webView(_ webView: WKWebView,
                 runJavaScriptAlertPanelWithMessage message: String,
                 initiatedByFrame frame: WKFrameInfo,
                 completionHandler: @escaping () -> Void) {
        let alert = UIAlertController(title: nil, message: message, preferredStyle: .alert)
        alert.addAction(UIAlertAction(title: "OK", style: .default) { _ in
            completionHandler()
        })
        topViewController()?.present(alert, animated: true)
    }

    func webView(_ webView: WKWebView,
                 runJavaScriptConfirmPanelWithMessage message: String,
                 initiatedByFrame frame: WKFrameInfo,
                 completionHandler: @escaping (Bool) -> Void) {
        let alert = UIAlertController(title: nil, message: message, preferredStyle: .alert)
        alert.addAction(UIAlertAction(title: "Cancel", style: .cancel) { _ in
            completionHandler(false)
        })
        alert.addAction(UIAlertAction(title: "OK", style: .default) { _ in
            completionHandler(true)
        })
        topViewController()?.present(alert, animated: true)
    }

    func webView(_ webView: WKWebView,
                 runJavaScriptTextInputPanelWithPrompt prompt: String,
                 defaultText: String?,
                 initiatedByFrame frame: WKFrameInfo,
                 completionHandler: @escaping (String?) -> Void) {
        let alert = UIAlertController(title: nil, message: prompt, preferredStyle: .alert)
        alert.addTextField { textField in
            textField.text = defaultText
        }
        alert.addAction(UIAlertAction(title: "Cancel", style: .cancel) { _ in
            completionHandler(nil)
        })
        alert.addAction(UIAlertAction(title: "OK", style: .default) { _ in
            completionHandler(alert.textFields?.first?.text)
        })
        topViewController()?.present(alert, animated: true)
    }

    /// Find the topmost presented view controller to present alerts on.
    private func topViewController() -> UIViewController? {
        guard let scene = UIApplication.shared.connectedScenes.first as? UIWindowScene,
              var vc = scene.windows.first(where: { $0.isKeyWindow })?.rootViewController else {
            return nil
        }
        while let presented = vc.presentedViewController {
            vc = presented
        }
        return vc
    }

    // MARK: - WKScriptMessageHandler

    func userContentController(_ userContentController: WKUserContentController, didReceive message: WKScriptMessage) {
        switch message.name {
        case "openSafari":
            if let urlString = message.body as? String, let url = URL(string: urlString) {
                if UIApplication.shared.canOpenURL(url) {
                    UIApplication.shared.open(url)
                }
            }
        case "consoleLog":
            if let body = message.body as? [String: Any],
               let level = body["level"] as? String,
               let msg = body["message"] as? String {
                if Bridge.instance?.shouldSuppressTransientJavaScriptError(msg) == true {
                    print("JS [suppressed] \(msg)")
                    return
                }
                if level == "error" || level == "warn" {
                    print("JS [\(level)] \(msg)")
                }
            }
        case "error":
            let error = (message.body as? [String: Any])?["message"] as? String ?? "unknown"
            if Bridge.instance?.shouldSuppressTransientJavaScriptError(error) == true {
                print("JS [suppressed] \(error)")
                return
            }
            print("JavaScript error: \(error)")
        case "forceReconnect":
            print("[WebView] forceReconnect called from JS")
            let generation = (message.body as? [String: Any])?["generation"] as? String
            DispatchQueue.main.async {
                if let bridge = Bridge.instance {
                    if let generation = generation {
                        bridge.forceReconnect(generationID: generation, sourceWebView: message.webView)
                    }
                } else {
                    // Bridgeがない場合はフォールバックでリロード
                    self.webview.reload()
                }
            }
        default:
            print("WebView: received unknown message: \(message.name)")
        }
    }

    // call Native -> JS 
    private func evalJavaScript(message: String) {
        let executeScript: String = "window.callFromNative(\"\(message)\");"
        webview.evaluateJavaScript(executeScript, completionHandler: { (object, error) -> Void in
            if let object = object {
                print(object)
            }
            if let error = error {
                print(error)
            }
        })
    }
}
