import SwiftUI
import WebKit

@main
struct BaselineHostApp: App {
    var body: some Scene {
        WindowGroup {
            BaselineProbeWebView(delayMilliseconds: requestedDelayMilliseconds)
                .ignoresSafeArea()
        }
    }

    private var requestedDelayMilliseconds: Int {
        let prefix = "--baseline-probe-delay-ms="
        let requested = ProcessInfo.processInfo.arguments
            .first(where: { $0.hasPrefix(prefix) })
            .flatMap { Int($0.dropFirst(prefix.count)) }

        if let requested, [100, 250, 500, 1_000].contains(requested) {
            return requested
        }

        return 100
    }
}

private struct BaselineProbeWebView: UIViewRepresentable {
    let delayMilliseconds: Int

    func makeUIView(context: Context) -> WKWebView {
        let webView = WKWebView()
        webView.loadHTMLString(Self.html(delayMilliseconds: delayMilliseconds), baseURL: nil)
        return webView
    }

    func updateUIView(_ webView: WKWebView, context: Context) {}

    private static func html(delayMilliseconds: Int) -> String {
        """
        <!doctype html>
        <html>
          <head>
            <meta name="viewport" content="width=device-width, initial-scale=1">
            <style>
              body { font: 20px -apple-system, sans-serif; padding: 32px; }
              button { font: inherit; padding: 12px 20px; }
            </style>
          </head>
          <body>
            <button id="start" type="button" onclick="startProbe()">Start probe</button>
            <p id="status" role="status" aria-live="polite">Probe waiting</p>
            <script>
              const delayMs = \(delayMilliseconds);
              function startProbe() {
                const button = document.getElementById("start");
                if (button.disabled) return;
                button.disabled = true;
                const startedAt = performance.now();
                const status = document.getElementById("status");
                status.textContent = "Probe timer armed";
                window.setTimeout(() => {
                  const actualDelayMs = Math.round(performance.now() - startedAt);
                  status.textContent = `Probe ready ${actualDelayMs}`;
                }, delayMs);
              }
            </script>
          </body>
        </html>
        """
    }
}
