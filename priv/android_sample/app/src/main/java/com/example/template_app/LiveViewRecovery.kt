package com.example.template_app

import android.app.Activity
import android.app.AlertDialog
import android.net.Uri
import android.util.Log
import android.webkit.WebView
import kotlinx.coroutines.CoroutineScope
import kotlinx.coroutines.Dispatchers
import kotlinx.coroutines.Job
import kotlinx.coroutines.SupervisorJob
import kotlinx.coroutines.cancel
import kotlinx.coroutines.delay
import kotlinx.coroutines.launch
import kotlinx.coroutines.suspendCancellableCoroutine
import kotlinx.coroutines.withTimeoutOrNull
import org.json.JSONObject
import kotlin.coroutines.resume

/** Activity-owned, main-thread coordinator; independent of BEAM startup and transport. */
internal class LiveViewRecovery(private val activity: Activity) {
    private val scope = CoroutineScope(SupervisorJob() + Dispatchers.Main.immediate)
    private var attempt: Job? = null
    private var dialog: AlertDialog? = null

    fun suspend(view: WebView, endpoint: String) {
        cancelAttempt()
        if (!isOnEndpoint(view.url, endpoint)) return
        view.evaluateJavascript("""
            (function() {
                if (window.__bridgeCancelRecovery) window.__bridgeCancelRecovery();
                window.__bridgeSuspended = true;
                if (window.liveSocket) window.liveSocket.disconnect();
            })();
        """.trimIndent(), null)
    }

    fun detach(view: WebView, endpoint: String) {
        cancelAttempt()
        if (isOnEndpoint(view.url, endpoint)) {
            view.evaluateJavascript("if (window.__bridgeCancelRecovery) window.__bridgeCancelRecovery();", null)
        }
    }

    fun resume(view: WebView, endpoint: String) {
        cancelAttempt()
        val page = view.url ?: return
        if (!isOnEndpoint(page, endpoint)) return
        attempt = scope.launch {
            // Use the loaded page for user-initiated retry, never the startup URL.
            val result = withTimeoutOrNull(1000) { evaluate(view, recoveryScript(JSONObject.quote(endpoint))) }
            if (result == "true") return@launch
            delay(15000)
            if (view.url != page) return@launch
            val verified = withTimeoutOrNull(1000) {
                evaluate(view, "window.__bridgeRecoveryVerified === true")
            } == "true"
            if (verified || view.url != page || activity.isFinishing || activity.isDestroyed) return@launch
            Log.w("Bridge", "event=liveview_recovery_timeout")
            dialog = AlertDialog.Builder(activity)
                .setTitle("Connection could not be restored")
                .setMessage("Retry loading this page. If the local server has stopped, close and reopen the app.")
                .setPositiveButton("Retry") { _, _ ->
                    if (view.url == page) view.reload()
                }
                .setNegativeButton("Cancel", null)
                .show()
        }
    }

    fun dispose(view: WebView, endpoint: String) {
        suspend(view, endpoint)
        scope.cancel()
    }

    private fun cancelAttempt() {
        attempt?.cancel()
        attempt = null
        dialog?.dismiss()
        dialog = null
    }

    private suspend fun evaluate(view: WebView, script: String): String? =
        suspendCancellableCoroutine { continuation ->
            view.evaluateJavascript(script) { result -> continuation.resume(result) }
        }

    private fun isOnEndpoint(page: String?, endpoint: String): Boolean {
        if (page == null || endpoint.isBlank()) return false
        val expected = Uri.parse(endpoint)
        val current = Uri.parse(page)
        return expected.host != null && current.scheme == expected.scheme &&
            current.host == expected.host && current.port == expected.port
    }

    private fun recoveryScript(recoveryURL: String) = """
        (function() {
            if (window.__bridgeCancelRecovery) window.__bridgeCancelRecovery();
            window.__bridgeSuspended = false;
            window.__bridgeRecoveryVerified = false;
            window.__bridgeRecoveryFailed = false;
            var deadline = Date.now() + 15000;
            var active = true;
            var timer, requestTimer, request;

            function cancel() {
                active = false;
                clearTimeout(timer);
                clearTimeout(requestTimer);
                if (request) request.abort();
                if (window.__bridgeCancelRecovery === cancel) window.__bridgeCancelRecovery = null;
            }
            window.__bridgeCancelRecovery = cancel;

            function current() { return active && !window.__bridgeSuspended; }
            function fail() {
                if (!current()) return;
                window.__bridgeRecoveryFailed = true;
                cancel();
            }
            function retry(fn, wait) {
                if (!current()) return;
                if (Date.now() >= deadline) { fail(); return; }
                timer = setTimeout(fn, wait);
            }
            function joined() {
                var socket = window.liveSocket;
                if (socket && typeof socket.isConnected === 'function' && !socket.isConnected()) return false;
                var main = socket && socket.main;
                if (!main || typeof main.isConnected !== 'function' || !main.isConnected()) return false;
                window.__bridgeRecoveryVerified = true;
                cancel();
                return true;
            }
            function verifyJoin() {
                if (!current() || joined()) return;
                retry(verifyJoin, 250);
            }
            function checkServer() {
                if (!current() || joined()) return;
                if (Date.now() >= deadline) { fail(); return; }
                var socket = window.liveSocket;
                if (!socket) { retry(checkServer, 250); return; }
                request = new AbortController();
                requestTimer = setTimeout(function() { request.abort(); }, 1000);
                fetch(${recoveryURL}, {method: 'HEAD', cache: 'no-store', signal: request.signal})
                    .then(function(response) {
                        clearTimeout(requestTimer);
                        request = null;
                        if (!current() || joined()) return;
                        if (!response.ok || window.liveSocket !== socket) { retry(checkServer, 250); return; }
                        if (Date.now() >= deadline) { fail(); return; }
                        // Some LiveSocket versions cannot reopen while old transport is closing.
                        retry(fail, Math.max(0, deadline - Date.now()));
                        socket.disconnect(function() {
                            if (!current()) return;
                            if (Date.now() >= deadline) { fail(); return; }
                            clearTimeout(timer);
                            socket.connect();
                            verifyJoin();
                        });
                    })
                    .catch(function() {
                        clearTimeout(requestTimer);
                        request = null;
                        retry(checkServer, 250);
                    });
            }
            if (joined()) return true;
            // Fast path: skip HTTP probing if the existing transport can rejoin.
            if (window.liveSocket) window.liveSocket.connect();
            retry(checkServer, 1000);
            return false;
        })();
    """.trimIndent()
}
