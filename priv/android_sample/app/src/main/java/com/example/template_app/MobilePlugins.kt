package com.example.template_app

import android.util.Base64
import androidx.activity.ComponentActivity
import org.json.JSONArray
import org.json.JSONException
import org.json.JSONObject
import org.json.JSONTokener
import java.io.IOException
import java.security.MessageDigest
import java.security.SecureRandom
import java.util.concurrent.ConcurrentHashMap
import java.util.concurrent.Executor
import java.util.concurrent.RejectedExecutionException
import java.util.concurrent.atomic.AtomicBoolean

/** Native plugins run on the main thread. Completion may be called from any thread. */
interface MobilePlugin {
    fun invoke(
        activity: ComponentActivity,
        action: String,
        input: JSONObject,
        completion: (JSONObject) -> Unit
    )
}

data class RegisteredMobilePlugin(val plugin: MobilePlugin, val actions: Set<String>)

internal object MobilePluginSession {
    val token: String = ByteArray(32).also { SecureRandom().nextBytes(it) }
        .joinToString("") { "%02x".format(it.toInt() and 0xff) }
}

/** A single BEAM bridge connection owns its requests and receives their results. */
internal class MobilePluginConnection(
    private val activity: ComponentActivity,
    private val send: (Long, String) -> Unit,
    private val resultWriter: Executor
) {
    private val open = AtomicBoolean(true)
    private val pending = ConcurrentHashMap<String, AtomicBoolean>()

    fun handle(ref: Long, frame: JSONArray) {
        if (ref == 0L) return // Reference zero is reserved for native results.
        val args = frame.optJSONArray(2)
        if (frame.length() != 3 || frame.opt(1) != ":request" || args?.length() != 5) {
            return reply(ref, "invalid_request")
        }

        val token = args.opt(4) as? String
        if (token == null || token.length != MobilePluginSession.token.length || !MessageDigest.isEqual(
                MobilePluginSession.token.toByteArray(Charsets.UTF_8), token.toByteArray(Charsets.UTF_8)
            )
        ) {
            return reply(ref, "unauthorized")
        }

        val plugin = args.opt(0) as? String
        val action = args.opt(1) as? String
        val requestId = args.opt(2) as? String
        val encoded = args.opt(3) as? String
        if (plugin == null || action == null || requestId == null || encoded == null ||
            !namePattern.matches(plugin) || !namePattern.matches(action) ||
            !requestIdPattern.matches(requestId)
        ) {
            return reply(ref, "invalid_request")
        }
        val registered = MobilePluginRegistry.plugins[plugin]
        if (registered == null || action !in registered.actions) return reply(ref, "unsupported")
        val input = decodeInput(encoded) ?: return reply(ref, "invalid_request")
        if (pending.containsKey(requestId)) return reply(ref, "invalid_request")
        if (pending.size >= MAX_PENDING) {
            reply(ref, "accepted")
            send(0, envelope(requestId, error("busy")))
            return
        }

        val completed = AtomicBoolean(false)
        pending[requestId] = completed
        reply(ref, "accepted")
        val completion: (JSONObject) -> Unit = { result ->
            if (completed.compareAndSet(false, true) && open.get()) {
                try {
                    resultWriter.execute {
                        try {
                            if (open.get()) send(0, envelope(requestId, result))
                        } catch (_: IOException) {
                            close()
                        } finally {
                            pending.remove(requestId, completed)
                        }
                    }
                } catch (_: RejectedExecutionException) {
                    pending.remove(requestId, completed)
                }
            }
        }

        activity.runOnUiThread {
            when {
                !open.get() -> pending.remove(requestId, completed)
                activity.isFinishing || activity.isDestroyed -> completion(error("unavailable"))
                else -> try {
                    registered.plugin.invoke(activity, action, input, completion)
                } catch (_: Exception) {
                    completion(error("native_error"))
                }
            }
        }
    }

    fun close() {
        open.set(false)
        pending.clear()
    }

    private fun reply(ref: Long, status: String) = send(ref, JSONObject.quote(status))

    private fun decodeInput(encoded: String): JSONObject? {
        if (encoded.length > MAX_BASE64_BYTES) return null
        return try {
            val decoded = Base64.decode(encoded, Base64.NO_WRAP)
            if (decoded.size > MAX_JSON_BYTES || Base64.encodeToString(decoded, Base64.NO_WRAP) != encoded) {
                return null
            }
            val json = JSONTokener(decoded.toString(Charsets.UTF_8))
            val value = json.nextValue() as? JSONObject
            value?.takeIf { json.nextClean() == '\u0000' }
        } catch (_: IllegalArgumentException) {
            null
        } catch (_: JSONException) {
            null
        }
    }

    private fun envelope(requestId: String, result: JSONObject): String {
        var bytes = result.toString().toByteArray(Charsets.UTF_8)
        if (bytes.size > MAX_JSON_BYTES) bytes = error("result_too_large").toString().toByteArray(Charsets.UTF_8)
        return JSONArray()
            .put("mobile_plugin.result")
            .put(requestId)
            .put(Base64.encodeToString(bytes, Base64.NO_WRAP))
            .toString()
    }

    private fun error(code: String): JSONObject = JSONObject().put("status", "error").put("code", code)

    private companion object {
        const val MAX_PENDING = 16
        const val MAX_JSON_BYTES = 16 * 1024
        const val MAX_BASE64_BYTES = 4 * ((MAX_JSON_BYTES + 2) / 3)
        val namePattern = Regex("[a-z][a-z0-9_]{0,63}")
        val requestIdPattern = Regex("[A-Za-z0-9_-]{1,128}")
    }
}
