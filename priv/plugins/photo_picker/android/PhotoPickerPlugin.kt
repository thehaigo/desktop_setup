package com.example.template_app

import android.content.Context
import android.net.Uri
import android.os.Handler
import android.os.Looper
import androidx.activity.ComponentActivity
import androidx.activity.result.ActivityResultLauncher
import androidx.activity.result.PickVisualMediaRequest
import androidx.activity.result.contract.ActivityResultContracts.PickVisualMedia
import androidx.lifecycle.Lifecycle
import androidx.lifecycle.LifecycleEventObserver
import org.json.JSONObject
import java.io.File
import java.io.FileNotFoundException
import java.io.IOException
import java.util.UUID
import kotlin.concurrent.thread

/** Picks one image with Android's system UI, without library-wide permissions. */
class PhotoPickerPlugin : MobilePlugin {
    private val mainThread = Handler(Looper.getMainLooper())
    private var activeRequest: Any? = null

    override fun invoke(
        activity: ComponentActivity,
        action: String,
        input: JSONObject,
        completion: (JSONObject) -> Unit
    ) {
        if (action != "pick") return completion(error("unsupported"))
        if (input.length() != 0) return completion(error("invalid_request"))
        if (activeRequest != null) return completion(error("busy"))

        val request = Any()
        activeRequest = request
        val context = activity.applicationContext
        var launcher: ActivityResultLauncher<PickVisualMediaRequest>? = null
        var observer: LifecycleEventObserver? = null

        fun finish(result: JSONObject) {
            if (activeRequest !== request) return
            activeRequest = null
            launcher?.unregister()
            observer?.let { activity.lifecycle.removeObserver(it) }
            completion(result)
        }

        observer = LifecycleEventObserver { _, event ->
            if (event == Lifecycle.Event.ON_DESTROY) finish(error("cancelled"))
        }
        activity.lifecycle.addObserver(observer)

        try {
            launcher = activity.activityResultRegistry.register(
                "mobile-photo-picker-${UUID.randomUUID()}", PickVisualMedia()
            ) { uri ->
                // Unregister after the result registry finishes dispatching this result.
                mainThread.post {
                    if (activeRequest !== request) return@post
                    if (uri == null) {
                        finish(error("cancelled"))
                    } else {
                        launcher?.unregister()
                        launcher = null
                        thread(name = "mobile-photo-copy") {
                            val (file, result) = copyPhoto(context, uri)
                            mainThread.post {
                                if (activeRequest === request) finish(result) else file?.delete()
                            }
                        }
                    }
                }
            }
            launcher?.launch(PickVisualMediaRequest(PickVisualMedia.ImageOnly))
        } catch (_: Exception) {
            finish(error("unavailable"))
        }
    }

    private fun copyPhoto(context: Context, uri: Uri): Pair<File?, JSONObject> {
        if (uri.scheme != "content") return null to error("unsupported_media")
        var file: File? = null
        var copied = false
        try {
            val resolver = context.contentResolver
            val mimeType = resolver.getType(uri)?.lowercase()
            val extension = MIME_TYPES[mimeType] ?: return null to error("unsupported_media")
            val directory = File(context.cacheDir, "mobile-plugin-photos")
            if (!directory.isDirectory && !directory.mkdirs() && !directory.isDirectory) {
                return null to error("io_error")
            }
            val destination = File.createTempFile("pick-", ".$extension", directory)
            file = destination
            val source = resolver.openInputStream(uri) ?: throw FileNotFoundException()
            source.use { stream ->
                destination.outputStream().buffered().use { output ->
                    var total = 0
                    val buffer = ByteArray(64 * 1024)
                    while (true) {
                        val count = stream.read(buffer)
                        if (count < 0) break
                        total += count
                        if (total > MAX_PHOTO_BYTES) return null to error("file_too_large")
                        output.write(buffer, 0, count)
                    }
                    if (total == 0) return null to error("unsupported_media")
                }
            }
            val result = JSONObject().put("status", "ok").put(
                "value", JSONObject().put("path", destination.absolutePath).put("mime_type", mimeType)
            )
            copied = true
            return destination to result
        } catch (_: IOException) {
            return null to error("io_error")
        } catch (_: SecurityException) {
            return null to error("permission_denied")
        } catch (_: IllegalArgumentException) {
            return null to error("unsupported_media")
        } finally {
            if (!copied) file?.delete()
        }
    }

    private fun error(code: String): JSONObject = JSONObject().put("status", "error").put("code", code)

    private companion object {
        const val MAX_PHOTO_BYTES = 25 * 1024 * 1024
        val MIME_TYPES = mapOf(
            "image/jpeg" to "jpg", "image/png" to "png", "image/webp" to "webp", "image/gif" to "gif",
            "image/heic" to "heic", "image/heif" to "heif", "image/avif" to "avif", "image/bmp" to "bmp",
            "image/tiff" to "tiff"
        )
    }
}
