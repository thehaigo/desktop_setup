package com.example.template_app

import android.annotation.SuppressLint
import android.app.AlertDialog
import android.content.ActivityNotFoundException
import android.content.Context
import android.content.Intent
import android.net.Uri
import android.os.Build
import android.os.Message
import android.system.Os
import android.util.Log
import android.webkit.ConsoleMessage
import android.webkit.JsPromptResult
import android.webkit.JsResult
import android.webkit.ValueCallback
import android.webkit.WebChromeClient
import android.webkit.WebSettings
import android.webkit.WebView
import android.webkit.WebViewClient
import android.widget.EditText
import androidx.activity.ComponentActivity
import androidx.core.content.FileProvider
import org.json.JSONArray
import org.json.JSONException
import java.net.InetAddress
import java.net.ServerSocket
import kotlin.concurrent.thread
import java.io.*
import java.util.*
import java.util.concurrent.Executors
import androidx.core.net.toUri


class Bridge(
    private val activity: ComponentActivity,
    private var webview : WebView,
    private val launchPicker: (Intent) -> Unit
) {
    private val applicationContext = activity.applicationContext
    private var filePathCallback: ValueCallback<Array<Uri>>? = null

    private val server = ServerSocket(0, 16, InetAddress.getByName("127.0.0.1"))
    @Volatile private var lastURL = String()
    private val recovery = LiveViewRecovery(activity)
    private val assets = applicationContext.assets.list("") ?: emptyArray()
    private val pluginResultWriter = Executors.newSingleThreadExecutor()


    init {
        Os.setenv("ELIXIR_DESKTOP_OS", "android", false)
        Os.setenv("BRIDGE_PORT", server.localPort.toString(), false)
        Os.setenv("MOBILE_PLUGIN_TOKEN", MobilePluginSession.token, true)
        // not really the home directory, but persistent between app upgrades
        Os.setenv("HOME", applicationContext.filesDir.absolutePath, false)

        setWebView(webview)

        thread(start = true) {
            try {
                while (!server.isClosed) {
                    val socket = server.accept()
                    socket.tcpNoDelay = true
                    Log.d("Bridge", "Client connected: ${socket.inetAddress.hostAddress}")
                    thread {
                        try {
                            socket.use {
                                val reader = DataInputStream(BufferedInputStream(it.getInputStream()))
                                val writer = DataOutputStream(it.getOutputStream())
                                handle(reader, writer)
                            }
                        } catch (_: IOException) {
                            Log.d("Bridge", "Client disconnected")
                        } catch (_: JSONException) {
                            Log.d("Bridge", "Invalid client frame")
                        }
                    }
                }
            } catch (e: java.net.SocketException) {
                Log.d("Bridge", "Server socket closed: ${e.message}")
            }
        }

        // The possible values are armeabi, armeabi-v7a, arm64-v8a, x86, x86_64, mips, mips64.
        var prefix = ""
        for (abi in Build.SUPPORTED_ABIS) {
            when (abi) {
                "arm64-v8a", "armeabi-v7a", "x86_64" -> {
                    prefix = abi
                    break
                }
                "armeabi" -> {
                    prefix = "armeabi-v7a"
                    break
                }
                else -> continue
            }
        }

        if (prefix == "") {
            throw Exception("Could not find any supported ABI")
        }

        val runtime = "desktop-runtime-$prefix"

        thread(start = true) {
            val packageInfo = applicationContext.packageManager
                .getPackageInfo(applicationContext.packageName, 0)

            val nativeDir = packageInfo.applicationInfo?.nativeLibraryDir
            val lastUpdateTime = (packageInfo.lastUpdateTime / 1000).toString()

            val releaseDir = applicationContext.filesDir.absolutePath + "/app"
            val doneFile = File("$releaseDir/done")

            // Delete old build if new is installed
            if (doneFile.exists() && doneFile.readText() != lastUpdateTime) {
                File(releaseDir).deleteRecursively()
            }

            // Cleaning deprecated build-xxx folders
            applicationContext.filesDir.list()
                ?.filter { it.startsWith("build-") }
                ?.forEach { File(applicationContext.filesDir, it).deleteRecursively() }

            val binDir = "$releaseDir/bin"

            Os.setenv("UPDATE_DIR", "$releaseDir/update/", false)
            Os.setenv("BINDIR", binDir, false)
            if (nativeDir != null) {
                val beamLibrary = "$nativeDir/liberlang.so"
                Os.setenv("LIBERLANG", beamLibrary, false)
                Os.setenv("RUSTLER_BEAM_LIBRARY_PATH", beamLibrary, false)
            }

            if (!doneFile.exists()) {
                File(binDir).mkdirs()
                if (unpackAsset(releaseDir, "app") && unpackAsset(releaseDir, runtime)) {
                    File("$releaseDir/lib").list()
                        ?.forEach { lib ->
                            val parts = lib.split("-")
                            val name = parts[0]
                            val nif = "desktop-nif-$prefix-$name"
                            unpackAsset("$releaseDir/lib/$lib/priv", nif)
                        }

                    doneFile.writeText(lastUpdateTime)
                }
            }

            if (!doneFile.exists()) {
                Log.e("ERROR", "Failed to extract runtime")
                throw Exception("Failed to extract runtime")
            }

            // Creating symlinks for binaries
            // Re-creating even on relaunch because we can't
            // be sure of the native libs directory
            // https://github.com/JeromeDeBretagne/erlanglauncher/issues/2
            if (nativeDir != null) {
                File(nativeDir).list()
                    ?.filter { it.startsWith("lib__") }
                    ?.forEach { file ->
                        var name = File(file).name
                        name = name.substring(5, name.length - 3)
                        File("$binDir/$name").delete()
                        Os.symlink("$nativeDir/$file", "$binDir/$name")
                    }
            }

            var logdir = applicationContext.getExternalFilesDir("")?.path
            if (logdir == null) {
                logdir = applicationContext.filesDir.absolutePath
            }
            Os.setenv("LOG_DIR", logdir!!, true)
            Log.d("ERLANG", "Starting beam...")
            val runtimeConfig = applicationContext.assets.open("desktop_runtime.conf").use { input ->
                val output = ByteArrayOutputStream()
                val buffer = ByteArray(1024)
                while (true) {
                    val count = input.read(buffer)
                    if (count < 0) break
                    if (output.size() + count > 4096) {
                        throw IllegalStateException("desktop_runtime.conf exceeds 4096 bytes")
                    }
                    output.write(buffer, 0, count)
                }
                output.toByteArray().toString(Charsets.UTF_8)
            }
            val ret = startErlang(releaseDir, logdir, runtimeConfig)
            Log.d("ERLANG", ret)
            if (ret != "ok") {
                if (ret.startsWith("runtime_config_error:")) {
                    Log.e("BridgeLifecycle", "event=runtime_config_rejected")
                }
                throw Exception(ret)
            }
        }
    }


    private fun unpackAsset(releaseDir: String, assetName: String): Boolean {
        if (assets.contains("$assetName.zip")) {
            val input = BufferedInputStream(applicationContext.assets.open("$assetName.zip"))
            return unpackZip(releaseDir, input)
        }
        return false
    }

    private fun unpackZip(releaseDir: String, inputStream: InputStream): Boolean {
        return SafeZipExtractor.extract(File(releaseDir), inputStream)
    }

    @SuppressLint("SetJavaScriptEnabled")
    fun setWebView(_webview: WebView) {
        if (webview !== _webview) recovery.detach(webview, lastURL)
        webview = _webview

        val settings = webview.settings
        settings.setSupportMultipleWindows(true)
        settings.javaScriptEnabled = true
        settings.domStorageEnabled = true
        settings.allowFileAccess = true
        settings.allowContentAccess = true
        settings.layoutAlgorithm = WebSettings.LayoutAlgorithm.NORMAL
        settings.useWideViewPort = true

        if (lastURL.isNotBlank()) {
            webview.post { webview.loadUrl(lastURL) }
        }

        webview.webChromeClient = object : WebChromeClient() {
            override fun onShowFileChooser(
                webView: WebView?,
                filePathCallback: ValueCallback<Array<Uri>>?,
                fileChooserParams: FileChooserParams?
            ): Boolean {
                this@Bridge.filePathCallback?.onReceiveValue(null)
                this@Bridge.filePathCallback = filePathCallback

                return try {
                    val intent = fileChooserParams?.createIntent()
                        ?: Intent(Intent.ACTION_GET_CONTENT).apply {
                            addCategory(Intent.CATEGORY_OPENABLE)
                            type = "*/*"
                            putExtra(
                                Intent.EXTRA_ALLOW_MULTIPLE,
                                fileChooserParams?.mode == FileChooserParams.MODE_OPEN_MULTIPLE
                            )
                        }
                    launchPicker(intent)
                    true
                } catch (e: ActivityNotFoundException) {
                    this@Bridge.filePathCallback?.onReceiveValue(null)
                    this@Bridge.filePathCallback = null
                    false
                }
            }
            override fun onCreateWindow(
                view: WebView?,
                isDialog: Boolean,
                isUserGesture: Boolean,
                resultMsg: Message?
            ): Boolean {
                val newWebView = WebView(applicationContext)
                view?.addView(newWebView)
                val transport = resultMsg?.obj as WebView.WebViewTransport

                transport.webView = newWebView
                resultMsg.sendToTarget()

                newWebView.webViewClient = object : WebViewClient() {
                    @Deprecated("Deprecated in Java")
                    override fun shouldOverrideUrlLoading(view: WebView, url: String): Boolean {
                        val intent = Intent(Intent.ACTION_VIEW, url.toUri())
                        intent.addFlags(Intent.FLAG_ACTIVITY_NEW_TASK)
                        applicationContext.startActivity(intent)
                        return true
                    }
                }
                return true
            }

            override fun onJsAlert(
                view: WebView?, url: String?, message: String?, result: JsResult?
            ): Boolean {
                AlertDialog.Builder(activity)
                    .setMessage(message)
                    .setPositiveButton("OK") { _, _ -> result?.confirm() }
                    .setOnCancelListener { result?.cancel() }
                    .show()
                return true
            }

            override fun onJsConfirm(
                view: WebView?, url: String?, message: String?, result: JsResult?
            ): Boolean {
                AlertDialog.Builder(activity)
                    .setMessage(message)
                    .setPositiveButton("OK") { _, _ -> result?.confirm() }
                    .setNegativeButton("Cancel") { _, _ -> result?.cancel() }
                    .setOnCancelListener { result?.cancel() }
                    .show()
                return true
            }

            override fun onJsPrompt(
                view: WebView?, url: String?, message: String?,
                defaultValue: String?, result: JsPromptResult?
            ): Boolean {
                val input = EditText(activity).apply { setText(defaultValue) }
                AlertDialog.Builder(activity)
                    .setMessage(message)
                    .setView(input)
                    .setPositiveButton("OK") { _, _ -> result?.confirm(input.text.toString()) }
                    .setNegativeButton("Cancel") { _, _ -> result?.cancel() }
                    .setOnCancelListener { result?.cancel() }
                    .show()
                return true
            }

            override fun onConsoleMessage(consoleMessage: ConsoleMessage?): Boolean {
                consoleMessage?.let {
                    val level = when (it.messageLevel()) {
                        ConsoleMessage.MessageLevel.ERROR -> "ERROR"
                        ConsoleMessage.MessageLevel.WARNING -> "WARN"
                        ConsoleMessage.MessageLevel.DEBUG -> "DEBUG"
                        else -> "LOG"
                    }
                    Log.d("JS", "[$level] ${it.message()} (${it.sourceId()}:${it.lineNumber()})")
                }
                return true
            }
        }
    }


    fun getLocalPort(): Int {
        return server.localPort
    }

    fun suspendWebSocket() = recovery.suspend(webview, lastURL)

    fun reconnectWebSocket() = recovery.resume(webview, lastURL)

    fun onMainFrameNavigation(view: WebView) {
        if (view === webview) recovery.detach(view, lastURL)
    }

    private fun handle(reader : DataInputStream, writer : DataOutputStream) {
        val plugins = MobilePluginConnection(
            activity,
            { ref, json -> writeFrame(writer, ref, json.toByteArray(Charsets.UTF_8)) },
            pluginResultWriter
        )
        try {
            handleFrames(reader, writer, plugins)
        } finally {
            plugins.close()
        }
    }

    private fun handleFrames(
        reader: DataInputStream,
        writer: DataOutputStream,
        plugins: MobilePluginConnection
    ) {
        while (true) {
            val length = reader.readInt()
            if (length !in Long.SIZE_BYTES..MAX_BRIDGE_FRAME_BYTES) return
            val ref = reader.readLong()
            val data = ByteArray(length - Long.SIZE_BYTES)
            reader.readFully(data)

            val json = JSONArray(String(data, Charsets.UTF_8))
            if (json.opt(0) == ":mobile_plugin") {
                plugins.handle(ref, json)
                continue
            }
            val method = json.getString(1)
            val args = json.getJSONArray(2)

            if (method == ":loadURL") {
                lastURL = args.getString(1)
                webview.post { webview.loadUrl(lastURL) }

            }
            if (method == ":launchDefaultBrowser") {
                val uri = args.getString(0).toUri()
                if (uri.scheme == "http") {
                    val browserIntent = Intent(Intent.ACTION_VIEW, uri)
                    applicationContext.startActivity(browserIntent)
                } else if (uri.scheme == "file") {
                    openFile(uri.path)
                }
            }

            val response = when (method) {
                ":getOsDescription" -> {
                    val info = "Android ${Build.DEVICE} ${Build.BRAND} ${Build.VERSION.BASE_OS} ${
                        Build.SUPPORTED_ABIS.joinToString(",")
                    }"
                    stringToList(info).toByteArray()
                }
                ":getCanonicalName" -> {
                    val primaryLocale = getCurrentLocale(applicationContext)
                    val locale = "${primaryLocale.language}_${primaryLocale.country}"
                    stringToList(locale).toByteArray()

                }
                else -> {
                    "use_mock".toByteArray()
                }
            }
            writeFrame(writer, ref, response)
        }
    }

    private fun writeFrame(writer: DataOutputStream, ref: Long, payload: ByteArray) {
        synchronized(writer) {
            writer.writeInt(Long.SIZE_BYTES + payload.size)
            writer.writeLong(ref)
            writer.write(payload)
        }
    }

    fun onFilePickerResult(resultCode: Int, data: Intent?) {
        val uris = WebChromeClient.FileChooserParams.parseResult(resultCode, data)
        filePathCallback?.onReceiveValue(uris)
        filePathCallback = null
    }

    fun dispose() {
        recovery.dispose(webview, lastURL)
        filePathCallback?.onReceiveValue(null)
        filePathCallback = null
        pluginResultWriter.shutdownNow()
        try {
            server.close()
        } catch (e: Exception) {
            Log.d("Bridge", "Error closing server socket: ${e.message}")
        }
    }


    private fun getCurrentLocale(context: Context): Locale {
        return if (Build.VERSION.SDK_INT >= Build.VERSION_CODES.N) {
            context.resources.configuration.locales[0]
        } else {
            context.resources.configuration.locale
        }
    }

    private fun openFile(filename: String?) {
        // Get URI and MIME type of file
        val file = File(filename)
        val uri =
            FileProvider.getUriForFile(applicationContext, applicationContext.packageName + ".fileprovider", File(filename))

        val mime: String? = if (file.isDirectory) {
            "resource/folder"
        } else {
            applicationContext.contentResolver.getType(uri)
        }

        // Open file with user selected app
        var intent = Intent()
        intent.action = Intent.ACTION_VIEW
        intent.setDataAndType(uri, mime)
        intent.addFlags(Intent.FLAG_GRANT_READ_URI_PERMISSION)
        intent.addFlags(Intent.FLAG_GRANT_WRITE_URI_PERMISSION)
        intent = Intent.createChooser(intent, "")
        intent.addFlags(Intent.FLAG_ACTIVITY_NEW_TASK)
        try {
            applicationContext.startActivity(intent)
        } catch (e : ActivityNotFoundException) {
            Log.d("Exception", e.toString())
        }
    }

    private fun stringToList(str : String): String {
        val numbers = str.toByteArray().map { it.toInt().toString() }
        return "[${numbers.joinToString(",")}]"
    }

    /**
     * A native method that is implemented by the 'native-lib' native library,
     * which is packaged with this application.
     */
    private external fun startErlang(releaseDir: String, logdir: String, runtimeConfig: String): String

    companion object {
        private const val MAX_BRIDGE_FRAME_BYTES = 8 * 1024 * 1024
        // Used to load the 'app' library on application startup.
        init {
            System.loadLibrary("app")
        }
    }
}
