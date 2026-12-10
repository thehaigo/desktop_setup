# Native plugins

Generate an iOS and/or Android project with a plugin-ready version of
`mobile_setup`. From the Phoenix app directory run:

```sh
mix mobile.plugin install photo_picker
```

This installs Swift and/or Kotlin according to the platforms already generated.
Rebuild the native app after installing. iOS uses the Xcode synchronized source
group for plugins (Xcode 16+ and XcodeGen with `syncedFolder` support); Android
finds Kotlin sources in its app source set. The picker
is opt-in and does not require broad photo-library access. It opens the system
photo picker and copies only the selected image (up to 25 MiB) to the app's
private cache. Use the returned path from Elixir, not as a public WebView URL.
Move the file to persistent app storage if it must survive cache eviction.

For example, from a LiveView use the click to start native work and handle
the result in the same process:

```elixir
def handle_event("pick_photo", _params, socket) do
  case MobileNative.request("photo_picker", "pick") do
    {:ok, id} -> {:noreply, assign(socket, photo_request: id)}
    {:error, reason} -> {:noreply, put_flash(socket, :error, inspect(reason))}
  end
end

def handle_info({:native_result, id, {:ok, %{"path" => path, "mime_type" => mime_type}}}, socket) do
  if socket.assigns[:photo_request] == id do
    # Process or persist the file locally; do not publish its private path.
    {:noreply, assign(socket, photo_request: nil, picked_photo: {path, mime_type})}
  else
    {:noreply, socket}
  end
end

def handle_info({:native_result, id, {:error, reason}}, socket) do
  if socket.assigns[:photo_request] == id do
    socket = assign(socket, photo_request: nil)
    {:noreply, if(reason == :cancelled, do: socket, else: put_flash(socket, :error, inspect(reason)))}
  else
    {:noreply, socket}
  end
end
```

`MobileNative` is available inside the app running on iOS or Android. Calling
from a standalone browser-connected Phoenix server does not reach a phone. Hosted
LiveViews cannot call a device's local bridge. Only call specifically authorized
plugin actions from your app code; do not pass a browser-supplied action through
unchecked. Request and response JSON are kept small; pass data such as a file
path rather than sending raw image bytes through the bridge.

## Local plugins

Run `mix mobile.plugin install ./path/to/plugin` with a source directory you trust.
The installer only copies files and generates registries; it does not fetch from a
URL or run installer scripts. Compiled native code runs with your app's
privileges, so review it before installation.

A minimal `mobile-plugin.json` looks like this:

```json
{
  "schema": 1,
  "name": "example",
  "version": "0.1.0",
  "actions": ["run"],
  "ios": {"entry": "ExamplePlugin", "sources": ["ExamplePlugin.swift"]},
  "android": {"entry": "ExamplePlugin", "sources": ["ExamplePlugin.kt"]}
}
```

Include only the platforms the plugin supports. Put Swift files in `ios/` and
Kotlin files in `android/`. Use a parameterless native entry type implementing
`MobilePlugin`. Swift implements `invoke(_:input:completion:)`; Kotlin implements
`invoke(activity, action, input, completion)` and declares the template package
`com.example.template_app`, which installation replaces with the app package.
Both entry points run on the UI thread. Call completion once with a JSON
object containing `{"status":"ok","value":...}` or
`{"status":"error","code":"..."}`. Move expensive work away from the UI thread.
See the bundled `priv/plugins/photo_picker` for a working example.

Check in `.mobile-plugins.json`, the generated registries, copied sources, and
`lib/mobile_native.ex` together. Re-installing identical sources is safe. This
version does not change entitlements, manifest permissions, Gradle dependencies
or Swift packages; add them to the application explicitly when required.
Older native directories are not overwritten: incorporate the updated native
scaffold into your project before installing.
