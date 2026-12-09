# Optional runtime downloads during developer setup

Use a project-owned JSON manifest to fetch large, prebuilt **native runtimes** on
the development machine. Do not put the app's compiled Elixir release
(`app.zip`) in the manifest: it is produced locally by the project's existing
`run_mix` script. This download flow does not run on a phone or tablet and
does not affect store uploads.

In a Phoenix app that uses this library, put the approved URLs, exact sizes in
bytes, and lowercase SHA-256 values in a manifest, then choose the target:

```sh
mix desktop.setup.ios --scaffold-only --assets-manifest desktop-assets.json
mix desktop.setup.ios --assets-manifest desktop-assets.json
mix desktop.setup.android --assets-manifest desktop-assets.json
```

Each command selects only entries for its platform; a requested platform with
no entries is an error. Without `--assets-manifest`, scaffolding does not use
the downloader. iOS `--scaffold-only` with a manifest can still fetch those
assets, but does not install tools or fetch Carthage dependencies. An existing
project can use the same options to fill missing assets without regenerating
the native scaffold; an existing desktop_setup-owned iOS scaffold may still
resume Xcode generation when `--scaffold-only` is not given.

Manifest example (placeholder URL, digest and size; replace all three with
values for the actual asset):

```json
{
  "format": 1,
  "version": "runtime-28.3.1",
  "assets": [
    {
      "platform": "android",
      "path": "app/src/main/assets/arm64-v8a-runtime.zip",
      "url": "https://assets.example.com/runtime-28.3.1/arm64-v8a-runtime.zip",
      "sha256": "0123456789abcdef0123456789abcdef0123456789abcdef0123456789abcdef",
      "size": 4220878
    }
  ]
}
```

- Select a known, mutually compatible set of runtime files for each target.
  Hash validation establishes the pinned bytes, not OTP, ABI, or NIF
  compatibility. On a fresh scaffold, unspecified files still use the
  template defaults.
- Allowed iOS paths, relative to `native/ios`: `liberlang.xcframework/Info.plist`
  and the standard device or Simulator static library inside that framework
  (`ios-arm64/liberlang.a`, legacy `ios-arm64_armv7/34-liberlang.a`,
  `ios-arm64_x86_64-simulator/2-liberlang.a`).
- Allowed Android paths, relative to `native/android`:
  `erlang-libs/<abi>/liberlang.a`,
  `app/src/main/jniLibs/<abi>/liberlang.so` and
  `app/src/main/assets/<abi>-runtime.zip`, for `arm64-v8a`, `armeabi-v7a`,
  and `x86_64`. Archive files are copied as bytes, not extracted by this task.
- Fetches require curl 8.4 or newer, standard HTTPS certificate verification,
  and exact sizes (up to 256 MiB per resource). Manifests must not include
  credentials or query strings, and redirects must remain HTTPS. Use only
  reviewed manifests from trusted project sources.
- Verified files are cached by SHA-256 in
  `_build/desktop_setup/setup-assets`. A second setup works from that cache
  if its bytes still verify. Partial/incorrect downloads are not promoted.
  A symlink or an existing file with different bytes at a destination causes
  an error, not an overwrite. Back up or remove obsolete assets explicitly
  before retrying, and avoid editing the same native tree concurrently.
- For Turso, continue using the separate manifest-verified runtime workflow
  (`desktop.runtime.stage` on Android and the staged XCFramework on iOS);
  the optional downloader does not replace that profile validation.

The repository still contains the legacy bundled runtimes. A maintainer must
publish the matching files to an approved HTTPS location, pin their hashes,
and prove that a new checkout can set up and build before removing the old
copies. Existing apps (including Nanatech) are not migrated automatically.
