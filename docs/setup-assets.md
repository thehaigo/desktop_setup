# Runtime distribution during developer setup

The Hex package contains Mix tasks and native project templates, not OTP or
database binaries. `mix mobile.new` only generates the two native scaffolds.
Prepare the runtime before opening Xcode or syncing Gradle:

```sh
mix mobile.setup.ios --runtime-catalog /path/to/.mobile-runtime-catalog.json
mix mobile.setup.android --runtime-catalog /path/to/.mobile-runtime-catalog.json
```

A checked-in `.mobile-runtime-catalog.json` in the app root makes the flag
optional. You can also set `MOBILE_RUNTIME_CATALOG` to an explicit local path.
For a local bundle or offline CI, add `--runtime-source /path/to/runtime-assets`
to read the content-addressed files from that directory instead of HTTPS.
Without this flag, previously cached files still work offline if their size
and checksum match. Setup does not download executable code on the phone.

The generated app's database profile (`none`, `sqlite`, or `turso`) selects
the appropriate runtime manifest for the target OS. For existing apps
without a profile marker, setup examines the release's configured repos.
To change a generated app's choice, update the adapter/dependencies and
the profile marker together. The release package must contain the selected
profile. Setup fails on missing assets, different OTP/Elixir versions, or
checksum mismatches; it does not silently fall back when a catalog is supplied.
A catalog does not rewrite an existing generated iOS Xcode project; follow the
[existing-project switch procedure](ios-split-runtime.md) for that case.

- `none` uses OTP/OpenSSL but no database NIF.
- `sqlite` adds Exqlite. On iOS it statically links a separate framework and
  the matching NIF registry. On Android the DB-free OTP core loads the
  selected ABI's Exqlite NIF packaged in the APK.
- `turso` uses its own manifest and compatible native assets, when supplied.
  An absent profile is an error, not treated as `none`.

## Exporting a release catalog

From the tool checkout, take source manifests from your verified builds:

```sh
mix mobile.runtime.catalog \
  --base-url https://example.org/mobile-runtime/28.5.0.9 \
  --output ./runtime-assets \
  --ios-none /path/to/ios-none/ios-runtime.manifest \
  --ios-sqlite /path/to/ios-sqlite/ios-runtime.manifest \
  --android-none /path/to/android-runtime-none.manifest \
  --android-sqlite /path/to/android-runtime.manifest
```

The command does **not** upload. It exports one file per distinct SHA-256
under a `sha256-<digest>` filename and creates the JSON catalog. Only publish
those verified files at the listed HTTPS base URL, or use the directory
locally with `--runtime-source`. The exporter refuses different core bytes
for `none` and `sqlite` on the same platform. For Android use the split
producer's dynamic Exqlite output, not an old statically linked runtime.
The normal platform validators also enforce the profile and ABI when staging.
Do not ship your application's database files or generated `app.zip` in these
artifacts. No production catalog URL is bundled until its assets are published.

## Legacy source-checkout asset override

Use a project-owned JSON manifest to fetch large, prebuilt **native runtimes** on
the development machine. Do not put the app's compiled Elixir release
(`app.zip`) in the manifest: it is produced locally by the project's existing
`run_mix` script. This download flow does not run on a phone or tablet and
does not affect store uploads.

In a Phoenix app that uses this library, put the approved URLs, exact sizes in
bytes, and lowercase SHA-256 values in a manifest, then choose the target:

```sh
mix mobile.setup.ios --scaffold-only --assets-manifest desktop-assets.json
mix mobile.setup.ios --assets-manifest desktop-assets.json
mix mobile.setup.android --assets-manifest desktop-assets.json
```

Each command selects only entries for its platform; a requested platform with
no entries is an error. This is a legacy alternative to the runtime catalog, not an upgrade path for
a catalog-managed native project. iOS `--scaffold-only` only uses verified
cached legacy assets and does not install tools or fetch Carthage dependencies. An existing
project can use the same options to fill missing assets without regenerating
the native scaffold; an existing mobile_setup-owned iOS scaffold may still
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
  `_build/mobile_setup/setup-assets`. A second setup works from that cache
  if its bytes still verify. Partial/incorrect downloads are not promoted.
  A symlink or an existing file with different bytes at a destination causes
  an error, not an overwrite. Back up or remove obsolete assets explicitly
  before retrying, and avoid editing the same native tree concurrently.
- For Turso, continue using the separate manifest-verified runtime workflow
  (`mobile.runtime.stage` on Android and the staged XCFramework on iOS);
  the optional downloader does not replace that profile validation.

Legacy runtimes remain available in the source checkout for existing workflows.
They are excluded from Hex. Existing apps (including Nanatech) are not migrated
automatically.
