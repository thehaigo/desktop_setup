# DesktopSetup

Setup library for [ElixirDesktop](https://github.com/elixir-desktop/desktop) — build native iOS and Android apps from your Phoenix application.

## Requirements

- **Erlang/OTP 28** and **Elixir 1.19** (managed via [mise](https://mise.jdx.dev/))
- **macOS** for iOS builds; macOS or Linux for Android builds

### Common

```bash
mise install erlang@28.3.1
mise install elixir@1.19.5-otp-28
```

### iOS

```bash
brew install carthage xcodegen
```

- Xcode 16+ (iOS 17.4+ deployment target)

### Android

- Android Studio with SDK 36, NDK, and CMake 3.22.1
- Java 17

## Installation

Add `desktop_setup` to your list of dependencies in `mix.exs`:

```elixir
def deps do
  [
    {:desktop_setup, github: "thehaigo/desktop_setup", only: :dev, env: :dev}
  ]
end
```

## Usage

### Create a new ElixirDesktop app

The DesktopNew Mix archive lets you use `mix desktop.new` outside an existing
Mix project. The published installation command will be
`mix archive.install hex desktop_new`; until then, use the local build
instructions in `../desktop_new/README.md` when the projects are checked out
side by side.

You can also run the generator from an existing Mix project where `desktop_setup`
is available and the local `phx_new` archive is installed:

```bash
mix desktop.new sample_app
mix desktop.new sample_app --os android --database none
mix desktop.new sample_app --database none --no-mailer --no-dashboard
mix desktop.new sample_app --desktop-setup-path /path/to/desktop_setup
```

The defaults are both native scaffolds and SQLite. Choose `--os ios`, `--os android`, or `--os both`, and `--database sqlite`, `--database none`, or the iOS-only `--database turso` integration described below. The destination must be a new directory with a lowercase snake-case app name; existing directories are never overwritten. The wrapper rejects other Phoenix generator options and database adapters instead of silently ignoring them.

Generation uses the locally installed `phx_new` with dependency installation and version checks disabled. It applies the same conversion as `mix desktop.install`, then creates the selected native scaffolds without fetching dependencies or running native builds. After generation, enter the new directory and run `mix deps.get && mix format`.

The defaults retain Phoenix's mailer and LiveDashboard options. To omit only those optional components, pass `--no-mailer` and/or `--no-dashboard` explicitly. `desktop.new` checks the installed `phx_new` help before creating files and refuses a requested flag that this local generator does not support. These flags do not disable LiveView, HTML, esbuild, or Tailwind, so the normal web/JavaScript asset workflow remains generated.

### Turso database (local, unpublished integration)

Turso uses the official Rust Turso engine through the local `turso_ex` Ecto adapter. `turso_ex` and its prebuilt iOS archive packages are not published to Hex, so Turso generation requires an explicit local checkout path; no unavailable version pin or developer-specific absolute path is written by default. Turso scaffolding is currently iOS-only because Android does not have matching Turso NIF assets.

From the `desktop_setup` checkout, generate an iOS project with local sibling checkouts:

```bash
mix desktop.new sample_app --os ios --database turso \
  --turso-ex-path ../turso_ex --desktop-setup-path .
```

Paths may be relative or contain spaces; quote them for the shell, for example `--turso-ex-path "../local TursoEx checkout"`. The source path is resolved from the command's working directory, then written to the generated dependencies as a relative path from the app. The generator and installer validate the local checkout and its device/Simulator archive checksums before editing the app.

`--turso-ex-path` is resolved from the directory where the command runs. The generated `mix.exs` records relative local path dependencies for `turso_ex`, `turso_ex_ios_device`, and `turso_ex_ios_simulator`, and removes the Phoenix generator's unused SQLite adapter dependency. It does not run `mix deps.get`, create credentials, or connect to Turso Cloud. For an existing Ecto Phoenix project, run `mix desktop.install --database turso --turso-ex-path PATH`; an existing Ecto Repo is required. Without `--database`, `desktop.install` continues to infer the configured adapter.

The Turso Repo stores its local database at `Desktop.OS.home()/.config/<app>/database.db` and runs standard Ecto migrations during non-test application startup. Switching an existing app from SQLite changes its configured DB path; it does not copy, migrate, or delete the old SQLite database. Keep and back up that file separately if you need its data. Do not run `mix desktop.migrations.convert` for Turso; that task is for the SQLite adapter conversion path. Sync is disabled by default. A local-only Turso database cannot be promoted to sync later; configure the Repo's `remote_url` before its first open if this database is intended to sync, then pass a short-lived token from your own authentication flow to `<AppNamespace>.sync_after_auth(token)`. For example, in `config/runtime.exs`:

```elixir
config :sample_app, SampleApp.Repo,
  remote_url: System.fetch_env!("TURSO_REMOTE_URL"),
  auth_token: nil
```

The URL only enables the sync pool; the app calls `sync_after_auth/1` only when your own authentication flow supplies a token. This integration does not create tokens, sign users in, or provision a cloud database.

When applying `mix desktop.install --database turso` to an already installed SQLite app, the installer updates only a recognized, unchanged generated SQLite application module. If it detects custom edits in that module or an unknown runtime profile, it stops before changing project files and explains what must be reviewed manually. It never treats a `Desktop.OS.home()` string alone as proof that the Turso setup is complete.

The generated iOS scaffold omits the template `liberlang.xcframework`, which does not contain Turso's static NIF. The `runtimes` checkout reads `.desktop-runtime-profile` from the generated app when `RUNTIMES_APP_ROOT` is set; `database=turso` selects `nifs=turso_ex`. Fetch the app's local path dependencies first, then build the runtime from the `runtimes` checkout:

```bash
APP="/path/to/sample_app"
RUNTIMES="/path/to/runtimes"
(cd "$APP" && mix deps.get)
(cd "$RUNTIMES" && RUNTIMES_APP_ROOT="$APP" mix package.ios.runtime)
```

Stage both runtime outputs into the generated scaffold (the first check prevents replacing an existing runtime):

```bash
test ! -e "$APP/native/ios/liberlang.xcframework"
cp -R "$RUNTIMES/_build/liberlang.xcframework" "$APP/native/ios/"
cp "$RUNTIMES/_build/ios-runtime.manifest" "$APP/native/ios/"
(
  cd "$APP/native/ios"
  find liberlang.xcframework -type f -print | LC_ALL=C sort |
    while IFS= read -r file; do shasum -a 256 "$file"; done > SHA256SUMS
  shasum -a 256 ios-runtime.manifest >> SHA256SUMS
)
(cd "$APP" && mix desktop.setup.ios)
```

`mix desktop.setup.ios` validates the runtime manifest, checksums, Turso NIF profile, and both iOS arm64 slices before invoking XcodeGen. The template's `project.yml` declares `liberlang.xcframework` as a framework dependency, so XcodeGen resolves the staged framework at `native/ios/liberlang.xcframework`; after generation, inspect the resulting project reference with:

```bash
grep -n "liberlang.xcframework" "$APP"/native/ios/*.xcodeproj/project.pbxproj
```

These checks establish that the profile and Xcode project reference the staged Turso-enabled runtime. They do not establish that Xcode linked or ran it; run an Xcode build on a Mac to verify linkage for the selected destination. The prebuilt archives cover iOS arm64 device and arm64 Simulator; consumers of those packaged targets do not need Rust or Cargo. Physical-device execution is not claimed here. Android Turso packaging is unsupported; `desktop.new` rejects `--database turso` unless `--os ios` is selected, and `mix desktop.setup.android` reports the limitation.

`desktop.new` writes the selected database and native NIF profile to `.desktop-runtime-profile` in the generated project. `--database none` omits Ecto and SQLite dependencies and selects `nifs=none`; SQLite selects `nifs=exqlite`. The separate `runtimes` checkout reads this handoff when you point `RUNTIMES_APP_ROOT` at the app. For example, from `runtimes`, run `RUNTIMES_APP_ROOT=/path/to/sample_app mix package.android.runtime --target arm64`. `RUNTIMES_NIFS` explicitly overrides the recorded NIF selection. The runtime task rejects `none` when the app's `mix.exs` or `mix.lock` declares `ecto_sqlite3` or `exqlite`; this check happens before packaging. The profile keeps OTP's built-in crypto and ASN.1 NIFs. Inspect the resulting runtime package before replacing native template libraries. This profile changes package contents; it does not claim startup, memory, or power improvements.

To use a manifest-verified Android runtime in a generated app, build the matching profile in `runtimes`, then stage its artifacts from that checkout:

```bash
mix desktop.runtime.stage \
  --manifest /path/to/runtimes/_build/android-runtime.manifest \
  --source-root /path/to/runtimes/_build \
  --abis arm64-v8a
mix desktop.runtime.preflight
mix desktop.build --os android
```

The stage is immutable and selected through a local receipt. `--abis` must match the ABI set packaged for that manifest; use a separate runtime output when changing profile or target set. `desktop.runtime.preflight` verifies the stage and, during `run_mix`, the generated release identity before accepting `app.zip`. Android consumes the staged ERTS and optional Exqlite NIF ZIPs alongside the matching static runtime archive. Unit/fake verification and the remaining package comparison are recorded in [runtime profile analysis](docs/runtime-profile-analysis.md).

By default, the generated app declares `desktop_setup` as a GitHub development dependency on public `main`. The current changes in this checkout are unpublished, so that default does not provide them until they are published. To use this local checkout now, pass `--desktop-setup-path PATH`; the path is resolved from the directory where `mix desktop.new` runs and must contain a valid `mix.exs` declaring `app: :desktop_setup`. For example, use `mix desktop.new sample_app --desktop-setup-path /path/to/desktop_setup`. The explicitly selected path is written relative to the generated app where the paths share a filesystem root. No local path dependency is added implicitly.

For iOS, `desktop.new` leaves a marked XcodeGen scaffold. After `mix deps.get` and installing XcodeGen and Carthage, run `mix desktop.setup.ios` to generate the Xcode project and fetch its Carthage dependencies. Existing or modified iOS project specs without a valid scaffold marker are left untouched.

### 1. Install ElixirDesktop into your Phoenix app

```bash
mix desktop.install
```

This modifies your Phoenix app's config, endpoint, application module, and `mix.exs` for ElixirDesktop compatibility. The task is idempotent — safe to run multiple times.

### 2. iOS Setup

```bash
mix desktop.setup.ios
cd native/ios
open YourAppName.xcodeproj
```

Build and run from Xcode. If you encounter build errors, try running the build script manually:

```bash
cd native/ios
./run_mix
```

### 3. Android Setup

```bash
mix desktop.setup.android
```

Open `native/android` in Android Studio and build. If you encounter build errors:

```bash
cd native/android
./app/run_mix
```

To fetch pinned native runtime files instead of copying them by hand, see
[runtime downloads during developer setup](docs/setup-assets.md).

### Startup runtime tuning (iOS and Android)

Newly generated native projects include `desktop_runtime.conf` in the app bundle/APK. Leave its example keys commented to keep the existing native `erl_start` arguments unchanged. The initial allowlist accepts `normal_schedulers` and `dirty_cpu_schedulers` (1–16), plus `normal_busywait` and `dirty_cpu_busywait` (`none`, `very_short`, `short`, `medium`, `long`, or `very_long`). The native launcher validates the complete file before calling `erl_start`; unknown keys, duplicate keys, unsupported values, files over 4 KiB, and lines over 256 bytes stop startup with a configuration error. The launchers call OTP's C `erl_start` entry point directly and insert the native option form before the existing `--` boundary. These settings do not alter `runtime.exs`, Phoenix configuration, or the packaged release. See the [OTP 28 emulator options reference](https://www.erlang.org/docs/28/apps/erts/erl_cmd.html) for the `erl` wrapper syntax and the [OTP 28.3.1 native startup parser](https://github.com/erlang/otp/blob/OTP-28.3.1/erts/emulator/beam/erl_init.c#L3626-L3650) for `erl_start` parsing.

`mix desktop.setup.ios` and `mix desktop.setup.android` leave an existing `native/ios` or `native/android` directory unchanged. They do not migrate a project generated before runtime config support. To adopt this feature in an existing native project, update its launcher source and shared `desktop_runtime_config.hpp`, add the matching `desktop_runtime.conf` to the iOS app resources or Android `app/src/main/assets`, and rebuild the native app. If an updated launcher cannot find its bundled config, it rejects startup before `erl_start`.

To build the Elixir release bundle through one common Mix task, choose a platform explicitly:

```bash
mix desktop.build --os ios
mix desktop.build --os android --timeout-seconds 2400
mix desktop.build --os both
```

The task delegates to the generated platform `run_mix` scripts, writes a JSON result line to stdout, and sends build output to stderr. It checks that a new `app.zip` exists before reporting success, and restores the previous bundle if the command fails. `both` runs iOS and Android sequentially. The default timeout is 1800 seconds per platform; set `--timeout-seconds` to a value from 1 to 86400 to override it. This command creates the Elixir release bundle; it does not build/install the native shell or launch a device. The existing scripts may retrieve dependencies when required.

### Local store deployment

`mix desktop.deploy` selects an explicit app, OS and environment from a local
`deploy.yml`. It can build a store binary without uploading it, or upload a
previously built binary. There is no CI integration, automatic promotion,
App Review submission, public release, or device installation in this task.
Existing `desktop.build` and `desktop.run` are unchanged.

Example `deploy.yml` (replace all IDs, URLs and paths with those configured by
your app):

```yaml
phone-ios-stg:
  app_id: com.example.phone.stg
  api_base_url: https://stg.example.com
  xcode_project: native/ios/ExamplePhone.xcodeproj
  scheme: ExamplePhoneStaging
  export_options: native/ios/StoreExportOptions.plist
phone-ios-prd:
  app_id: com.example.phone
  api_base_url: https://api.example.com
  xcode_project: native/ios/ExamplePhone.xcodeproj
  scheme: ExamplePhone
  export_options: native/ios/StoreExportOptions.plist
phone-android-stg:
  app_id: com.example.phone.stg
  api_base_url: https://stg.example.com
  gradle_task: ":app:bundleStgRelease"
  aab_path: native/android/app/build/outputs/bundle/stgRelease/app-stg-release.aab
tablet-ios-stg:
  app_id: com.example.tablet.stg
  api_base_url: https://stg.example.com
  xcode_project: native/ios/ExampleTablet.xcodeproj
  scheme: ExampleTabletStaging
  export_options: native/ios/StoreExportOptions.plist
```

Use the mapping-only format above: profile names are `APP-OS-ENV`, with
lowercase app names (underscores allowed), `ios` or `android`, and
`stg` or `prd`. Two-space indentation, full-line comments and simple
single/double-quoted strings are supported. YAML aliases, sequences,
interpolation, inline comments and unknown keys are not supported. Missing
profiles are errors and no environment is selected by default. `stg` and
`prd` for the same app/OS must use different app IDs. Keep certificates,
passwords, signing keys and any private service configuration out of this file.

**Build locally.** Use a dedicated fresh checkout or Git worktree per profile.
The CLI pins each checkout to the profile and its inputs and uses a fresh
output directory for each build. Do not build another profile manually in a
pinned checkout; create a fresh one for a different profile or changed inputs.
The marker `.desktop-deploy-profile` is local state and should not be
committed. A persistent `.desktop-deploy-lock` after interruption needs manual
cleanup only after confirming that the build has stopped. A failed build can
leave partial output; use a new directory when repeating it. Move the previous
Gradle AAB out of the native output path before retrying.

```bash
mix desktop.deploy --app phone --os ios --env stg --action build --output /tmp/phone-ios-stg-build --plan
mix desktop.deploy --app phone --os ios --env stg --action build --output /tmp/phone-ios-stg-build
```

The iOS step calls `xcodebuild archive` and exports an IPA using the selected
scheme and the project's existing signing configuration. Use a store export
plist (`method` = `app-store-connect` or legacy `app-store`); its destination
must be `export` or omitted. The CLI writes a private export-only copy so a
build cannot accidentally request an Xcode upload. Android runs the profile's
Gradle release bundle task with caching disabled and checks the new signed AAB
using locally installed `bundletool` and JDK `jarsigner`. The existing native
build phases must call `run_mix`; this task does not regenerate native projects.
Staging still needs matching bundle/package IDs, schemes/flavors, permissions
and signing setup. The CLI checks the binary ID; it does not rename a native app.

The native subprocess gets `MIX_ENV=prod`, `DESKTOP_DEPLOY_PROFILE`,
`DESKTOP_DEPLOY_APP_ID`, `DESKTOP_DEPLOY_API_BASE_URL`, and
`NANA_API_BASE_URL`. Both staging and production use `MIX_ENV=prod` for packaging.
Applications must read and validate these inputs where appropriate. New apps
should use `DESKTOP_DEPLOY_API_BASE_URL`; `NANA_API_BASE_URL` is a compatibility
alias. The
reported `configured_api_base_url` is a selected build input, not proof of the
URL actually embedded in the binary. Test that the real app connects to the
expected backend before distribution. Keep compile-time caches isolated.

**Validate and upload locally.** Copy the artifact path and SHA-256 from the
build result (or verify the source and digest independently for a prebuilt
binary). `--plan` reads only local configuration and file metadata: it launches
no subprocess and does not connect to a store. To execute, explicitly pass
the full profile name and digest. The CLI privately stages the exact file,
checks its digest and the embedded app ID, and uploads that staged artifact.

```bash
mix desktop.deploy --app phone --os ios --env stg --action upload --artifact /tmp/phone-ios-stg-build/app.ipa --plan
mix desktop.deploy --app phone --os ios --env stg --action upload --artifact /tmp/phone-ios-stg-build/app.ipa --sha256 "$ARTIFACT_SHA256" --confirm-upload phone-ios-stg
```

- **iOS / iPadOS:** Xcode CLI (`xcrun altool`) and Python 3 are needed. Set
  `ASC_KEY_ID` and `ASC_ISSUER_ID`, and install the App Store Connect team API
  key in altool's standard private-key search location (for example
  `~/.appstoreconnect/private_keys/AuthKey_<KEY_ID>.p8`). Create the matching app
  record in App Store Connect first. The CLI runs Apple validation and then
  upload; success does not mean that Apple has finished processing the build
  or that TestFlight or App Review has started.
- **Android:** Install `fastlane`, `bundletool` and a JDK; set
  `PLAY_SERVICE_ACCOUNT_FILE` to an absolute credentials path outside the
  checkout. The app and Play upload signing must already be configured.
  Fastlane uploads the AAB to Google Play's `internal` track as a **draft**
  using the Android Publisher API. It does not distribute to testers, promote
  the build, or send listing metadata. Existing Play Console onboarding or
  first-upload requirements are separate.

Neither uploader is downloaded or installed by this task. The CLI does not
print subprocess output or credentials. An upload error or timeout may leave
the remote state unknown; verify the build number in the relevant console
before retrying. Build and upload are separate operations, and passing a
prebuilt artifact is an explicit operator decision.

- [Apple App Store Connect upload guide](https://developer.apple.com/help/app-store-connect/manage-builds/upload-builds)
- [Fastlane supply](https://docs.fastlane.tools/actions/supply/)
- [Google Play release tracks](https://developers.google.com/android-publisher/tracks)

### 4. Install and Launch a Native Artifact

Select the platform, exact target ID, existing native artifact, and embedded app identifier explicitly. Inspect the command plan first:

```bash
mix desktop.run --os ios --device SIMULATOR_UDID \
  --artifact /path/to/YourApp.app \
  --app-id com.example.yourapp --plan

mix desktop.run --os android --device ADB_SERIAL \
  --artifact native/android/app/build/outputs/apk/debug/app-debug.apk \
  --app-id com.example.yourapp/.MainActivity --plan
```

Remove `--plan` to run the install and launch sequence. Execution verifies the artifact's embedded bundle/package and launch activity, checks that the exact selected target is available, then stops on the first failure. A JSON result line is written to stdout; install/launch command output is sent to stderr. `--timeout-seconds` applies to each command and accepts 1 through 3600. Android uses `aapt`, `adb -s SERIAL install -r`, and `adb -s SERIAL shell am start -n PACKAGE/ACTIVITY`. iOS uses `plutil` and `xcrun simctl install/launch`; the selected Simulator must already be booted. `--plan` only prints the proposed preflight and operation commands without querying devices. Physical iOS installation is unsupported because it requires signing and provisioning.

For an install-only run, add `--install-only`; the plan and execution then contain the install step without a launch step. iOS stages a private copy under a mode-0700 owner directory. Staging defaults to `--install-staging-mode readonly`, which removes write bits from the copied app tree. The opt-in `--install-staging-mode product-compatible` preserves the source app's POSIX rwx permission bits (0777) in that staged copy; it does not change the source app or OS permissions. Ownership, ACLs, and extended attributes are outside this mode's integrity check. The tool verifies paths, node types, file contents, and executable bits before and immediately after install; product-compatible mode also checks the captured permission bits. Any mismatch fails the run and prevents launch. These checks detect persistent changes at those checkpoints, not a temporary change that is reverted between them. A controlled product-compatible install-only run on one iOS Simulator preserved all app file contents and passed installed-app code-signature verification. CoreSimulator removed execute bits from three framework/debug dylib files in its installed container; their bytes, the app archive, and main executable still matched. This is evidence for that app and Simulator only; keep readonly as the default unless an app needs the compatibility mode.

### 5. Targeted Logs

First inspect the planned command without accessing a device:

```bash
mix desktop.logs --os ios --device SIMULATOR_UDID --process APP_PROCESS --plan
mix desktop.logs --os ios --device SIMULATOR_UDID --process APP_PROCESS \
  --subsystem com.example.yourapp --category BridgeLifecycle \
  --lines 64 --max-bytes 16384 --timeout-seconds 30
mix desktop.logs --os android --device ADB_SERIAL --pid APP_PID --plan
mix desktop.logs --os ios --device SIMULATOR_UDID --process APP_PROCESS --raw
```

The iOS command requires the app process name explicitly via `--process`; its unified-log query is filtered by process name, not PID. Android requires `--pid` and uses logcat's PID filter. Both require an explicit target and do not enumerate devices. iOS can further narrow unified logs with exact `--subsystem` and `--category` matches. A PID observed in a parsed record is represented only by a one-way correlation hash; it is not an iOS query filter. Remove `--plan` to run the finite retrieval. iOS asks for the previous five minutes; Android asks for the selected PID's most recent `--lines` records in the device log buffer (the elapsed age depends on buffer activity). Both platforms default to 1,000 lines and a 1 MiB output cap. `--lines` accepts 1 through 100,000, `--max-bytes` accepts 1 through 1,048,576, and `--timeout-seconds` defaults to 30 and accepts at most 300. Retrieval stops when the command ends, either output cap is reached, or the timeout expires; reaching a cap terminates the local command process group. On timeout or cap, cleanup sends TERM and then KILL if the group has not exited, allowing up to two 2-second cleanup windows. Follow mode is unsupported.

By default, stdout contains one JSON result with bounded structured log records. Common authorization, cookie, bearer, token, password, and API-key forms are redacted. Timestamps retain their source value without timezone inference; correlation IDs are hashed. Source labels require a recognized OS tag or an allowlisted native lifecycle marker. Phoenix-looking text and self-reported source fields remain `unknown` until an independently verified producer is added. Redaction covers common credential patterns and is not a general guarantee that arbitrary log text contains no sensitive information. Use `--raw` only when you explicitly need the bounded unmodified capture on stderr; raw output may contain secrets, while the JSON result remains sanitized. No log artifact is persisted. Fake `adb` and `xcrun` CLI fixtures verify target selection, sanitization, raw opt-in, caps, failure, timeout, and JSON shape. Dedicated iOS Simulator and Android AVD smokes have run the real `desktop.run` install/launch and `desktop.logs` retrieval; an Android 35 AVD also completed a real three-sample `desktop.baseline` run. Android evidence is emulator-only, and physical Android retrieval remains unverified. The baseline is a single debug artifact's diagnostic measurement, not evidence of an optimization. Target-specific gaps are stated alongside these command limits.

### Development BEAM bundle and control plan

The status-only path uses a separate target-specific BEAM bundle, outside the Phoenix release and native resources. In a Phoenix project's `config/dev.exs`, provide the app identity, runtime profile and the exact module names whose live BEAM hashes you want to inspect:

```elixir
config :your_app, :desktop_devex_status,
  app_id: "com.example.yourapp",
  target_arch: "ios-simulator-arm64",
  app_build_id: System.fetch_env!("DESKTOP_DEV_APP_BUILD_ID"),
  runtime_profile: %{"database" => "none", "nifs" => "none"},
  status_module_allowlist: [YourAppWeb.PageLive]
```

`DESKTOP_DEV_APP_BUILD_ID` must be a lowercase 64-character SHA-256-shaped build label. It is copied into the status bundle; the current status path does not independently attest the native app artifact against that label. The response includes live VM identity and hashes only for the named modules.

The successful CLI JSON includes `field_provenance`: OTP/ERTS/Elixir versions, loaded-module count, app version, and allowlisted loaded-code hashes come from the target VM; target architecture, app build ID, runtime profile, and module allowlist come from `config/dev.exs`. The build ID is a correlation label, not proof of the installed binary. The `launcher` record includes the loaded Mix task BEAM hash and compares it to the file on disk. `compile_metadata_source_matches_current_file` only describes the source path/hash in BEAM compile metadata; a fresh source-to-BEAM build comparison is needed for stronger provenance. Target/container and TLS cleanup status is reported as incomplete when it cannot be confirmed; a force-killed host process may leave a short-lived bootstrap or private temporary credentials behind.

After installing a Debug app on the selected iOS Simulator or Android target, run one explicit status exchange:

Run the command from the host Phoenix project root. The status task and its bundle builder use the same Mix project context: the task verifies `Mix.Project.config()[:app]`, that app's `:desktop_devex_status` configuration, the configured app ID/target architecture, and a 64-character lowercase `app_build_id` before target confirmation, bundle generation, or credentials. Running from the `desktop_setup` library checkout or another project without this host configuration returns `host_project_required` before target callbacks or credentials.

Use the same launcher for a local preflight plan. It checks the host config but does not build a bundle, create credentials, open a listener, or access a target:

```bash
MIX_ENV=dev mix desktop.dev.status \
  --os ios --device SIMULATOR_UDID --app-id com.example.yourapp \
  --target-arch ios-simulator-arm64 --dry-run
```

The `planned` JSON includes the resolved Mix app, project root, configured app ID and target architecture, `app_build_id`, and the status task source/BEAM hashes with a current-source check, so a fixed launcher can record exactly which host project and task build it preflighted.

```bash
MIX_ENV=dev mix desktop.dev.status \
  --os ios --device SIMULATOR_UDID --app-id com.example.yourapp \
  --target-arch ios-simulator-arm64 --confirm-target-access
```

Android uses the exact `adb` serial and `android-arm64-v8a`, `android-armeabi-v7a`, or `android-x86_64` target architecture. The status command makes an ephemeral self-signed loopback certificate and one-time capability only after the explicit confirmation flag, binds the host listener to `127.0.0.1`, stages files in the selected app's private data area, and cleans them after one bounded status request. Android uses `adb reverse`; iOS is limited to Simulator containers. Status itself does not evaluate expressions or reload code. Two separately approved one-shot target attempts returned `status_exchange_failed` without a validated response or BEAM status payload; the failing phase remains unknown. Those authorizations are spent, so another status exchange requires fresh explicit approval.

The optional `diagnostic.json` is an unsigned, fixed-schema, at-most-512-byte progress marker. It is supplemental troubleshooting data, not authenticated evidence that the target BEAM reached or completed a stage; a diagnostic never upgrades the status operation to success. Android reads use a 2-second command deadline. On timeout, process termination can add up to a 2-second TERM grace and a separate 2-second KILL grace, so the total wall time is not capped at 2 seconds.

In a host Phoenix project, set an explicit development-only reload allowlist in `config/dev.exs`:

```elixir
config :your_app, :desktop_dev_reload_modules, [YourAppWeb.PageLive]
```

Build a separate BEAM bundle for one target architecture, then inspect a status plan:

```bash
MIX_ENV=dev mix desktop.dev.bundle \
  --os ios --target-arch ios-simulator-arm64 \
  --app-id com.example.yourapp --module YourAppWeb.PageLive

MIX_ENV=dev mix desktop.dev --operation status --os ios \
  --device SIMULATOR_UDID --app-id com.example.yourapp \
  --bundle _build/dev/desktop_dev/bundles/ios/ios-simulator-arm64/BUNDLE_ID --plan
```

The reload bundle is stored under the Mix dev build path and excluded from production compile paths, release files, and native resources. It contains only selected, verified BEAM files; this is not a full app package. `mix desktop.dev.status` is a distinct read-only operation whose one-shot bootstrap is consumed and deleted before TLS completes. The status modules are loaded from a fixed startup entrypoint; the existing native UI Bridge is unchanged. The native status startup hook is compiled only in Debug configurations; Release omits the hook and the dev-only BEAM modules. Host fixtures cover fake listener/target and host-live-VM paths. Two real target attempts failed without a validated status response or BEAM payload, so live status retrieval is not demonstrated. Reload remains local planning/fake-transport only and is not part of the IEx command described below; an allowlist does not make arbitrary code safe. JS/CSS changes still require asset deployment and app bundle rebuild, while Swift/Kotlin and NIF/ERTS changes require native/runtime rebuild and relaunch. The transport, authentication, cleanup, and measurement limits are described above.

### Target-side IEx (Debug only)

The separate `mix desktop.dev.iex` operation uses a short-lived, one-target TLS session to evaluate Elixir in the app's embedded BEAM. In `config/dev.exs`, configure the installed app identity for the current target build:

```elixir
config :your_app, :desktop_devex_iex,
  app_id: "com.example.yourapp",
  target_arch: "ios-simulator-arm64",
  app_build_id: String.duplicate("a", 64)
```

`app_build_id` is a required correlation label; this path does not independently attest the installed native binary. Make a no-side-effect plan first. Because the bootstrap is read at BEAM startup, a live session terminates and relaunches the selected app; volatile in-memory process state is lost. The live command requires separate confirmation of target access, arbitrary code execution, and that app restart:

```bash
MIX_ENV=dev mix desktop.dev.iex \
  --os ios --device SIMULATOR_UDID --app-id com.example.yourapp \
  --target-arch ios-simulator-arm64 --plan

MIX_ENV=dev mix desktop.dev.iex \
  --os ios --device SIMULATOR_UDID --app-id com.example.yourapp \
  --target-arch ios-simulator-arm64 \
  --confirm-target-access --confirm-code-execution --confirm-app-restart
```

`mix desktop.dev --operation iex` is an alias. iOS currently supports Simulator loopback; Android uses the exact selected ADB serial and a temporary `adb reverse` mapping to a host listener bound to `127.0.0.1`. The capability and certificate are created only after all three confirmation flags are present. The session expires within five minutes, disconnects after at most 60 seconds idle, allows at most 64 evaluations, and bounds expressions/output at 8/16 KiB. The bootstrap is one-use and removed by the target before it connects; the listener, target files, credentials, and Android reverse mapping are cleaned on exit. No transcript is persisted and expressions/results are excluded from audit records and CLI JSON. The terminal displays returned values. Evaluated code has the selected BEAM's full privileges, can make its own outbound network requests, and is not sandboxed. Physical iOS has no route in this implementation.

The host fixtures exercise the CLI plan, bundle staging seams, and a synthetic target exchange over pinned TLS on `127.0.0.1`. They do not demonstrate connection to an installed app or device-side runtime identity; both remain unverified until a target-specific acceptance run.

### Reusable iOS and Android baselines

Use `mix desktop.baseline` to repeat launch and LiveView event measurements against one explicit target. The iOS and Android input contracts and platform limits are documented in the [iOS Simulator guide](docs/ios-simulator-baseline.md) and [Android guide](docs/android-baseline.md).

For one disposable no-database Android app acceptance run, use the local harness from the `desktop_setup` checkout. It generates a unique app, installs the LiveView WebView fixture, runs host checks, stages a previously packaged Android runtime, builds the release archive and APK, verifies runtime and APK identity, measures three UI samples, runs the app and captures bounded sanitized logs, then removes its exact package from the selected target:

```bash
python3 devtools/fresh_app_acceptance.py \
  --device ADB_SERIAL \
  --runtime-manifest /path/to/android-runtime.manifest \
  --runtime-source-root /path/to/runtimes \
  --output-dir /private/tmp/desktop-fresh-acceptance-run
```

The output directory must be new and its parent must exist. The record keeps per-stage `pass` / `fail` / `not_run`, selected-source and artifact hashes, and toolchain identity. It verifies manifest-listed runtime artifact hashes on initial use and again on resume. It stores only a hash of the target serial and no process IDs or raw command output. The raw `baseline.json` is retained inside the mode-0700 run directory for evidence. To retry a known failed stage with the same source, runtime manifest, toolchain, and target, pass `--resume /path/to/that-run`. An interrupted `running` stage or unowned target install blocks resume for manual inspection. `--plan` writes the stage list with every execution stage `not_run`; it does not invoke Mix tasks or ADB.

This first integrated lane targets Android only and requires the existing runtime package artifacts. The 3-sample launch/event values are harness-to-visible timings: they include ADB actions, UI hierarchy dumps, and up-to-250ms UIAutomator polling waits. They are not isolated Phoenix, WebView, or rendering timings, and do not demonstrate an optimization. Host-test results and target-side verification limits are stated above.

For a controlled iOS package comparison, `mix desktop.baseline.compare` requires two Release `.app` artifacts with the same bundle ID and exact native executable but different `app.zip` contents. It runs four interleaved trials per artifact and records each trial plus a comparison summary. The [iOS Simulator guide](docs/ios-simulator-baseline.md) describes the command, cleanup, and measurement limits.

```bash
mix desktop.baseline --os ios --device SIMULATOR_UDID \
  --artifact /path/to/YourApp.app --app-id com.example.yourapp \
  --build-mode debug --source-revision a1b2c3d --samples 3 \
  --order initial-then-relaunch --output-dir ./artifacts/baseline-001 \
  --ready-label "LiveView ready" --action-label "Increment" \
  --response-before 0 --response-after 1 --state-semantics reset_on_launch --plan
```

Remove `--plan` to run. It refuses an already installed target bundle, installs the selected artifact without a replace option, drives the configured ready/action labels, and removes the exact target bundle after the run. The output directory must be new. `baseline.json` adds an Observation v1 envelope and separate per-sample launch-to-visible and event round-trip timings; `bridge-lifecycle.json` contains only allowlisted static events, timestamps, and process IDs.

The `--build-mode` value is declared app-artifact provenance; it is not inferred from the binary. The XCTest harness itself is built in Debug mode and that is recorded separately. RSS is split into app, attributed WebKit, and unknown-process fields. Attributed WebKit and unknown-process RSS remain `not_run` unless reliable attribution is available; no RSS components are summed. Configured state behavior is reported from the visible response label and does not establish state preservation.

To repeat with the same app ID and installation, use `--keep-installed` on the first run. This is an explicit choice to leave the selected app installed. A subsequent run may pass `--reuse-from /path/to/previous/baseline.json`; reuse is rejected unless the receipt, source and Simulator-installed `.app` tree hashes, app ID, Simulator ID, source revision, declared build mode, and measurement-contract hash all match. Without that receipt, an existing app is always left untouched and the run is blocked.

Android uses the same required measurement labels and Observation v1 result shape. Its package/activity preflight, exact ADB target selection, primary process RSS scope, and run-owned install cleanup are described in the [Android guide](docs/android-baseline.md).

### 6. SQLite Migrations (optional)

If your app uses SQLite (`ecto_sqlite3`), convert Ecto migration files for on-device execution:

```bash
mix desktop.migrations.convert
```

This converts `priv/repo/migrations/*.exs` into compiled modules under `lib/<app>/migrations/` that run at app startup.

### Runtime bundle inspection

The companion `runtimes` project writes a versioned manifest beside each packaged Android or iOS runtime. Validate the package there with:

```bash
mix runtimes.manifest validate _build/android-runtime.manifest
```

From a Phoenix app using this library, compare a manifest's source hashes with the runtime templates shipped in `desktop_setup`:

```bash
mix desktop.runtime.inspect --manifest /path/to/runtimes/_build/android-runtime.manifest
```

Artifact paths in the manifest are relative to the manifest directory. Pass `--source-root DIR` if the artifact files are elsewhere. The command reports source verification and whether each bundled template is a match, missing, or different; it does not copy or overwrite files.

## Architecture

```
Phoenix App  -->  mix release  -->  app.zip
                                      |
                               Native Shell (Swift / Kotlin)
                                      |
                               Erlang VM (liberlang)
                                      |
                               TCP Bridge Protocol
                                      |
                               Phoenix Endpoint  -->  WebView
```

Both iOS and Android use the same Bridge protocol: a TCP socket carrying length-prefixed JSON messages between the Erlang VM and the native shell. The native side manages app lifecycle (background/foreground), WebView display, and system integration (file upload, external browser, dialogs).

### Platform Details

| Feature | iOS | Android |
|---------|-----|---------|
| Native language | Swift (SwiftUI) | Kotlin |
| Bridge transport | NWListener (TCP) | ServerSocket (TCP) |
| WebView | WKWebView | android.webkit.WebView |
| File upload | Native WKWebView support (iOS 12+) | onShowFileChooser + ActivityResultLauncher |
| Background handling | scenePhase → suspend/reinit | onStop/onStart → suspend/reconnect |
| Erlang VM | liberlang.xcframework (static) | liberlang.so (shared, per ABI) |
| Build tool | XcodeGen + Carthage | Gradle + CMake |

## PostgreSQL on Mobile (Development)

If you use PostgreSQL, add the following to `config/prod.exs`:

```elixir
config :your_app, YourApp.Repo,
  username: "postgres",
  password: "postgres",
  database: "your_app_dev",
  stacktrace: true,
  show_sensitive_data_on_connection_error: true,
  pool_size: 10

if Mix.target() == :ios do
  config :your_app, YourApp.Repo, hostname: "127.0.0.1"
end

if Mix.target() == :android do
  config :your_app, YourApp.Repo, hostname: "10.0.2.2"
end
```

## Troubleshooting

### ZIPFoundation not found (iOS)

```
There is no XCFramework found at 'ios/Carthage/Build/ZIPFoundation.xcframework'.
```

```bash
cd native/ios
carthage update --platform iOS --use-xcframeworks
```

### Build script sandboxing error (iOS)

```
Sandbox: bash(39046) deny(1) file-read-data
```

In Xcode: Build Settings → Build Options → User Script Sandboxing → **No**

### KVM permission denied (Android on WSL2)

```
/dev/kvm device: permission denied
```

```bash
sudo chown $USER /dev/kvm
```

## Roadmap

The preceding sections document the active DevEx workflows, their verification limits, and remaining target-side gaps.

- [x] Desktop app setup
- [x] iOS app setup
- [x] Android app setup
- [x] Erlang/OTP 25 → 26 → 27 → 28
- [x] JS dialog support (alert/confirm/prompt) on both platforms
- [x] JS console log forwarding to native debug console
- [x] File upload support on both platforms
- [x] Background/foreground lifecycle handling with LiveView reconnection
