# Runtime profile and size analysis

This note records measured package composition and the first optional native NIF profile for general ElixirDesktop apps. The result is about package size and build inputs; it does not claim lower startup time, memory use, CPU use, or power use.

## Generated app and ZIP comparison

The scaffold and release records below are separate experiments with different factors. The older generated-only exploration at `/tmp/desktop-profile-apps.CbZHQl/` combined database and optional Phoenix component choices: `base/sample_app` used default SQLite, mailer, and LiveDashboard, while `lite/sample_app` used `--database none --no-mailer --no-dashboard`. It did not fetch dependencies or build releases.

The older release/APK comparison in `/tmp/desktop-flags-20261005/comparison.md` used `--database none --os ios` for both `baseline` and `lite`; only `lite` added `--no-mailer --no-dashboard`. Thus the 11.14% iOS `app.zip` reduction and 2.24% Android debug APK reduction measure removal of mailer/dashboard dependencies. They do not measure SQLite removal or an optional NIF profile. Its JSON record now names these exact flags and measurement scope.

An isolated DB-only scaffold pair was freshly generated on 2026-10-06 under `/tmp/desktop-profile-db-20261006/` with the same `sample_app` name and current local `desktop_setup` checkout. Both used `--os both`; the SQLite variant used `--database sqlite`, and the no-database variant used `--database none`. Neither used `--no-mailer` or `--no-dashboard`. Resolved Phoenix generator args were `--database sqlite3 --no-install --no-version-check` and `--no-ecto --no-install --no-version-check`, respectively. Both apps contain 66 Android and 31 iOS scaffold files, declare Phoenix LiveView, and have identical `assets/js/app.js` and `assets/css/app.css` SHA-256 values. SQLite alone declares `ecto`, `ecto_sql`, `ecto_sqlite3`, `exqlite`, and `phoenix_ecto`; mailer and dashboard dependencies are shared. Each project records the database/NIF choice in `.desktop-runtime-profile`. Dependencies were not fetched and no compile, release, APK, native archive, device, startup, memory, CPU, or power measurements were run. Machine-readable detail: `/tmp/desktop-profile-db-20261006/comparison.json`.

In the older optional-component release comparison, the iOS `app.zip` measured 10,606,019 bytes for baseline and 9,424,534 bytes for lite, a 1,181,485-byte (11.14%) reduction. The eight removed OTP app directories account for 1,109,541 compressed bytes, 2,695,822 raw bytes, 227 entries, and 199 BEAM files; the remaining ZIP delta is in other app/root entries. Phoenix LiveView and all eight CSS/JS assets remained.

Per-app `.app` dependencies and release start type are in `/tmp/desktop-flags-20261005/otp-app-breakdown.csv`. The table measures zipped OTP app directories; dynamic calls made by application code are not inferred from `.app` dependencies.

## BEAM chunks

The analyzer parsed all 1,739 base and 1,538 lite BEAM files without errors. Neither archive contains `Dbgi`, `Docs`, `Abst`, or `CInf` chunk payloads, and neither contains `/doc/` or `/docs/` paths. `Meta` is present (28,260 base / 27,855 lite payload bytes) but is not debug documentation. `Line` remains (483,091 / 450,507 payload bytes) for source line information; stripping it would reduce diagnostics.

The chunk count/byte table is `/tmp/desktop-flags-20261005/beam-chunk-breakdown.csv`; package totals and removed-app aggregates are in `otp-native-analysis-summary.json`. The removed BEAM files account for 1,103,328 compressed and 2,669,504 raw bytes.

## Native runtime and candidate inputs

Android's prior base/lite APKs each contain eight `.so` files per ABI. Their uncompressed native-library totals are equal by size between variants: arm64-v8a 13,256,760 bytes, armeabi-v7a 10,721,132 bytes, and x86_64 13,256,856 bytes. For arm64-v8a, `liberlang.so` is 11,678,224 bytes, `libc++_shared.so` 1,253,544, `libapp.so` 169,936, and the five Erlang helper libraries total 155,056. Equal size does not mean equal binary hashes. The Android CMake template links `liberlang.a` into `liberlang.so` with `--whole-archive` / `--no-whole-archive` in `priv/android_sample/app/src/main/cpp/CMakeLists.txt`.

The seeded v2 Android arm64 C/D record lists these static archive inputs. They are input archive sizes, not additive predictions for the final `liberlang.a` or APK.

| Static input | Raw bytes |
| --- | ---: |
| OpenSSL `libcrypto.a` | 10,038,342 |
| OTP `libbeam.a` | 7,551,258 |
| Exqlite `sqlite3_nif.a` | 1,608,008 |
| OTP `libzstd.a` | 545,730 |
| OTP `libepcre.a` | 400,738 |
| OTP crypto NIF | 318,216 |
| Erlang interface `libei.a` | 285,230 |
| OTP `libethread.a` | 107,360 |
| OTP zlib archive | 88,068 |

The Exqlite archive measured 1,404,860 bytes for Android armv7, 1,608,008 for arm64, and 1,559,280 for x86_64. iOS inputs measured 1,472,736 for device arm64, 1,472,744 for Simulator arm64, and 1,357,040 for Simulator x86_64. These numbers make Exqlite the strongest measured *optional native input* for a no-database app, but the final linked-library and APK savings have not yet been measured.

## App-level candidates

Sizes below are lite app ZIP bytes (`compressed / raw`). Start type comes from the generated release `.rel`; dependencies come from each OTP `.app` file.

| Candidate | Size | Start / dependency evidence | Assessment |
| --- | ---: | --- | --- |
| `iex` | 97,773 / 173,684 | `.rel` type `none`; no `.app` reverse dependency | Small production-only disk trim if an in-app shell is not needed. It is not started, so no startup or memory gain is implied. Keep in development builds. |
| `runtime_tools` | 65,979 / 117,659 | `.rel` type `permanent`; the generated app explicitly lists it in `extra_applications` | Production-only candidate if startup tracing is not required. OTP starts its runtime-tools supervisor and a short-lived TTB autostart worker. Keep it for DevEx. |
| `tools` | 146,978 / 272,410 | `.rel` type `permanent`; Desktop lists `:tools` in `extra_applications` | Production-only candidate if profiling/cover/xref tools are not used. Keep it in development builds. |
| `inets` | 192,689 / 332,888 | `.rel` type `permanent`; Desktop lists it in `extra_applications` | Not safe as a generic removal: app code can dynamically call `:httpc`, including for HTTP clients or build helpers. |
| `ssl` | 393,248 / 740,861 | `.rel` type `permanent`; direct `.app` dependencies include `crypto` and `public_key` | Keep in the generic profile; HTTPS/TLS can be used dynamically by app dependencies. |
| `wx` | 70,319 / 173,542 | included in generated app `.app`; mobile reconnect code calls `:wx.subscribe_events()` | Keep until the reconnect bridge is replaced; removing it would break that lifecycle path. |
| `compiler` | 628,800 / 1,169,323 | Elixir `.app` depends on `compiler` | High risk; keep. |

### Mobile SNI / DBus chain

The Desktop `.app` declares `ex_sni`, whose declared dependencies lead to `ex_dbus`, `dbus`, `saxy`, and `xmerl`. All are permanent in the sample release. The five-app lite subtotal is 678,304 compressed / 2,265,456 raw bytes. On iOS and Android, `Desktop.Env.do_init_sni/0` returns `:not_supported` before calling `ExSni.start_link/0`; the DBus supervisor otherwise has two registration workers. This is a worthwhile *platform-specific* follow-up, but it needs a target-aware Desktop dependency/profile change and app startup/reconnect tests. It must remain enabled on Linux. In the base app, Swoosh also declares `xmerl`, so the complete chain cannot be removed without considering the mailer dependency.

There is no universally safe additional OTP application removal identified. The existing lite trim is already an explicit app-feature choice; dynamic module calls and future dependencies can invalidate any optional profile.

## First profile implementation and next measurement

`runtimes` now accepts `RUNTIMES_NIFS=none` or a comma-separated selection of `exqlite`, `esqlite`, and `libsecp256k1` for the Android and iOS package tasks. The default remains Exqlite. OTP's built-in ASN.1 and crypto NIFs stay enabled. The selected profile is recorded in the runtime manifest and cache fingerprint. The runtime test suite covers default behavior, selection, validation, and stable manifest naming.

`desktop.new` now hands the selection to `runtimes` through `.desktop-runtime-profile`. Set `RUNTIMES_APP_ROOT` to the generated project; an explicit `RUNTIMES_NIFS` overrides its marker. Before packaging, the runtime task statically scans `mix.exs` and `mix.lock` and rejects a profile without Exqlite when either declares `ecto_sqlite3` or `exqlite`. The check does not evaluate app code, so manually loaded NIFs or dependencies that are not declared remain outside its scope. Android packaging can select only arm64 with `--target arm64`; the default still covers all Android ABIs. The first native package/link comparison is recorded below. No startup, memory, CPU, or power improvement is inferred from archive size.

### Android arm64 profile package and link comparison (2026-10-06)

The final SQLite/default and no-database outputs were produced in separate, empty scratch output caches from the same already clean-built OTP target seed. Both manifests record `context.seeded_build_inputs=true` and `context.skip_clean_build=true`; the tasks reconfigured, booted and released the OTP tree for each profile. This isolates the profile/package difference, but it is not two independent clean OTP source builds. Target inputs were OTP-28.3.1, OpenSSL 3.0.18, Android API 26, NDK 29.0.14206865, and CMake 3.22.1. The build host used Elixir 1.20.4 while the current `runtimes/.tool-versions` pins 1.19.3-otp-28, so the comparison does not resolve that toolchain pin drift.

| Runtime profile | `liberlang.a` | `android-runtime.zip` | linked `liberlang.so` |
| --- | ---: | ---: | ---: |
| `none` (database none) | 19,415,454 bytes | 6,211,852 bytes | 11,988,424 bytes |
| `exqlite` (SQLite) | 21,023,494 bytes | 6,943,878 bytes | 13,259,512 bytes |
| Difference | 1,608,040 bytes (7.65%) | 732,026 bytes (10.54%) | 1,271,088 bytes (9.59%) |

The no-database archive contains no `sqlite3.o` or `sqlite3_nif.o`; the Exqlite archive contains both and Exqlite NIF symbols. Both retain OTP's `asn1rt_nif` and `crypto` NIFs, the OpenSSL `libcrypto` objects, and OTP's `asn1`, `crypto`, `public_key`, and `ssl` applications. Both runtime manifests validated against their ZIP and arm64 archive, including the source hash for static archive input selection. A cache reuse attempt that changed the generated app profile from Exqlite to none returned `fingerprint_mismatch`; the existing manifest, ZIP and archive SHA-256 values were unchanged. Machine-readable sizes, hashes and cache result: `/tmp/desktop-profile-db-20261006/runtime-comparison.json`.

Both generated archives were linked with the Android template CMake project, NDK Clang 21 and `-Wl,--no-undefined`; `liberlang.so` and `libapp.so` built for each profile. The link exposed two existing issues: archive selection supplied the OTP ASN.1/crypto NIF paths twice, and the Android template compiled `ei_md5.c` even though bundled `libei.a` already defines those `ei_MD5*` symbols. `Runtimes.StaticArchiveInputs.dedupe/1` now removes repeated normalized archive paths for Android and iOS. The Android shared target now links `empty.c` only; the unused `ei_md5.c` source remains in the template. The corrected native links pass. This is a native CMake link check, not a Gradle APK build or device run.

The final runtime packages used prebuilt seed inputs; the host Mix version also differs from the repo tool pin. Treat these figures as an arm64 package-size comparison only. No app startup, release APK, RSS, CPU, power or other device-performance measurement was made.

### Pinned Elixir toolchain rerun and arm64 APK payload check (2026-10-06)

The previous comparison above is retained as historical evidence. A follow-up used two disposable copies of the current `runtimes` checkout with mise-pinned Elixir 1.19.5 / OTP 28.3.1 and the same completed OTP/OpenSSL seed. Each runtime manifest validated. `SKIP_CLEAN_BUILD=true` and `context.seeded_build_inputs=true`, so this is not two independent clean source builds.

| Runtime profile | `liberlang.a` | `android-runtime.zip` | direct CMake `liberlang.so` |
| --- | ---: | ---: | ---: |
| `none` | 19,415,454 bytes | 6,212,306 bytes | 11,999,248 bytes |
| `exqlite` | 21,023,494 bytes | 6,947,256 bytes | 13,266,368 bytes |
| Difference (`none` saved vs Exqlite) | 1,608,040 bytes (7.65%) | 734,950 bytes (10.58%) | 1,267,120 bytes (9.55%) |

Both CMake targets (`liberlang_shared`, `app`) linked successfully for Android arm64 with `-Wl,--no-undefined` visible in their generated link commands. The isolated APK check reused the authorized Temurin JDK 17.0.20.1+1, Gradle 9.1.0 and AGP 9.0.1. It used one disposable generated Android project path, set its ABI filter to arm64 only, and held the scaffold-provided `app.zip` constant at 24,040,515 bytes / SHA-256 `1d84f6280fbad0be3ddedcc35d5a6c1f319d3525aef1896a237c200baba184d2`; only the runtime static archive was swapped between builds. The scratch project did not run `buildElixirRelease`, so this is a native runtime packaging comparison, not a full Mix release or SQLite-app comparison.

| APK profile | Debug APK | APK `lib/arm64-v8a/liberlang.so` |
| --- | ---: | ---: |
| `none` | 48,646,681 bytes | 10,517,240 bytes |
| `exqlite` | 49,290,249 bytes | 11,676,488 bytes |
| Difference (`none` saved vs Exqlite) | 643,568 bytes (1.31%) | 1,159,248 bytes (9.93%) |

Both APK ZIP integrity checks passed. This earlier payload-only comparison did not run `buildElixirRelease`; its template `app.zip` was held constant. The NIF-asset consumer and full generated-app release/APK comparison were established later below. This earlier record remains useful only for the runtime-only payload comparison. Do not interpret its APK delta as startup, memory, CPU or power improvement. The full JSON record, manifest hashes, CMake link evidence, APK hashes and build logs are in `/tmp/desktop-profile-db-20261006/runtime-comparison-elixir-1.19.5.json` and sibling log files. The previous `/tmp/desktop-profile-db-20261006/runtime-comparison.json` was preserved unchanged.

### Generated app release/APK and Exqlite asset comparison (2026-10-06)

The Android runtime bridge directly consumes the NIF assets: `priv/android_sample/app/src/main/java/com/example/template_app/Bridge.kt` walks the release `lib` directories, derives each NIF name, and calls `unpackAsset` with `<abi>-nif-<name>`. Thus a release without Exqlite does not request an Exqlite NIF ZIP, while a SQLite release does. `DesktopSetup.AndroidNifAssets` now applies the generated `.desktop-runtime-profile` to a newly copied Android scaffold: `none` removes only the three exact Exqlite NIF ZIPs; `exqlite` validates all three ZIPs and requires `sqlite3_nif.so`; an absent marker preserves the template default. Focused profile and scaffold tests pass.

Two fresh `sample_app` projects were generated from the same local checkout with the same JavaScript/CSS sources, one with `--database none` and one with `--database sqlite`. Both passed host tests (6 and 7 respectively); the SQLite test inserted a row and read it back. Their JS and CSS SHA-256 values match: `bfb804d73c24e936f33f42c13b2b1e3984ae409f962a84a8644d7010956f2383` and `0ceacad997bae6f5693fa5b99f8b3cad7b8030b1c02f2eafce0dcedd5e4aabab`.

Both `mix desktop.build --os android` runs produced a release and `app.zip`. The first SQLite run exposed that `desktop_setup` is dev-only while `run_mix` invoked `desktop.migrations.convert` under `MIX_ENV=prod`; both iOS and Android scripts now run that conversion as `MIX_ENV=dev` before production compile. A fixture asserts the ordering, and the actual SQLite Android release completed after the fix.

For the isolated APK comparison, the generated projects were constrained to arm64 only, and the profile-specific `liberlang.a` was copied from each matching runtime output only after its manifest hash validated. The normal Gradle `buildElixirRelease` hook remained enabled; offline Gradle 9.1.0 / AGP 9.0.1 with Temurin JDK 17.0.20.1+1 built both APKs. The app release archives contain no Ecto/Exqlite modules for `none`; SQLite contains `ecto_sql`, `ecto_sqlite3`, and `exqlite`. The APK results are:

| Profile | Embedded `app.zip` | Debug APK | APK `liberlang.so` | Exqlite NIF ZIPs |
| --- | ---: | ---: | ---: | --- |
| no database | 10,608,358 bytes | 33,629,984 bytes | 10,517,240 bytes | none |
| SQLite | 11,327,717 bytes | 36,883,653 bytes | 11,676,488 bytes | arm64, armv7, x86_64 |

The no-database APK is 3,253,669 bytes (8.82%) smaller than the SQLite APK in this arm64 package comparison. The SQLite arm64 ZIP contains `sqlite3_nif.so` (1,258,896 bytes). Both final APK ZIP integrity checks passed and had no large unindexed gaps. A separate scratch-only ZIP candidate assembled from the current OTP target tree contains ERTS 16.2 and passes ZIP integrity; it was not used in the measured APKs.

This was a package-composition result before the runtime handoff was implemented. At that point the generated `app.zip` reported ERTS 16.2 while the checked-in Android runtime asset contained ERTS 15.2.7, and the Exqlite NIF ZIP was outside the runtime manifest. The profile-specific ERTS 16.2 arm64 ZIP candidates are retained at `/tmp/desktop-profile-db-20261006/runtime-asset-probes/`; they were not used in that earlier APK comparison. The follow-up below records the manifest-validated handoff and matching-release rerun. Neither comparison includes device install/launch, NIF loading on-device, startup, RSS, CPU, or power measurements.

### Verified arm64 runtime handoff and matching release/APK comparison (2026-10-06)

The runtime handoff was rebuilt with mise-pinned Elixir 1.19.5 / OTP 28.3.1 from the same completed OTP/OpenSSL/NIF seed tree into two isolated scratch checkouts. Each profile ran OTP configure, boot, and release with `SKIP_CLEAN_BUILD` unset; the manifest records `seeded_build_inputs=true` and `skip_clean_build=false`. This reruns the target build for both profiles but is not two independent source/input rebuilds. Both manifests validated and recorded OTP 28, ERTS 16.2, Android API 26, and NDK 29.0.14206865.

The generated no-database and SQLite apps selected separate immutable stages. Both `run_mix` release builds matched the staged runtime identity and replaced the scaffold `app.zip` only after archive integrity and runtime preflight passed. The first SQLite attempt with a runtime built by Elixir 1.20.4 remains recorded as a correct fail-closed `release_runtime_mismatch`; the pinned rerun then passed for both profiles. Empty SQLite migration directories now skip conversion formatting; formatter failures propagate instead of being silently ignored.

| Profile | `liberlang.a` | ERTS runtime ZIP | Exqlite NIF ZIP | `app.zip` | arm64 debug APK | APK `liberlang.so` |
| --- | ---: | ---: | ---: | ---: | ---: | ---: |
| no database | 19,415,454 B | 4,224,308 B | — | 10,608,692 B | 37,831,130 B | 10,517,240 B |
| SQLite | 21,023,494 B | 4,224,308 B | 705,381 B | 11,326,202 B | 41,788,241 B | 11,676,488 B |
| Observed profile difference | 1,608,040 B | 0 B | 705,381 B | 717,510 B | 3,957,111 B (not attributed) | 1,159,248 B |

The Exqlite ZIP contains `sqlite3_nif.so` (1,288,032 bytes). The ERTS ZIPs each contain 26 non-directory members with matching names and payload hashes. Both debug APKs passed ZIP integrity checks. APK builds were arm64-only and offline with Android SDK 36, Gradle 9.1.0, Android Gradle Plugin 9.0.1, and the locally installed Temurin JDK 25.0.1; JDK 17 was not installed at the earlier recorded path. The runtime asset, NIF archive, and release identity were embedded in their matching APKs.

This is a package-composition comparison only. It does not claim startup, memory, CPU, or power improvement; no APK was installed or launched. Full hashes, stage IDs, build status, and per-run paths are recorded in `/tmp/desktop-profile-db-20261006/handoff-pair/runtime-handoff-attempt.json`.

### APK consumer revalidation after handoff review (2026-10-06)

The first matching handoff APKs above passed stage/release checks but did not reject old per-ABI runtime/NIF ZIPs that were still bundled from `src/main/assets`. A later finalizer reinspection found those APKs contained old per-ABI runtime/NIF ZIPs. The complete old APK entry inventory was not preserved, so the older-to-newer APK byte delta is not comparable: no percentage improvement or causal attribution is claimed.

The follow-up now rehashes the selected receipt, runtime manifest, and every staged artifact when Gradle consumes them; it copies receipt-verified runtime/NIF ZIPs into a build-local asset snapshot. CMake rehashes and copies the selected `liberlang.a` before linking. The APK finalizer checks the embedded runtime/NIF ZIP contents against the selected receipt and rejects stale legacy or unselected ABI ZIPs. `AndroidRuntimeHandoff` also cross-checks the receipt's global ERTS version against every selected ABI's manifest and receipt version; fixtures reject a 15.2.7 receipt/release for staged 16.2 and a mixed-ERTS selected ABI set.

| Profile | Existing matching `app.zip` | arm64 debug APK | Receipt-backed assets in APK |
| --- | ---: | ---: | --- |
| no database | 10,608,692 B | 25,718,061 B | runtime ZIP only |
| SQLite | 11,326,202 B | 27,744,067 B | runtime ZIP + Exqlite NIF ZIP |
| Difference | 717,510 B | 2,026,006 B (7.30%) | one additional NIF ZIP |

Both APK ZIP integrity checks passed. The APKs contained only the selected `desktop-runtime-arm64-v8a.zip` and, for SQLite, `desktop-nif-arm64-v8a-exqlite.zip`; their uncompressed payload hashes and sizes matched their stage receipts. These were isolated Gradle-only APK builds with the already matching `app.zip` held constant; `buildElixirRelease` was omitted in those specific size-measurement scratch projects. No APK was installed or launched. The machine record is `/tmp/desktop-profile-db-20261006/handoff-validation-final.json`.

The separate Android JUnit/finalizer-fixture follow-up ran against a disposable generated app with the current template verifier and ZIP extractor. Its Gradle dependency graph also ran the scratch `buildElixirRelease` prerequisite, but did not run `assembleDebug`, `assembleRelease`, install, or launch. Seven local JUnit tests and synthetic debug/release APK verifier fixtures passed. It is not another measured APK comparison. The original-to-current APK size pair remains incomparable because the old complete entry inventory is unavailable; do not derive a reduction rate or attribute the difference to one change.

## Reproducibility scope

The v1 Android arm64 source-snapshot repeat differed by 56 bytes in `liberlang.a` (21,357,026 vs 21,357,082). A separate v2 seeded C/D run matched at 21,356,098 bytes with SHA-256 `88b07791915023814ac67ca65f57a2171eabbe3b6f336e009460e238f1fa4d7f`. That v2 run reused identical seeded OTP source, OpenSSL, cross-Elixir, and Exqlite inputs; it establishes equality for that Android arm64 archive only. Other ABIs, iOS, a full runtime ZIP, and independently rebuilt seed inputs remain unverified. Details are in `/tmp/runtime-repro-work/runtime-reproducibility-arm64/runtime-reproducibility-v2-arm64.md` and `comparison.md`.
