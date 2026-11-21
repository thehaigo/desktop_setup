# Select a split iOS runtime

The default bundled iOS setup is unchanged. Split runtime setup links separate
static XCFrameworks and does not build OTP or compile native dependencies.

Obtain a trusted split output from `mix package.ios.runtime.split` in the
runtimes project. The output is built for exactly one native profile:
`none` retains the standard OTP runtime and OTP NIFs, and `turso_ex` also
links TursoEx. Keep each package alongside its own `ios-runtime.manifest`.
The selected package must match the application's BEAM dependencies.

From the host Mix project, use:

```sh
mix desktop.setup.ios.runtime --manifest /path/to/ios-runtime.manifest --profile none
mix desktop.setup.ios.runtime --manifest /path/to/ios-runtime.manifest --profile turso_ex --destination native/iphone --json
```

The selector checks the manifest layout, profile, OpenSSL version and the
digest and size of every expected artifact before writing. It installs under
`desktop-split-runtime/<manifest SHA-256>/` inside the existing native
directory. Repeating a selection verifies the already staged files. It does
not overwrite the legacy XCFramework or erase any previous packages.

For a new XcodeGen project:

```sh
mix desktop.setup.ios --scaffold-only
mix desktop.setup.ios.runtime --manifest /path/to/ios-runtime.manifest --profile turso_ex --configure-xcodegen
mix desktop.setup.ios
```

`--configure-xcodegen` changes only the runtime dependency block in an
unchanged desktop_setup-owned scaffold, updates its marker, and can select a
different profile before Xcode generation. It does not edit an existing
`.xcodeproj`. For a handwritten/generated Xcode project, add the printed
framework references to the target as **Do Not Embed** and remove the
legacy framework from the target's link inputs, not from disk. Link the
core and exactly one selected registry, and link the TursoEx framework only
for `turso_ex`. `--json` provides the stage root and relative references.

Manifest hashes check package integrity, not publisher authenticity or
runtime behavior. Confirm both device and Simulator links on the desired
profile before using it in an app. The bundled framework remains available
for reverting the Xcode references.
