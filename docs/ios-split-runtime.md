# Select a split iOS runtime

The default bundled iOS setup is unchanged. Split runtime setup links separate
static XCFrameworks and does not build OTP or compile native dependencies.

Obtain a trusted split output from `mix package.ios.runtime.split` in the
runtimes project. The output is built for exactly one native profile:

| Profile | Optional static NIF |
| --- | --- |
| `turso` | TursoEx (`libturso_ex.xcframework`) |
| `exqlite` | Exqlite (`libexqlite.xcframework`) |
| `none` | No database NIF (standard OTP NIFs are retained) |

Keep each package alongside its own `ios-runtime.manifest`. The selected
package must match the application's BEAM dependencies. The old `turso_ex`
selector and manifest value remain compatible.

From the host Mix project, use:

```sh
mix desktop.setup.ios.runtime --manifest /path/to/ios-runtime.manifest
mix desktop.setup.ios.runtime --manifest /path/to/ios-runtime.manifest --profile exqlite
mix desktop.setup.ios.runtime --manifest /path/to/ios-runtime.manifest --profile turso --destination native/iphone --json
```

Unless `--profile` is supplied, the selector reads the host project's build
configuration for the iOS release (`prod`, target `ios`), matching the
standard iOS `run_mix`, even when the setup command is invoked from a normal
development shell. A configured TursoEx Ecto repo
selects `turso`, an Ecto SQLite3 repo selects `exqlite`, and no configured
Ecto repo selects `none`. If the configured repos disagree or their adapter
cannot be determined, specify `--profile` explicitly. Inference does not start
the host app or connect to a database; an explicit profile always takes
precedence. If a customized build uses a different release context or
chooses a Repo in runtime-only config, pass the intended profile explicitly.
The supplied manifest must match the selected profile.

The selector checks the manifest layout, profile, OpenSSL version and the
digest and size of every expected artifact before writing. The consumer
accepts stable OpenSSL 3.5 releases from 3.5.9 onward; the producer pins
the source version used for each build. It installs under
`desktop-split-runtime/<manifest SHA-256>/` inside the existing native
directory. Repeating a selection verifies the already staged files. It does
not overwrite the legacy XCFramework or erase any previous packages.

For a new XcodeGen project:

```sh
mix desktop.setup.ios --scaffold-only
mix desktop.setup.ios.runtime --manifest /path/to/ios-runtime.manifest --configure-xcodegen
mix desktop.setup.ios
```

`--configure-xcodegen` changes only the runtime dependency block in an
unchanged desktop_setup-owned scaffold, updates its marker, and can select a
different profile before Xcode generation. It does not edit an existing
`.xcodeproj`. For a handwritten/generated Xcode project, add the printed
framework references to the target as **Do Not Embed** and remove the
legacy framework from the target's link inputs, not from disk. Link the
core and exactly one selected registry, and link only the optional framework
for that profile, if any. `--json` provides the stage root and relative references.

Manifest hashes check package integrity, not publisher authenticity or
runtime behavior. Confirm both device and Simulator links on the desired
profile before using it in an app. The bundled framework remains available
for reverting the Xcode references.

## Update an existing Xcode project

Stage the new trusted package with `--json`; it is verified at a new
immutable path and the old selection is left available. Close any running
builds. In the existing target, replace the old runtime references with
the returned set, keeping all inputs **Do Not Embed**. Rebuild the device and
Simulator variants before removing any rollback copy. Revert to the previous
references if validation fails; the selector does not rewrite a generated
`.pbxproj`.

If the project maintains stable framework references under its own active
runtime directory, use the staged `root` as the complete set. With no build
running, prepare a sibling directory containing the returned frameworks and
manifest, back up the currently active directory, then swap the whole set
into the stable path. Do not overwrite individual artifacts in place or
leave an optional extra framework from the old profile. For repeated
updates under the same profile the target's existing stable references
need no change. Switching between profiles requires explicitly adding,
replacing, or removing the optional database NIF reference. No automatic
activation is performed.
