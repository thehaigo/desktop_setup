defmodule DesktopSetup.Devex.Deploy do
  @moduledoc false

  alias DesktopSetup.Devex.{CommandRunner, DeployProfile}

  @switches [
    app: [:string, :keep],
    os: [:string, :keep],
    env: [:string, :keep],
    action: [:string, :keep],
    output: [:string, :keep],
    artifact: [:string, :keep],
    sha256: [:string, :keep],
    confirm_upload: [:string, :keep],
    plan: [:boolean, :keep]
  ]

  # Inspect the top-level bundle only. Do not unpack the archive to disk.
  @ipa_identity ~S"""
  import plistlib, re, sys, zipfile
  with zipfile.ZipFile(sys.argv[1]) as archive:
      matches = [i for i in archive.infolist() if re.fullmatch(r"Payload/[^/]+\.app/Info\.plist", i.filename)]
      if len(matches) != 1 or matches[0].file_size > 1024 * 1024:
          sys.exit(1)
      info = plistlib.loads(archive.read(matches[0]))
      if info.get("CFBundlePackageType") != "APPL":
          sys.exit(1)
      print(info["CFBundleIdentifier"])
  """

  # Never pass through an Xcode configured upload destination from a build.
  @export_options ~S"""
  import plistlib, sys
  with open(sys.argv[1], "rb") as source:
      raw = source.read(1024 * 1024 + 1)
  if len(raw) > 1024 * 1024:
      sys.exit(1)
  options = plistlib.loads(raw)
  if options.get("destination", "export") != "export":
      sys.exit(1)
  if options.get("method") not in ("app-store", "app-store-connect"):
      sys.exit(1)
  options["destination"] = "export"
  with open(sys.argv[2], "xb") as target:
      plistlib.dump(options, target)
  """

  def execute(args, cwd, runner \\ &run_tool/2) do
    with {:ok, options} <- parse(args),
         name = Enum.join([options[:app], options[:os], options[:env]], "-"),
         {:ok, profile} <- DeployProfile.read(cwd, name, options[:os]),
         {:ok, result} <- dispatch(options, cwd, name, profile, runner) do
      {:ok,
       Map.merge(result, %{
         "profile" => name,
         "app_id" => profile["app_id"],
         "configured_api_base_url" => profile["api_base_url"]
       })}
    end
  end

  defp parse(args) do
    case OptionParser.parse(args, strict: @switches) do
      {opts, [], []} ->
        with true <- length(opts) == length(Enum.uniq_by(opts, &elem(&1, 0))),
             app when is_binary(app) <- opts[:app],
             true <- Regex.match?(~r/^[a-z][a-z0-9_]{0,59}$/, app),
             true <- opts[:os] in ["ios", "android"],
             true <- opts[:env] in ["stg", "prd"],
             true <- opts[:action] in ["build", "upload"],
             :ok <- required_options(opts) do
          {:ok, opts}
        else
          {:error, _} = error ->
            error

          _ ->
            {:error, "Specify --app NAME --os ios|android --env stg|prd --action build|upload."}
        end

      _ ->
        {:error, "Unknown or malformed desktop.deploy options."}
    end
  end

  defp required_options(opts) do
    case {opts[:action], opts[:output], opts[:artifact], opts[:sha256], opts[:confirm_upload]} do
      {"build", dir, nil, nil, nil} when is_binary(dir) and dir != "" ->
        :ok

      {"upload", nil, path, hash, confirmation} when is_binary(path) and path != "" ->
        if opts[:plan] == true or
             (is_binary(hash) and Regex.match?(~r/^[a-f0-9]{64}$/, hash) and
                confirmation == Enum.join([opts[:app], opts[:os], opts[:env]], "-")) do
          :ok
        else
          {:error, "Upload requires --sha256 and --confirm-upload matching the exact profile."}
        end

      _ ->
        {:error, "Build requires --output DIR; upload requires --artifact FILE."}
    end
  end

  defp dispatch(opts, cwd, name, profile, runner) do
    case opts[:action] do
      "build" -> build(opts, cwd, name, profile, runner)
      "upload" -> upload(opts, cwd, profile, runner)
    end
  end

  defp build(opts, cwd, name, profile, runner) do
    output = Path.expand(opts[:output], cwd)

    with {:ok, steps, artifact} <- build_steps(opts[:os], cwd, output, profile),
         :ok <- absent(output, "Output directory already exists.") do
      if opts[:plan] do
        {:ok, %{"status" => "planned", "steps" => Enum.map(steps, &elem(&1, 0))}}
      else
        build_in_workspace(opts, cwd, name, profile, runner, output, steps, artifact)
      end
    end
  end

  defp build_in_workspace(opts, cwd, name, profile, runner, output, steps, artifact) do
    lock = Path.join(cwd, ".desktop-deploy-lock")

    case File.mkdir(lock) do
      :ok ->
        try do
          build_locked(opts, cwd, name, profile, runner, output, steps, artifact)
        after
          File.rmdir(lock)
        end

      _ ->
        {:error, "Cannot reserve the deployment workspace; another build may be running."}
    end
  end

  defp build_locked(opts, cwd, name, profile, runner, output, steps, artifact) do
    with :ok <- pin_workspace(cwd, name, profile),
         :ok <- mkdir_private(output),
         :ok <- run_build_steps(steps, name, profile, runner),
         {:ok, built} <- built_artifact(artifact),
         {:ok, size} <- regular_artifact(built),
         saved = Path.join(output, "app" <> extension(opts[:os])),
         :ok <- copy_new(built, saved, size),
         :ok <- inspect_artifact(opts[:os], saved, profile, cwd, runner),
         {:ok, hash} <- digest(saved) do
      {:ok, %{"status" => "built", "artifact" => saved, "sha256" => hash}}
    end
  end

  defp build_steps("ios", cwd, output, profile) do
    with %{"xcode_project" => project, "scheme" => scheme, "export_options" => options} <- profile,
         {:ok, project} <- workspace_path(cwd, project),
         {:ok, options} <- workspace_path(cwd, options),
         true <- String.trim(scheme) != "" and not String.starts_with?(scheme, "-"),
         selector when not is_nil(selector) <- xcode_selector(project) do
      archive = Path.join(output, "app.xcarchive")
      export = Path.join(output, "export")
      local_options = Path.join(output, "ExportOptions.plist")

      {:ok,
       [
         {"App Store export options (export only)", "python3",
          ["-I", "-c", @export_options, options, local_options], cwd},
         {"xcode archive", "xcodebuild",
          [
            selector,
            project,
            "-scheme",
            scheme,
            "-configuration",
            "Release",
            "-destination",
            "generic/platform=iOS",
            "-derivedDataPath",
            Path.join(output, "derived-data"),
            "-archivePath",
            archive,
            "archive"
          ], cwd},
         {"xcode export", "xcodebuild",
          [
            "-exportArchive",
            "-archivePath",
            archive,
            "-exportPath",
            export,
            "-exportOptionsPlist",
            local_options
          ], cwd}
       ], {:ipa, export}}
    else
      _ ->
        {:error,
         "iOS build requires xcode_project, scheme and export_options within the workspace."}
    end
  end

  defp build_steps("android", cwd, _output, profile) do
    with %{"gradle_task" => task, "aab_path" => artifact} <- profile,
         true <- Regex.match?(~r/^(?::[A-Za-z][A-Za-z0-9_]*)*:bundle[A-Za-z0-9_]*Release$/, task),
         true <-
           String.starts_with?(artifact, "native/android/") and Path.extname(artifact) == ".aab",
         {:ok, artifact} <- workspace_path(cwd, artifact),
         {:ok, wrapper} <- workspace_path(cwd, "native/android/gradlew"),
         :ok <- absent(artifact, "Expected AAB already exists; move it before rebuilding.") do
      {:ok,
       [
         {"gradle bundle", wrapper,
          [task, "--no-daemon", "--no-build-cache", "--rerun-tasks", "--console=plain"],
          Path.dirname(wrapper)}
       ], {:aab, artifact}}
    else
      {:error, _} = error ->
        error

      _ ->
        {:error,
         "Android build requires a Gradle release bundle task and an aab_path under native/android."}
    end
  end

  defp xcode_selector(path) do
    case Path.extname(path) do
      ".xcodeproj" -> "-project"
      ".xcworkspace" -> "-workspace"
      _ -> nil
    end
  end

  defp built_artifact({:aab, path}), do: {:ok, path}

  defp built_artifact({:ipa, dir}) do
    case File.ls(dir) do
      {:ok, names} ->
        case Enum.filter(names, &(Path.extname(&1) == ".ipa")) do
          [name] -> {:ok, Path.join(dir, name)}
          _ -> {:error, "Expected exactly one exported IPA."}
        end

      _ ->
        {:error, "Expected one exported IPA; the export directory was not readable."}
    end
  end

  defp run_build_steps(steps, name, profile, runner) do
    # Native build phases already invoke run_mix; don't build it a second time.
    env = [
      "-u",
      "MIX_BUILD_PATH",
      "-u",
      "MIX_BUILD_ROOT",
      "-u",
      "MIX_DEPS_PATH",
      "-u",
      "CARGO_TARGET_DIR",
      "MIX_ENV=prod",
      "DESKTOP_DEPLOY_PROFILE=#{name}",
      "DESKTOP_DEPLOY_APP_ID=#{profile["app_id"]}",
      "DESKTOP_DEPLOY_API_BASE_URL=#{profile["api_base_url"]}",
      "NANA_API_BASE_URL=#{profile["api_base_url"]}"
    ]

    Enum.reduce_while(steps, :ok, fn {stage, executable, args, cwd}, _ ->
      case tool(runner, stage, "/usr/bin/env", env ++ [executable | args], cwd) do
        {:ok, _} -> {:cont, :ok}
        error -> {:halt, error}
      end
    end)
  end

  defp pin_workspace(cwd, name, profile) do
    marker = Path.join(cwd, ".desktop-deploy-profile")
    fingerprint = Base.encode16(:crypto.hash(:sha256, :erlang.term_to_binary({name, profile})))
    expected = fingerprint <> "\n"

    case File.lstat(marker) do
      {:ok, %{type: :regular, size: 65}} ->
        case File.read(marker) do
          {:ok, ^expected} ->
            :ok

          _ ->
            {:error,
             "This build checkout is pinned to a different deployment profile or configuration."}
        end

      {:error, :enoent} ->
        patterns = [
          "_build/ios_prod",
          "_build/android_prod",
          "native/ios/*/app.zip",
          "native/android/.gradle",
          "native/android/app/build",
          "native/android/app/src/main/assets/app.zip"
        ]

        if Enum.any?(patterns, &(Path.wildcard(Path.join(cwd, &1)) != [])) do
          {:error, "Use a fresh dedicated checkout without previous native release build output."}
        else
          case File.write(marker, expected, [:exclusive]) do
            :ok -> :ok
            _ -> {:error, "Cannot pin the build checkout to the selected profile."}
          end
        end

      _ ->
        {:error, "Invalid deployment workspace marker."}
    end
  end

  defp upload(opts, cwd, profile, runner) do
    path = Path.expand(opts[:artifact], cwd)
    os = opts[:os]

    with true <- Path.extname(path) == extension(os),
         {:ok, size} <- regular_artifact(path) do
      if opts[:plan] do
        {:ok, %{"status" => "planned", "steps" => upload_steps(os)}}
      else
        with_upload_file(path, os, size, opts[:sha256], profile, runner)
      end
    else
      false -> {:error, "Artifact extension does not match the requested platform."}
      error -> error
    end
  end

  defp upload_steps("ios"),
    do: [
      "verify artifact digest and bundle ID",
      "App Store Connect validate",
      "App Store Connect upload"
    ]

  defp upload_steps("android"),
    do: ["verify artifact digest, package ID and signature", "Google Play internal draft upload"]

  defp with_upload_file(path, os, size, expected, profile, runner) do
    dir =
      Path.join(
        System.tmp_dir!(),
        "desktop-deploy-" <> Base.url_encode64(:crypto.strong_rand_bytes(18), padding: false)
      )

    with :ok <- mkdir_private(dir) do
      try do
        staged = Path.join(dir, "app" <> extension(os))

        with :ok <- copy_new(path, staged, size),
             :ok <- verify_digest(staged, expected),
             :ok <- inspect_artifact(os, staged, profile, dir, runner),
             :ok <- upload_to_store(os, staged, expected, profile, dir, runner) do
          {:ok,
           %{"status" => "uploaded", "sha256" => expected, "store_processing_verified" => false}}
        end
      after
        File.rm_rf(dir)
      end
    end
  end

  defp inspect_artifact("ios", path, profile, cwd, runner) do
    with {:ok, observed} <-
           tool(
             runner,
             "IPA bundle inspection",
             "python3",
             ["-I", "-c", @ipa_identity, path],
             cwd
           ),
         :ok <- check_id(observed, profile) do
      :ok
    end
  end

  defp inspect_artifact("android", path, profile, cwd, runner) do
    with {:ok, _} <-
           tool(
             runner,
             "bundletool validation",
             "bundletool",
             ["validate", "--bundle=#{path}"],
             cwd
           ),
         {:ok, observed} <-
           tool(
             runner,
             "AAB package inspection",
             "bundletool",
             ["dump", "manifest", "--bundle=#{path}", "--xpath=/manifest/@package"],
             cwd
           ),
         :ok <- check_id(observed, profile),
         {:ok, signature} <-
           tool(
             runner,
             "AAB signature validation",
             "jarsigner",
             ["-J-Duser.language=en", "-J-Duser.country=US", "-verify", "-strict", path],
             cwd,
             [0, 4]
           ),
         true <-
           output_has_line?(signature, ["jar verified.", "jar verified, with signer errors."]) and
             not String.contains?(signature, "unsigned entries") do
      :ok
    else
      false -> {:error, "AAB is not verifiably signed or contains unsigned entries."}
      error -> error
    end
  end

  defp output_has_line?(text, expected),
    do: Enum.any?(String.split(text, "\n"), &(String.trim(&1) in expected))

  defp check_id(output, profile) do
    if String.trim(output) == profile["app_id"],
      do: :ok,
      else: {:error, "Artifact app identifier does not match the selected profile."}
  end

  defp upload_to_store("ios", staged, expected, _profile, cwd, runner) do
    key = System.get_env("ASC_KEY_ID", "")
    issuer = System.get_env("ASC_ISSUER_ID", "")

    with true <-
           Regex.match?(~r/^[A-Z0-9]{10}$/, key) and
             Regex.match?(~r/^[0-9a-fA-F]{8}(?:-[0-9a-fA-F]{4}){3}-[0-9a-fA-F]{12}$/, issuer),
         args = ["-f", staged, "-t", "ios", "--apiKey", key, "--apiIssuer", issuer],
         {:ok, _} <-
           tool(
             runner,
             "App Store Connect validation",
             "xcrun",
             ["altool", "--validate-app" | args],
             cwd
           ),
         :ok <- verify_digest(staged, expected),
         {:ok, _} <-
           tool(
             runner,
             "App Store Connect upload",
             "xcrun",
             ["altool", "--upload-app" | args],
             cwd
           ) do
      :ok
    else
      false ->
        {:error, "Set ASC_KEY_ID and ASC_ISSUER_ID and configure the altool key separately."}

      error ->
        error
    end
  end

  defp upload_to_store("android", staged, expected, profile, cwd, runner) do
    credentials = System.get_env("PLAY_SERVICE_ACCOUNT_FILE", "")

    with true <- Path.type(credentials) == :absolute and File.regular?(credentials),
         :ok <- verify_digest(staged, expected),
         # A clean environment and private cwd prevent inherited SUPPLY_*
         # options, .env or project Fastlane defaults from promoting a release.
         {:ok, _} <-
           tool(
             runner,
             "Google Play internal draft upload",
             "/usr/bin/env",
             ["-i" | uploader_environment()] ++
               [
                 "fastlane",
                 "supply",
                 "--aab",
                 staged,
                 "--json_key",
                 credentials,
                 "--package_name",
                 profile["app_id"],
                 "--track",
                 "internal",
                 "--release_status",
                 "draft",
                 "--skip_upload_apk",
                 "true",
                 "--skip_upload_metadata",
                 "true",
                 "--skip_upload_images",
                 "true",
                 "--skip_upload_screenshots",
                 "true",
                 "--skip_upload_changelogs",
                 "true"
               ],
             cwd
           ) do
      :ok
    else
      false -> {:error, "Set PLAY_SERVICE_ACCOUNT_FILE to an absolute credentials file path."}
      error -> error
    end
  end

  defp uploader_environment do
    values =
      for key <- ~w(HOME PATH LANG JAVA_HOME),
          value = System.get_env(key),
          value,
          do: "#{key}=#{value}"

    ["FASTLANE_SKIP_UPDATE_CHECK=1", "FASTLANE_OPT_OUT_USAGE=1" | values]
  end

  defp tool(runner, stage, executable, args, cwd, statuses \\ [0]) do
    capture? =
      stage in ["IPA bundle inspection", "AAB package inspection", "AAB signature validation"]

    command = %{executable: executable, args: args, cwd: cwd, capture_output?: capture?}

    case runner.(command, 1800) do
      {:ok, status, output} when is_binary(output) ->
        if status in statuses,
          do: {:ok, output},
          else: {:error, "#{stage} failed (exit #{status})."}

      _ ->
        {:error,
         "#{stage} could not complete; inspect tool availability and credentials separately."}
    end
  end

  defp run_tool(%{capture_output?: true} = command, timeout) do
    case CommandRunner.run_capture_bounded(command, timeout, 256, 65_536) do
      {:ok, code, output, %{"truncated" => false}} -> {:ok, code, output}
      _ -> {:error, :capture_failed}
    end
  end

  defp run_tool(command, timeout), do: CommandRunner.run_quiet(command, timeout)

  defp workspace_path(cwd, path) do
    parts = Path.split(path)

    if Path.type(path) == :relative and parts != [] and
         Enum.all?(parts, &(&1 not in [".", ".."] and not String.starts_with?(&1, "~"))) and
         no_symlink?(cwd, parts) do
      {:ok, Path.join(cwd, path)}
    else
      {:error, "Workspace paths must be relative and must not traverse symlinks."}
    end
  end

  defp no_symlink?(_cwd, []), do: true

  defp no_symlink?(cwd, [part | rest]) do
    path = Path.join(cwd, part)

    case File.lstat(path) do
      {:ok, %{type: :symlink}} -> false
      {:ok, _} -> no_symlink?(path, rest)
      {:error, :enoent} -> true
      _ -> false
    end
  end

  defp extension("ios"), do: ".ipa"
  defp extension("android"), do: ".aab"

  defp regular_artifact(path) do
    case File.lstat(path) do
      {:ok, %{type: :regular, size: size}} when size > 0 -> {:ok, size}
      _ -> {:error, "Artifact must be a nonempty regular file, not a symlink."}
    end
  end

  defp absent(path, message) do
    if File.lstat(path) == {:error, :enoent}, do: :ok, else: {:error, message}
  end

  defp mkdir_private(path) do
    with :ok <- File.mkdir(path), :ok <- File.chmod(path, 0o700) do
      :ok
    else
      _ ->
        {:error,
         "Cannot create private output directory; parent must exist and output must not exist."}
    end
  end

  defp copy_new(source, destination, size) do
    with :ok <- absent(destination, "Destination artifact already exists."),
         {:ok, ^size} <- File.copy(source, destination),
         {:ok, ^size} <- regular_artifact(destination),
         :ok <- File.chmod(destination, 0o400) do
      :ok
    else
      _ -> {:error, "Could not stage the artifact."}
    end
  end

  defp verify_digest(path, expected) do
    case digest(path) do
      {:ok, ^expected} -> :ok
      _ -> {:error, "Artifact SHA-256 does not match; upload blocked."}
    end
  end

  defp digest(path) do
    result =
      path
      |> File.stream!(65_536)
      |> Enum.reduce(:crypto.hash_init(:sha256), &:crypto.hash_update(&2, &1))
      |> :crypto.hash_final()
      |> Base.encode16(case: :lower)

    {:ok, result}
  rescue
    _ -> {:error, "Could not read the artifact digest."}
  end
end
