defmodule Mix.Tasks.Mobile.Setup.Ios do
  @moduledoc "Installer Mix task for elixir-mobile: `mix mobile.setup.ios`"
  use Mix.Task

  alias MobileSetup.{
    IosScaffold,
    IosSplitRuntime,
    RuntimeDistribution,
    SetupAssets,
    TursoScaffold
  }

  @requirements ["app.config"]
  @legacy_runtime_files ~w(liberlang.xcframework SHA256SUMS)

  @shortdoc "Setup elixir-mobile for iOS."
  def run(args) do
    {parsed_args, positional, invalid} =
      OptionParser.parse(args,
        strict: [
          host_project_config: :string,
          task_settings: :string,
          scaffold_only: :boolean,
          assets_manifest: :string,
          runtime_catalog: :string,
          runtime_source: :string
        ]
      )

    if positional != [] or invalid != [] do
      Mix.raise("Unsupported mobile.setup.ios arguments.")
    end

    scaffold_only = parsed_args[:scaffold_only] == true
    manifest = parsed_args[:assets_manifest]
    runtime_options = Keyword.take(parsed_args, [:runtime_catalog, :runtime_source])

    if scaffold_only && runtime_options != [] do
      Mix.raise(
        "--scaffold-only is offline; pass runtime catalog/source options when generating Xcode."
      )
    end

    Owl.IO.puts([Owl.Data.tag("* generating ", :green), "iOS project files"])
    host_project_config = MobileSetup.Util.get_host_project_config(parsed_args)
    native_project_path = Path.join(host_project_config.native_path, "ios")

    distribution? =
      RuntimeDistribution.configured?(host_project_config.current_path, runtime_options)

    if manifest && distribution? do
      Mix.raise("Do not combine --assets-manifest with a configured runtime catalog/source.")
    end

    if manifest && TursoScaffold.turso_profile?(host_project_config.current_path) do
      Mix.raise("Use the verified Turso runtime staging workflow instead of --assets-manifest.")
    end

    assets = legacy_assets!(host_project_config.current_path, manifest, scaffold_only)

    new_scaffold? = not File.exists?(native_project_path)

    if assets != [] and not new_scaffold? do
      SetupAssets.materialize!(native_project_path, assets)
    end

    if new_scaffold? do
      make_native_project_dir(host_project_config)
      copy_xcodegen_files(host_project_config, assets, distribution?)
      prepare_source_files(host_project_config)
      rename_sources_directory(host_project_config)
      IosScaffold.write_marker!(native_project_path)

      if scaffold_only do
        IO.puts(
          "iOS scaffold created without installing tools or downloading runtimes or Carthage dependencies."
        )
      end
    end

    cond do
      scaffold_only and not new_scaffold? ->
        IO.puts("Existing native/ios scaffold left in place in scaffold-only mode.")

      scaffold_only ->
        :ok

      IosScaffold.marker?(native_project_path) ->
        resume_owned_scaffold!(
          host_project_config,
          native_project_path,
          runtime_options,
          manifest
        )

      true ->
        IO.puts(
          "Existing iOS directory has no mobile_setup scaffold marker; skipping scaffold generation."
        )
    end

    :ok
  end

  defp legacy_assets!(_project_root, nil, _scaffold_only), do: []

  defp legacy_assets!(project_root, manifest, true) do
    case SetupAssets.prepare(project_root, manifest, :ios, fn _, _, _ ->
           {:error, :scaffold_only_requires_cached_assets}
         end) do
      {:ok, assets} -> assets
      {:error, reason} -> Mix.raise("Setup asset preparation failed: #{inspect(reason)}")
    end
  end

  defp legacy_assets!(project_root, manifest, false),
    do: SetupAssets.prepare!(project_root, manifest, :ios)

  defp resume_owned_scaffold!(host_project_config, native_project_path, runtime_options, manifest) do
    project_generated? = IosScaffold.xcode_project_generated?(native_project_path)

    case IosScaffold.validate(native_project_path, allow_missing: project_generated?) do
      :ok ->
        unless project_generated? do
          prepare_runtime!(
            host_project_config.current_path,
            native_project_path,
            runtime_options,
            manifest
          )

          validate_selected_runtime!(host_project_config.current_path, native_project_path)
          desktop_install_config() |> prompt_task_settings()
          run_xcodegen(host_project_config)
        end

        IosScaffold.finalize_generated_project!(native_project_path)

      {:error, issue} ->
        Mix.raise(
          "Refusing to resume or remove iOS scaffold files because ownership validation failed: #{inspect(issue)}. Existing files were left in place."
        )
    end
  end

  defp prepare_runtime!(project_root, native_project_path, runtime_options, manifest) do
    manual_split? =
      IosSplitRuntime.selected_in_scaffold?(native_project_path) &&
        not RuntimeDistribution.configured?(project_root, runtime_options)

    if manifest || manual_split? do
      :ok
    else
      case RuntimeDistribution.prepare(:ios, project_root, native_project_path, runtime_options) do
        :ok ->
          :ok

        :not_configured ->
          unless TursoScaffold.turso_profile?(project_root) ||
                   (bundled_legacy_runtime?() && legacy_runtime?(native_project_path)) do
            Mix.raise(
              "No iOS runtime is configured. Pass --runtime-catalog PATH (and optionally --runtime-source DIR for offline assets)."
            )
          end

        {:error, reason} ->
          Mix.raise("Could not prepare the verified iOS runtime: #{inspect(reason)}")
      end
    end
  end

  defp bundled_legacy_runtime? do
    :mobile_setup
    |> :code.priv_dir()
    |> Path.join("xcodegen")
    |> legacy_runtime?()
  end

  defp legacy_runtime?(root) do
    with {:ok, %{type: :directory}} <- File.lstat(Path.join(root, "liberlang.xcframework")),
         {:ok, %{type: :regular}} <-
           File.lstat(Path.join(root, "liberlang.xcframework/Info.plist")) do
      true
    else
      _ -> false
    end
  end

  defp prompt_task_settings(%{client_name: client_name, prompts: [_ | _] = prompts} = task) do
    prompts
    |> Enum.reduce_while({:ok, task}, fn {prompt_key, prompt_settings}, {:ok, acc} ->
      case prompt_task_setting(prompt_settings, client_name) do
        {:error, message} ->
          Owl.IO.puts([Owl.Data.tag("#{client_name}: #{message}", :yellow)])

          {:halt, {:error, acc}}

        result ->
          settings = Map.get(acc, :settings, %{})
          updated_settings = Map.put(settings, prompt_key, result)

          {:cont, {:ok, Map.put(acc, :settings, updated_settings)}}
      end
    end)
  end

  defp prompt_task_setting(%{ignore: true}, _client_name), do: true

  defp prompt_task_setting(%{type: :confirm, label: label} = task, client_name) do
    if Owl.IO.confirm(message: "#{client_name}: #{label}", default: true) do
      if is_function(task[:on_yes]), do: apply(task[:on_yes], [])
    else
      if is_function(task[:on_no]), do: apply(task[:on_no], [])
    end
  end

  defp prompt_task_setting(
         %{type: :multiselect, label: label, options: options, default: default} = task,
         client_name
       ) do
    default_label = Map.get(task, :default_label, inspect(default))

    case Owl.IO.multiselect(options,
           label:
             "#{client_name}: #{label} (Space-delimited, leave blank for default: #{default_label})"
         ) do
      [] ->
        default || []

      result ->
        result
    end
  end

  defp prompt_task_setting(_task, _client_name), do: nil

  def desktop_install_config,
    do: %{
      client_name: "SwiftUI",
      prompts: [
        install_xcodegen: %{
          type: :confirm,
          label:
            "Xcodegen is required to generate an Xcode project for your app. Would you like to install it?",
          ignore: System.find_executable("xcodegen") != nil,
          on_yes: &install_xcodegen/0,
          on_no: &skip_swiftui_install/0
        },
        install_carthage: %{
          type: :confirm,
          label:
            "Carthage is required to setup an Xcode project for your app. Would you like to install it?",
          ignore: System.find_executable("carthage") != nil,
          on_yes: &install_carthage/0,
          on_no: &skip_carthage_install/0
        }
      ]
    }

  defp install_xcodegen do
    cond do
      # Install with Mint
      System.find_executable("mint") ->
        status_message("running", "mint install yonaskolb/xcodegen")
        System.cmd("mint", ["install", "yonaskolb/xcodegen"])
        true

      # Install with Homebrew
      System.find_executable("brew") ->
        status_message("running", "brew install xcodegen")
        System.cmd("brew", ["install", "xcodegen"])
        true

      # Clone from GitHub (fallback)
      true ->
        File.mkdir_p("_build/tmp/xcodegen")
        status_message("running", "git clone https://github.com/yonaskolb/XcodeGen.git")

        System.cmd("git", [
          "clone",
          "https://github.com/yonaskolb/XcodeGen.git",
          "_build/tmp/xcodegen"
        ])

        true
    end
  end

  defp install_carthage do
    cond do
      # Install with Homebrew
      System.find_executable("brew") ->
        status_message("running", "brew install carthage")
        System.cmd("brew", ["install", "carthage"])
        true

      # Clone from GitHub (fallback)
      true ->
        skip_carthage_install()

        true
    end
  end

  defp make_native_project_dir(%{native_path: native_path}) do
    native_path
    |> Path.join("ios")
    |> File.mkdir_p!()
  end

  defp copy_xcodegen_files(
         %{native_path: native_path, current_path: current_path},
         assets,
         distribution?
       ) do
    priv_dir = :code.priv_dir(:mobile_setup)
    native_project_dir = Path.join(native_path, "ios")
    xcodegen_path = Path.join(priv_dir, "xcodegen")

    omissions =
      if distribution? || TursoScaffold.turso_profile?(current_path) do
        Enum.map(@legacy_runtime_files, &%{path: &1})
      else
        []
      end

    SetupAssets.copy_template!(xcodegen_path, native_project_dir, assets ++ omissions)
    SetupAssets.materialize!(native_project_dir, assets)
    MobileSetup.RuntimeConfig.copy_ios_files!(native_project_dir)
  end

  defp prepare_source_files(
         %{app_namespace: app_namespace, native_path: native_path} = host_project_config
       ) do
    sources_path = Path.join(native_path, "ios/TemplateApp")

    sources_path
    |> File.ls!()
    |> Enum.map(&Path.join(sources_path, &1))
    |> Enum.filter(&(not File.dir?(&1)))
    |> Enum.concat([Path.join(sources_path, "/../run_mix")])
    |> Enum.map(&maybe_rename_file(&1, app_namespace))
    |> Enum.map(&prepare_source_file(&1, host_project_config))
  end

  defp prepare_source_file(source_file, task_settings) do
    body =
      source_file
      |> File.read!()
      |> String.replace("TemplateApp", task_settings.app_namespace)
      |> String.replace("template_app", task_settings.app_name)

    File.write!(source_file, body)
  end

  defp maybe_rename_file(source_file, app_namespace) do
    basename = Path.basename(source_file)

    if String.contains?(basename, "TemplateApp") do
      dirname = Path.dirname(source_file)
      new_path = Path.join(dirname, String.replace(basename, "TemplateApp", app_namespace))

      File.rename(source_file, new_path)

      new_path
    else
      source_file
    end
  end

  defp rename_sources_directory(%{app_namespace: app_namespace, native_path: native_path}) do
    sources_path = Path.join(native_path, "ios/TemplateApp")
    basename = Path.basename(sources_path)
    dirname = Path.dirname(sources_path)
    new_sources_path = Path.join(dirname, String.replace(basename, "TemplateApp", app_namespace))

    File.rename(sources_path, new_sources_path)
  end

  defp validate_selected_runtime!(project_root, native_project_path) do
    cond do
      TursoScaffold.turso_profile?(project_root) ->
        case TursoScaffold.validate_ios_runtime(native_project_path) do
          :ok -> :ok
          {:error, reason} -> Mix.raise(reason)
        end

      IosSplitRuntime.selected_in_scaffold?(native_project_path) ->
        case IosSplitRuntime.validate_scaffold(native_project_path) do
          :ok -> :ok
          {:error, reason} -> Mix.raise("Invalid staged iOS split runtime: #{inspect(reason)}")
        end

      true ->
        :ok
    end
  end

  defp run_xcodegen(%{app_namespace: app_namespace, native_path: native_path}) do
    native_project_path = Path.join(native_path, "ios")
    targets = []

    desktop_ios = "iOS"
    desktop_macos = if "macOS" in targets, do: "macOS", else: ""
    desktop_tvos = if "tvOS (Experimental)" in targets, do: "tvOS", else: ""

    desktop_watchos_include_path =
      if "watchOS" in targets, do: "project_watchos.yml", else: "skip_spec.yml"

    xcodegen_env = [
      {"DESKTOP_APP_NAME", app_namespace},
      {"DESKTOP_BUNDLE_IDENTIFIER", "com.example.#{app_namespace}"},
      {"DESKTOP_IOS", desktop_ios},
      {"DESKTOP_MACOS", desktop_macos},
      {"DESKTOP_TVOS", desktop_tvos},
      {"DESKTOP_WATCHOS_INCLUDE_PATH", desktop_watchos_include_path}
    ]

    if File.exists?("_build/tmp/xcodegen") do
      xcodegen_spec_path = Path.join(native_project_path, "project.yml")

      bootstrap_carthage_dependencies!(native_project_path)

      run_command!("swift", ["run", "xcodegen", "generate", "-s", xcodegen_spec_path],
        cd: "_build/tmp/xcodegen",
        env: xcodegen_env
      )
    else
      bootstrap_carthage_dependencies!(native_project_path)

      run_command!("xcodegen", ["generate"], cd: native_project_path, env: xcodegen_env)
    end
  end

  defp bootstrap_carthage_dependencies!(native_project_path) do
    carthage_options = ["--platform", "iOS", "--use-xcframeworks"]

    run_command!("carthage", ["bootstrap", "--no-build" | carthage_options],
      cd: native_project_path
    )

    MobileSetup.IosCarthage.patch_zipfoundation_checkout!(native_project_path)

    run_command!("carthage", ["build" | carthage_options], cd: native_project_path)
  end

  defp run_command!(command, args, options) do
    case System.cmd(command, args, Keyword.put(options, :stderr_to_stdout, true)) do
      {output, 0} ->
        if output != "", do: IO.write(output)
        :ok

      {output, status} ->
        raise "#{command} failed with exit status #{status}: #{output}"
    end
  end

  defp status_message(label, message) do
    formatted_message = IO.ANSI.green() <> "* #{label} " <> IO.ANSI.reset() <> message

    IO.puts(formatted_message)
  end

  defp skip_swiftui_install do
    {:error,
     "Skipping Xcode project generation due to missing Xcodegen installation. Please create one manually at native/ios."}
  end

  defp skip_carthage_install do
    {:error, "Skipping install Carthage. Please install Carthage yourself"}
  end
end
