defmodule Mix.Tasks.Desktop.Setup.Ios do
  @moduledoc "Installer Mix task for ElixirDesktop: `mix desktop.setup.ios`"
  use Mix.Task

  alias DesktopSetup.{IosScaffold, SetupAssets}

  @requirements ["app.config"]

  @shortdoc "Setup ElixirDesktop for iOS."
  def run(args) do
    {parsed_args, positional, invalid} =
      OptionParser.parse(args,
        strict: [
          host_project_config: :string,
          task_settings: :string,
          scaffold_only: :boolean,
          assets_manifest: :string
        ]
      )

    if positional != [] or invalid != [] do
      Mix.raise("Unsupported desktop.setup.ios arguments.")
    end

    scaffold_only = parsed_args[:scaffold_only] == true
    Owl.IO.puts([Owl.Data.tag("* generating ", :green), "iOS project files"])
    host_project_config = DesktopSetup.Util.get_host_project_config(parsed_args)
    native_project_path = Path.join(host_project_config.native_path, "ios")
    manifest = parsed_args[:assets_manifest]

    if manifest && DesktopSetup.TursoScaffold.turso_profile?(host_project_config.current_path) do
      Mix.raise("Use the verified Turso runtime staging workflow instead of --assets-manifest.")
    end

    assets = SetupAssets.prepare!(host_project_config.current_path, manifest, :ios)

    if assets != [] and File.exists?(native_project_path) do
      SetupAssets.materialize!(native_project_path, assets)
    end

    cond do
      not File.exists?(native_project_path) ->
        if not scaffold_only, do: desktop_install_config() |> prompt_task_settings()
        make_native_project_dir(host_project_config)
        copy_xcodegen_files(host_project_config, assets)
        prepare_source_files(host_project_config)
        rename_sources_directory(host_project_config)

        if scaffold_only do
          IosScaffold.write_marker!(native_project_path)

          IO.puts(
            "iOS scaffold created without installing tools or fetching Carthage dependencies."
          )
        else
          run_xcodegen(host_project_config, %{})
          ensure_xcode_project!(native_project_path)
          remove_xcodegen_files(native_project_path)
        end

      scaffold_only ->
        IO.puts("Existing native/ios scaffold left in place in scaffold-only mode.")

      IosScaffold.marker?(native_project_path) ->
        resume_owned_scaffold!(host_project_config, native_project_path)

      true ->
        IO.puts(
          "Existing iOS directory has no desktop_setup scaffold marker; skipping scaffold generation."
        )
    end

    :ok
  end

  defp resume_owned_scaffold!(host_project_config, native_project_path) do
    project_generated? = xcode_project_generated?(native_project_path)

    case IosScaffold.validate(native_project_path, allow_missing: project_generated?) do
      :ok ->
        if project_generated? do
          IosScaffold.finalize_generated_project!(native_project_path)
        else
          desktop_install_config() |> prompt_task_settings()
          run_xcodegen(host_project_config, %{})
          IosScaffold.finalize_generated_project!(native_project_path)
        end

      {:error, issue} ->
        Mix.raise(
          "Refusing to resume or remove iOS scaffold files because ownership validation failed: #{inspect(issue)}. Existing files were left in place."
        )
    end
  end

  defp xcode_project_generated?(native_project_path) do
    IosScaffold.xcode_project_generated?(native_project_path)
  end

  defp ensure_xcode_project!(native_project_path) do
    unless xcode_project_generated?(native_project_path) do
      Mix.raise(
        "XcodeGen returned success but no .xcodeproj was created; scaffold specifications were retained."
      )
    end

    :ok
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
    |> File.mkdir_p()
  end

  defp copy_xcodegen_files(%{native_path: native_path, current_path: current_path}, assets) do
    priv_dir = :code.priv_dir(:desktop_setup)
    native_project_dir = Path.join(native_path, "ios")
    xcodegen_path = Path.join(priv_dir, "xcodegen")

    SetupAssets.copy_template!(xcodegen_path, native_project_dir, assets)
    SetupAssets.materialize!(native_project_dir, assets)
    DesktopSetup.RuntimeConfig.copy_ios_files!(native_project_dir)

    if DesktopSetup.TursoScaffold.turso_profile?(current_path) do
      File.rm_rf!(Path.join(native_project_dir, "liberlang.xcframework"))
      File.rm_rf!(Path.join(native_project_dir, "SHA256SUMS"))

      IO.puts(
        "Turso profile detected; the default Erlang runtime was omitted. Add a TursoEx-enabled iOS runtime before generating the Xcode project."
      )
    end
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

  defp run_xcodegen(
         %{app_namespace: app_namespace, native_path: native_path},
         _
       ) do
    native_project_path = Path.join(native_path, "ios")
    project_root = Path.dirname(native_path)

    cond do
      DesktopSetup.IosSplitRuntime.selected_in_scaffold?(native_project_path) ->
        case DesktopSetup.IosSplitRuntime.validate_scaffold(native_project_path) do
          :ok -> :ok
          {:error, reason} -> Mix.raise("Invalid staged iOS split runtime: #{inspect(reason)}")
        end

      DesktopSetup.TursoScaffold.turso_profile?(project_root) ->
        case DesktopSetup.TursoScaffold.validate_ios_runtime(native_project_path) do
          :ok -> :ok
          {:error, reason} -> Mix.raise(reason)
        end

      true ->
        :ok
    end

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

    DesktopSetup.IosCarthage.patch_zipfoundation_checkout!(native_project_path)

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

  defp remove_xcodegen_files(client_path) do
    ["base_spec.yml", "project_watchos.yml", "project.yml", "skip_spec.yml"]
    |> Enum.each(&File.rm!(Path.join(client_path, &1)))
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
