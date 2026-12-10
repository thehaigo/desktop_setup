defmodule Mix.Tasks.Mobile.Setup.Android do
  @moduledoc "Installer Mix task for elixir-mobile: `mix mobile.setup.android`"
  use Mix.Task

  alias MobileSetup.SetupAssets

  @requirements ["app.config"]

  @shortdoc "Setup elixir-mobile for Android."
  def run(args) do
    {parsed_args, positional, invalid} =
      OptionParser.parse(args,
        strict: [host_project_config: :string, task_settings: :string, assets_manifest: :string]
      )

    if positional != [] or invalid != [] do
      Mix.raise("Unsupported mobile.setup.android arguments.")
    end

    host_project_config = MobileSetup.Util.get_host_project_config(parsed_args)
    native_project_path = Path.join(host_project_config.native_path, "android")
    manifest = parsed_args[:assets_manifest]

    case MobileSetup.AndroidNifAssets.read_profile(host_project_config.current_path) do
      {:ok, nif_profile} ->
        Owl.IO.puts([Owl.Data.tag("* generating ", :green), "Android project files"])

        if manifest && nif_profile == :turso_ex do
          Mix.raise(
            "Use the verified Turso runtime staging workflow instead of --assets-manifest."
          )
        end

        assets = SetupAssets.prepare!(host_project_config.current_path, manifest, :android)

        if !File.exists?(native_project_path) do
          make_native_project_dir(host_project_config)
          copy_android_files(host_project_config, nif_profile, assets)
          prepare_source_files(host_project_config)
          rename_sources_directory(host_project_config)
        else
          SetupAssets.materialize!(native_project_path, assets)
          IO.puts("Android Project already created, skipping scaffold generation.")
        end

        :ok

      {:error, message} ->
        Mix.raise(message)
    end
  end

  defp make_native_project_dir(%{native_path: native_path}) do
    native_path
    |> Path.join("android")
    |> File.mkdir_p()
  end

  defp copy_android_files(%{native_path: native_path}, nif_profile, assets) do
    priv_dir = :code.priv_dir(:mobile_setup)
    native_project_dir = Path.join(native_path, "android")
    android_sample_path = Path.join(priv_dir, "android_sample")

    SetupAssets.copy_template!(android_sample_path, native_project_dir, assets)
    SetupAssets.materialize!(native_project_dir, assets)
    MobileSetup.RuntimeConfig.copy_android_files!(native_project_dir)

    case MobileSetup.AndroidNifAssets.apply_profile(nif_profile, native_project_dir) do
      :ok -> :ok
      {:error, message} -> Mix.raise(message)
    end
  end

  defp prepare_source_files(%{native_path: native_path} = host_project_config) do
    sources_path = Path.join(native_path, "android/")

    [
      "app/src/androidTest/java/com/example/template_app",
      "app/src/androidTest/java/com/example/template_app/ExampleInstrumentedTest.kt",
      "app/src/main/cpp/CMakeLists.txt",
      "app/src/main/cpp/native-lib.cpp",
      "app/src/main/java/com/example/template_app",
      "app/src/main/java/com/example/template_app/Bridge.kt",
      "app/src/main/java/com/example/template_app/LiveViewRecovery.kt",
      "app/src/main/java/com/example/template_app/MainActivity.kt",
      "app/src/main/java/com/example/template_app/MobilePluginRegistry.kt",
      "app/src/main/java/com/example/template_app/MobilePlugins.kt",
      "app/src/main/java/com/example/template_app/SafeZipExtractor.kt",
      "app/src/main/res/values/strings.xml",
      "app/src/main/res/values/themes.xml",
      "app/src/main/res/values-night/themes.xml",
      "app/src/main/AndroidManifest.xml",
      "app/src/test/java/com/example/template_app",
      "app/src/test/java/com/example/template_app/ExampleUnitTest.kt",
      "app/build.gradle",
      "settings.gradle"
    ]
    |> Enum.map(&Path.join(sources_path, &1))
    |> Enum.filter(&(not File.dir?(&1)))
    |> Enum.concat([Path.join(sources_path, "app/run_mix")])
    |> Enum.map(&prepare_source_file(&1, host_project_config))
  end

  defp prepare_source_file(source_file, %{} = task_settings) do
    replace_name =
      if Path.basename(source_file) == "run_mix" do
        task_settings.app_name
      else
        String.replace(task_settings.app_name, "_", "")
      end

    body =
      source_file
      |> File.read!()
      |> String.replace("TemplateApp", task_settings.app_namespace)
      |> String.replace("template_app", replace_name)

    body =
      if Path.basename(source_file) == "native-lib.cpp" do
        symbol =
          "Java_" <>
            jni_mangle_binary_name("com.example.#{replace_name}.Bridge") <> "_startErlang"

        String.replace(body, "Java_TEMPLATE_PACKAGE_Bridge_startErlang", symbol)
      else
        body
      end

    File.write!(source_file, body)
  end

  @doc false
  def jni_mangle_binary_name(binary_name) when is_binary(binary_name) do
    binary_name
    |> String.codepoints()
    |> Enum.map_join(&jni_mangle_codepoint/1)
  end

  defp jni_mangle_codepoint("."), do: "_"
  defp jni_mangle_codepoint("/"), do: "_"
  defp jni_mangle_codepoint("_"), do: "_1"
  defp jni_mangle_codepoint(";"), do: "_2"
  defp jni_mangle_codepoint("["), do: "_3"

  defp jni_mangle_codepoint(<<codepoint::utf8>>) when codepoint < 128 do
    if (codepoint >= ?a and codepoint <= ?z) or (codepoint >= ?A and codepoint <= ?Z) or
         (codepoint >= ?0 and codepoint <= ?9) do
      <<codepoint>>
    else
      jni_escape_codepoint(codepoint)
    end
  end

  defp jni_mangle_codepoint(<<codepoint::utf8>>) when codepoint <= 0xFFFF,
    do: jni_escape_codepoint(codepoint)

  defp jni_mangle_codepoint(<<codepoint::utf8>>) do
    value = codepoint - 0x10000
    high = 0xD800 + div(value, 0x400)
    low = 0xDC00 + rem(value, 0x400)
    jni_escape_codepoint(high) <> jni_escape_codepoint(low)
  end

  defp jni_escape_codepoint(codepoint) do
    "_0" <> (Integer.to_string(codepoint, 16) |> String.pad_leading(4, "0"))
  end

  defp rename_sources_directory(%{app_name: app_name, native_path: native_path}) do
    source_path = Path.join(native_path, "android")

    [
      "app/src/androidTest/java/com/example/template_app",
      "app/src/main/java/com/example/template_app",
      "app/src/test/java/com/example/template_app"
    ]
    |> Enum.map(&Path.join(source_path, &1))
    |> Enum.map(&rename_sources_directory(&1, String.replace(app_name, "_", "")))
  end

  defp rename_sources_directory(source_path, namespace) do
    basename = Path.basename(source_path)
    dirname = Path.dirname(source_path)

    new_sources_path =
      Path.join(dirname, String.replace(basename, "template_app", namespace))

    File.rename(source_path, new_sources_path)
  end
end
