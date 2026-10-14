defmodule DesktopSetup.RuntimeConfigTest do
  use ExUnit.Case, async: false

  alias DesktopSetup.RuntimeConfig
  alias DesktopSetup.Devex.IexTargetRuntime
  alias DesktopSetup.Devex.StatusTargetRuntime

  @root Path.expand("../..", __DIR__)
  @ios_legacy_argv ~w(
    test_main -sbwt none -MIscs 10 -- -root $root_dir -progname erl -- -home
    $home_dir -- -kernel shell_history enabled -- -start_epmd false -elixir
    ansi_enabled true -noshell -s elixir start_cli -mode interactive -config
    $config_path -boot $boot_path -bindir $bin_dir -boot_var RELEASE_LIB
    $lib_path -- -- -extra --no-halt
  )
  @android_legacy_argv ~w(
    test_main -sbwt none -MIscs 10 -- -root $root_dir -progname erl -- -home
    $home_dir -- -kernel shell_history enabled -- -pa $update_dir -start_epmd
    false -elixir ansi_enabled true -noshell -s elixir start_cli -mode
    interactive -config $config_path -boot $boot_path -bindir $bin_dir
    -boot_var RELEASE_LIB $lib_path -- -- -extra --no-halt
  )

  test "native parser preserves default argv and applies the four supported keys" do
    compiler = System.find_executable("c++") || System.find_executable("clang++")
    assert compiler, "a C++ compiler is needed for the host parser fixture"

    root = DesktopSetup.Test.TempDir.create!("desktop-runtime-config-test")
    executable = Path.join(root, "runtime-config-test")

    on_exit(fn -> File.rm_rf(root) end)

    source = Path.join(@root, "test/cpp/desktop_runtime_config_test.cpp")
    template = Path.join(@root, "priv/desktop_runtime/desktop_runtime.conf")

    assert {compile_output, 0} =
             System.cmd(
               compiler,
               ["-std=c++11", "-Wall", "-Wextra", "-Werror", source, "-o", executable],
               stderr_to_stdout: true
             )

    assert compile_output == ""
    assert {"", 0} = System.cmd(executable, [template], stderr_to_stdout: true)
  end

  test "native status bootstrap discovery feeds the same offline BEAM startup argv and HOME root" do
    compiler = System.find_executable("c++") || System.find_executable("clang++")
    assert compiler, "a C++ compiler is needed for the host startup fixture"

    root = DesktopSetup.Test.TempDir.create!("desktop-status-startup-test")
    home = Path.join(root, "Library Container With Spaces")
    status_root = Path.join(home, "desktop_dev/status")
    ebin = Path.join(status_root, "ebin")
    executable = Path.join(root, "desktop-status-startup-test")
    on_exit(fn -> File.rm_rf(root) end)

    File.mkdir_p!(ebin)
    File.write!(Path.join(status_root, "manifest.json"), "offline fixture")
    File.write!(Path.join(status_root, "bootstrap.json"), "offline fixture")
    File.mkdir!(Path.join(status_root, "diagnostic.json"))

    for module <- [
          StatusTargetRuntime,
          DesktopSetup.Devex.StatusBootstrapStore,
          DesktopSetup.Devex.StatusDiagnostic
        ] do
      beam = :code.which(module) |> List.to_string()
      File.cp!(beam, Path.join(ebin, Path.basename(beam)))
    end

    source = Path.join(@root, "test/cpp/desktop_status_startup_test.cpp")

    assert {"", 0} =
             System.cmd(
               compiler,
               ["-std=c++11", "-Wall", "-Wextra", "-Werror", source, "-o", executable],
               stderr_to_stdout: true
             )

    assert {output, 0} =
             System.cmd(executable, [home],
               env: [{"ELIXIRDESKTOP_DEV_STATUS_ROOT", nil}],
               stderr_to_stdout: true
             )

    native_output = parse_native_startup_output(output)
    assert native_output["ROOT"] == status_root
    assert native_output["ENV"] == status_root

    assert native_output["ARGS"] == [
             "fixture",
             "-pa",
             ebin,
             "-s",
             "Elixir.DesktopSetup.Devex.StatusTargetRuntime",
             "run",
             "-start_epmd",
             "false"
           ]

    assert {:ok, ^status_root} =
             StatusTargetRuntime.resolve_status_root(home, native_output["ENV"])

    erl = System.find_executable("erl")
    assert erl, "the pinned Erlang runtime is needed for the offline startup fixture"
    code_paths = :code.get_path() |> Enum.map(&List.to_string/1)

    native_erl_args = Enum.drop(native_output["ARGS"], 1)

    beam_args =
      native_erl_args ++
        ["-pa"] ++
        code_paths ++
        ["-noshell", "-eval", "io:format(\"boot_after_status=1~n\"), init:stop()."]

    assert {beam_output, 0} =
             System.cmd(erl, beam_args,
               env: [{"HOME", home}, {"ELIXIRDESKTOP_DEV_STATUS_ROOT", status_root}],
               stderr_to_stdout: true
             )

    assert beam_output =~ "boot_after_status=1"
    assert File.dir?(Path.join(status_root, "diagnostic.json"))
    assert File.regular?(Path.join(status_root, "bootstrap.json"))

    File.rm!(Path.join(status_root, "bootstrap.json"))

    assert {incomplete_output, 0} =
             System.cmd(executable, [home],
               env: [{"ELIXIRDESKTOP_DEV_STATUS_ROOT", nil}],
               stderr_to_stdout: true
             )

    assert parse_native_startup_output(incomplete_output) == %{
             "ROOT" => "",
             "ENV" => "",
             "ARGS" => ["fixture", "-start_epmd", "false"]
           }
  end

  test "native IEx startup is app-private, exact-root, and adds only the Debug startup entrypoint" do
    compiler = System.find_executable("c++") || System.find_executable("clang++")
    assert compiler, "a C++ compiler is needed for the host startup fixture"

    root = DesktopSetup.Test.TempDir.create!("desktop-iex-startup-test")
    home = Path.join(root, "Library Container With Spaces")
    iex_root = Path.join(home, "desktop_dev/iex")
    ebin = Path.join(iex_root, "ebin")
    executable = Path.join(root, "desktop-iex-startup-test")
    source = Path.join(@root, "test/cpp/desktop_iex_startup_test.cpp")
    on_exit(fn -> File.rm_rf(root) end)

    File.mkdir_p!(ebin)
    File.write!(Path.join(iex_root, "manifest.json"), "synthetic manifest")
    File.write!(Path.join(iex_root, "bootstrap.json"), "synthetic bootstrap")

    assert {"", 0} =
             System.cmd(
               compiler,
               ["-std=c++11", "-Wall", "-Wextra", "-Werror", source, "-o", executable],
               stderr_to_stdout: true
             )

    assert {output, 0} =
             System.cmd(executable, [home],
               env: [{"ELIXIRDESKTOP_DEV_IEX_ROOT", nil}],
               stderr_to_stdout: true
             )

    native_output = parse_native_startup_output(output)
    assert native_output["ROOT"] == iex_root
    assert native_output["ENV"] == iex_root

    assert native_output["ARGS"] == [
             "fixture",
             "-pa",
             ebin,
             "-s",
             "Elixir.DesktopSetup.Devex.IexTargetRuntime",
             "run",
             "-start_epmd",
             "false"
           ]

    assert {:ok, ^iex_root} = IexTargetRuntime.resolve_iex_root(home, native_output["ENV"])
    assert :error = IexTargetRuntime.resolve_iex_root(home, Path.join(root, "external"))

    File.rm!(Path.join(iex_root, "bootstrap.json"))

    assert {incomplete_output, 0} =
             System.cmd(executable, [home],
               env: [{"ELIXIRDESKTOP_DEV_IEX_ROOT", nil}],
               stderr_to_stdout: true
             )

    assert parse_native_startup_output(incomplete_output) == %{
             "ROOT" => "",
             "ENV" => "",
             "ARGS" => ["fixture", "-start_epmd", "false"]
           }
  end

  test "native status startup ignores symlinked app-private roots and ebin" do
    compiler = System.find_executable("c++") || System.find_executable("clang++")
    assert compiler, "a C++ compiler is needed for the host startup fixture"

    root = DesktopSetup.Test.TempDir.create!("desktop-status-symlink-test")
    executable = Path.join(root, "desktop-status-startup-test")
    source = Path.join(@root, "test/cpp/desktop_status_startup_test.cpp")
    on_exit(fn -> File.rm_rf(root) end)

    assert {"", 0} =
             System.cmd(
               compiler,
               ["-std=c++11", "-Wall", "-Wextra", "-Werror", source, "-o", executable],
               stderr_to_stdout: true
             )

    for kind <- [:home, :desktop_dev, :status_root, :ebin] do
      case_root = Path.join(root, Atom.to_string(kind))
      home = Path.join(case_root, "home")
      target_home = Path.join(case_root, "external-home")
      File.mkdir_p!(case_root)

      {launch_home, symlink_path, outside_sentinel, outside_contents} =
        case kind do
          :home ->
            external_status_root = Path.join(target_home, "desktop_dev/status")
            external_ebin = status_tree!(external_status_root)
            assert :ok = File.ln_s(target_home, home)
            sentinel = Path.join(external_ebin, "keep.txt")
            {home, home, sentinel, File.read!(sentinel)}

          :desktop_dev ->
            File.mkdir_p!(home)
            external_desktop_dev = Path.join(case_root, "external-desktop_dev")
            external_status_root = Path.join(external_desktop_dev, "status")
            external_ebin = status_tree!(external_status_root)
            assert :ok = File.ln_s(external_desktop_dev, Path.join(home, "desktop_dev"))
            sentinel = Path.join(external_ebin, "keep.txt")
            {home, Path.join(home, "desktop_dev"), sentinel, File.read!(sentinel)}

          :status_root ->
            File.mkdir_p!(Path.join(home, "desktop_dev"))
            external_status_root = Path.join(case_root, "external-status")
            external_ebin = status_tree!(external_status_root)
            assert :ok = File.ln_s(external_status_root, Path.join(home, "desktop_dev/status"))
            sentinel = Path.join(external_ebin, "keep.txt")
            {home, Path.join(home, "desktop_dev/status"), sentinel, File.read!(sentinel)}

          :ebin ->
            File.mkdir_p!(home)
            status_root = Path.join(home, "desktop_dev/status")
            ebin = Path.join(status_root, "ebin")
            File.mkdir_p!(status_root)
            File.write!(Path.join(status_root, "manifest.json"), "manifest")
            File.write!(Path.join(status_root, "bootstrap.json"), "bootstrap")
            external_ebin = Path.join(case_root, "external-ebin")
            File.mkdir_p!(external_ebin)
            File.write!(Path.join(external_ebin, "keep.txt"), "external ebin")
            assert :ok = File.ln_s(external_ebin, ebin)
            sentinel = Path.join(external_ebin, "keep.txt")
            {home, ebin, sentinel, "external ebin"}
        end

      assert {output, 0} =
               System.cmd(executable, [launch_home],
                 env: [{"ELIXIRDESKTOP_DEV_STATUS_ROOT", nil}],
                 stderr_to_stdout: true
               )

      assert parse_native_startup_output(output) == %{
               "ROOT" => "",
               "ENV" => "",
               "ARGS" => ["fixture", "-start_epmd", "false"]
             }

      assert File.read!(outside_sentinel) == outside_contents

      assert {:ok, %{type: :symlink}} = File.lstat(symlink_path)
    end
  end

  test "generators copy one config and parser header into both native targets" do
    ios_root = DesktopSetup.Test.TempDir.create!("desktop-runtime-ios")

    android_root = DesktopSetup.Test.TempDir.create!("desktop-runtime-android")

    on_exit(fn ->
      File.rm_rf(ios_root)
      File.rm_rf(android_root)
    end)

    assert :ok = RuntimeConfig.copy_ios_files!(ios_root)
    assert :ok = RuntimeConfig.copy_android_files!(android_root)

    source_config = Path.join(@root, "priv/desktop_runtime/desktop_runtime.conf")
    source_header = Path.join(@root, "priv/desktop_runtime/desktop_runtime_config.hpp")
    status_header = Path.join(@root, "priv/desktop_runtime/desktop_status_startup.hpp")

    assert File.read!(source_config) ==
             File.read!(Path.join(ios_root, "TemplateApp/desktop_runtime.conf"))

    assert File.read!(source_config) ==
             File.read!(Path.join(android_root, "app/src/main/assets/desktop_runtime.conf"))

    assert File.read!(source_header) ==
             File.read!(Path.join(ios_root, "desktop_runtime_config.hpp"))

    assert File.read!(source_header) ==
             File.read!(Path.join(android_root, "app/src/main/cpp/desktop_runtime_config.hpp"))

    assert File.read!(status_header) ==
             File.read!(Path.join(ios_root, "desktop_status_startup.hpp"))

    assert File.read!(status_header) ==
             File.read!(Path.join(android_root, "app/src/main/cpp/desktop_status_startup.hpp"))
  end

  test "both launchers use the shared parser on selected launch args before starting the VM" do
    ios_path = Path.join(@root, "priv/xcodegen/native-lib.cpp")
    android_path = Path.join(@root, "priv/android_sample/app/src/main/cpp/native-lib.cpp")
    ios = File.read!(ios_path)
    android = File.read!(android_path)
    project = File.read!(Path.join(@root, "priv/xcodegen/project.yml"))

    assert base_argv(ios) == @ios_legacy_argv
    assert base_argv(android) == @android_legacy_argv

    for source <- [ios, android] do
      assert source =~ ~s(#include "desktop_runtime_config.hpp")
      assert source =~ "desktop_runtime_config::parse"
      assert source =~ "std::vector<std::string> launch_args = base_args"
      assert source =~ "desktop_runtime_config::build_argv(launch_args, runtime_config"
      assert source =~ "desktop_runtime_config::MutableArgv argv(args)"
      assert source =~ "desktop_status_startup::prepare_launch"
      assert source =~ "desktop_status_startup::publish_status_root"
    end

    assert ios =~ "erl_start(argv.argc(), argv.data())"
    assert android =~ "startfun(argv.argc(), argv.data())"
    assert android =~ "NewStringUTF(startErlang(home, logs, config))"
    refute android =~ "startErlang(home, logs, config).c_str()"

    assert project =~ "- path: ${DESKTOP_APP_NAME}/desktop_runtime.conf"
    assert ios =~ "#if defined(ELIXIRDESKTOP_DEV_STATUS_ENABLED)"
    assert android =~ "#if defined(ELIXIRDESKTOP_DEV_STATUS_ENABLED)"

    assert project =~
             "      configs:\n        Debug:\n          GCC_PREPROCESSOR_DEFINITIONS:\n" <>
               "            - \"$(inherited)\"\n" <>
               "            - ELIXIRDESKTOP_DEV_STATUS_ENABLED=1\n"
  end

  defp parse_native_startup_output(output) do
    Enum.reduce(String.split(output, "\n", trim: true), %{"ARGS" => []}, fn line, result ->
      case String.split(line, "=", parts: 2) do
        ["ARG", value] -> Map.update!(result, "ARGS", &(&1 ++ [value]))
        [key, value] when key in ["ROOT", "ENV"] -> Map.put(result, key, value)
        _ -> result
      end
    end)
  end

  defp status_tree!(status_root) do
    ebin = Path.join(status_root, "ebin")
    File.mkdir_p!(ebin)
    File.write!(Path.join(status_root, "manifest.json"), "manifest")
    File.write!(Path.join(status_root, "bootstrap.json"), "bootstrap")
    File.write!(Path.join(ebin, "keep.txt"), "external status ebin")
    ebin
  end

  defp base_argv(source) do
    block =
      source
      |> String.split("const std::vector<std::string> base_args = {", parts: 2)
      |> List.last()
      |> String.split("};", parts: 2)
      |> hd()

    block
    |> String.split("\n")
    |> Enum.map(&(&1 |> String.split("//", parts: 2) |> hd() |> String.trim()))
    |> Enum.reject(&(&1 == ""))
    |> Enum.map(fn line ->
      line = String.trim_trailing(line, ",")

      case Regex.run(~r/^"([^"]+)"$/, line) do
        [_, value] -> value
        nil -> dynamic_argv_value!(line)
      end
    end)
  end

  defp dynamic_argv_value!("root_dir.c_str()"), do: "$root_dir"
  defp dynamic_argv_value!("home_dir.c_str()"), do: "$home_dir"
  defp dynamic_argv_value!("update_dir.c_str()"), do: "$update_dir"
  defp dynamic_argv_value!("config_path.c_str()"), do: "$config_path"
  defp dynamic_argv_value!("boot_path.c_str()"), do: "$boot_path"
  defp dynamic_argv_value!("bin_dir.c_str()"), do: "$bin_dir"
  defp dynamic_argv_value!("lib_path.c_str()"), do: "$lib_path"
  defp dynamic_argv_value!(line), do: flunk("unexpected native argv expression: #{line}")
end
