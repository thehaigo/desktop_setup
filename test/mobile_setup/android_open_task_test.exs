defmodule MobileSetup.AndroidOpenTaskTest do
  use ExUnit.Case, async: true

  if :os.type() != {:unix, :darwin}, do: @moduletag(skip: "requires macOS")

  setup do
    root = MobileSetup.Test.TempDir.create!("mobile open android")
    on_exit(fn -> File.rm_rf!(root) end)
    {physical_root, 0} = System.cmd("/bin/pwd", ["-P"], cd: root)
    root = String.trim(physical_root)

    File.write!(Path.join(root, "mix.exs"), """
    defmodule AndroidOpenFixture.MixProject do
      use Mix.Project
      def project, do: [app: :android_open_fixture, version: "0.1.0"]
    end
    """)

    open = Path.join(root, "open")

    File.write!(open, """
    #!/bin/sh
    printf '%s\n' "$@" > open-args
    if [ "${OPEN_FAIL:-}" = 1 ]; then
      echo 'Android Studio is unavailable' >&2
      exit 7
    fi
    """)

    File.chmod!(open, 0o755)
    {:ok, root: root}
  end

  test "opens the generated Gradle project even if its path has spaces", %{root: root} do
    project = add_project!(root, "settings.gradle")

    assert {output, 0} = run_task(root)
    assert output =~ "Opened native/android in Android Studio."

    assert File.read!(Path.join(root, "open-args")) ==
             "-b\ncom.google.android.studio\n#{project}\n"
  end

  test "also recognises a Kotlin DSL project", %{root: root} do
    project = add_project!(root, "settings.gradle.kts")

    assert {_, 0} = run_task(root)

    assert File.read!(Path.join(root, "open-args")) ==
             "-b\ncom.google.android.studio\n#{project}\n"
  end

  test "does not open Android Studio until a Gradle project exists", %{root: root} do
    File.mkdir_p!(Path.join(root, "native/android"))

    assert {output, 1} = run_task(root)
    assert output =~ "Run mix mobile.setup.android first."
    refute File.exists?(Path.join(root, "open-args"))
  end

  test "rejects arguments without opening Android Studio", %{root: root} do
    add_project!(root, "settings.gradle")

    assert {output, 1} = run_task(root, ["--build"])
    assert output =~ "Usage: mix mobile.open.android"
    refute File.exists?(Path.join(root, "open-args"))
  end

  test "reports the Android Studio launch error without reporting success", %{root: root} do
    add_project!(root, "settings.gradle")

    assert {output, 1} = run_task(root, [], "1")
    assert output =~ "exit 7"
    assert output =~ "Android Studio is unavailable"
    refute output =~ "Opened"
  end

  defp add_project!(root, settings) do
    project = Path.join(root, "native/android")
    File.mkdir_p!(project)
    File.write!(Path.join(project, settings), "// fixture")
    project
  end

  defp run_task(root, args \\ [], open_fail \\ "0") do
    ebin = Mix.Tasks.Mobile.Open.Android |> :code.which() |> List.to_string() |> Path.dirname()

    System.cmd("elixir", ["-pa", ebin, "-S", "mix", "mobile.open.android" | args],
      cd: root,
      env: [{"PATH", root <> ":" <> System.get_env("PATH", "")}, {"OPEN_FAIL", open_fail}],
      stderr_to_stdout: true
    )
  end
end
