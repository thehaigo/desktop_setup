defmodule MobileSetup.IosOpenTaskTest do
  use ExUnit.Case, async: true

  if :os.type() != {:unix, :darwin}, do: @moduletag(skip: "requires macOS")

  setup do
    root = MobileSetup.Test.TempDir.create!("mobile-open-ios")
    on_exit(fn -> File.rm_rf!(root) end)
    {physical_root, 0} = System.cmd("/bin/pwd", ["-P"], cd: root)
    root = String.trim(physical_root)

    File.write!(Path.join(root, "mix.exs"), """
    defmodule IosOpenFixture.MixProject do
      use Mix.Project
      def project, do: [app: :ios_open_fixture, version: "0.1.0"]
    end
    """)

    open = Path.join(root, "open")

    File.write!(open, """
    #!/bin/sh
    printf '%s\n' "$@" > open-args
    if [ "${OPEN_FAIL:-}" = 1 ]; then
      echo 'Xcode is unavailable' >&2
      exit 7
    fi
    """)

    File.chmod!(open, 0o755)
    {:ok, root: root}
  end

  test "opens the only complete project, including a name with spaces", %{root: root} do
    project = add_project!(root, "My App.xcodeproj")
    File.mkdir_p!(Path.join(root, "native/ios/Incomplete.xcodeproj"))

    assert {output, 0} = run_task(root)
    assert output =~ "Opened native/ios/My App.xcodeproj in Xcode."
    assert File.read!(Path.join(root, "open-args")) == "-b\ncom.apple.dt.Xcode\n#{project}\n"
  end

  test "reports missing and ambiguous projects without opening Xcode", %{root: root} do
    assert {missing, 1} = run_task(root)
    assert missing =~ "Run mix mobile.setup.ios first."
    refute File.exists?(Path.join(root, "open-args"))

    add_project!(root, "App.xcodeproj")
    selected = add_project!(root, "Another App.xcodeproj")

    assert {ambiguous, 1} = run_task(root)
    assert ambiguous =~ "Multiple Xcode projects"
    assert ambiguous =~ "--project"
    refute File.exists?(Path.join(root, "open-args"))

    assert {unknown, 1} = run_task(root, ["--project", "Missing.xcodeproj"])
    assert unknown =~ "No generated Xcode project named"
    refute File.exists?(Path.join(root, "open-args"))

    assert {_, 0} = run_task(root, ["--project", "Another App.xcodeproj"])
    assert File.read!(Path.join(root, "open-args")) == "-b\ncom.apple.dt.Xcode\n#{selected}\n"
  end

  test "reports the Xcode launch error without reporting success", %{root: root} do
    add_project!(root, "App.xcodeproj")
    assert {output, 1} = run_task(root, [], "1")
    assert output =~ "(exit 7): Xcode is unavailable"
    refute output =~ "Opened"
  end

  defp add_project!(root, name) do
    project = Path.join([root, "native/ios", name])
    File.mkdir_p!(project)
    File.write!(Path.join(project, "project.pbxproj"), "// fixture")
    project
  end

  defp run_task(root, args \\ [], open_fail \\ "0") do
    ebin = Mix.Tasks.Mobile.Open.Ios |> :code.which() |> List.to_string() |> Path.dirname()

    System.cmd("elixir", ["-pa", ebin, "-S", "mix", "mobile.open.ios" | args],
      cd: root,
      env: [{"PATH", root <> ":" <> System.get_env("PATH", "")}, {"OPEN_FAIL", open_fail}],
      stderr_to_stdout: true
    )
  end
end
