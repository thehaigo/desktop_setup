defmodule DesktopSetup.NewTest do
  use ExUnit.Case, async: true

  alias DesktopSetup.New

  test "defaults to both platforms and local SQLite without fetching dependencies" do
    root = fixture_dir!()
    on_exit(fn -> File.rm_rf!(root) end)

    assert {:ok, plan} = New.plan(["sample_app"], root)
    assert plan.os == :both
    assert plan.database == :sqlite
    assert plan.app == "sample_app"

    assert New.generator_args(plan) == [
             "phx.new",
             Path.join(root, "sample_app"),
             "--database",
             "sqlite3",
             "--no-install",
             "--no-version-check"
           ]
  end

  test "allows a single platform and a database-free project" do
    root = fixture_dir!()
    on_exit(fn -> File.rm_rf!(root) end)

    assert {:ok, plan} = New.plan(["--os", "android", "--database", "none", "sample_app"], root)
    assert plan.os == :android
    assert plan.database == :none

    assert New.generator_args(plan) == [
             "phx.new",
             Path.join(root, "sample_app"),
             "--no-ecto",
             "--no-install",
             "--no-version-check"
           ]
  end

  test "generates an iOS Turso scaffold from explicit unpublished local packages" do
    root = fixture_dir!()
    on_exit(fn -> File.rm_rf!(root) end)
    turso_root = turso_checkout!(root)

    assert {:ok, plan} =
             New.plan(
               [
                 "--os",
                 "ios",
                 "--database",
                 "turso",
                 "--turso-ex-path",
                 "turso_ex",
                 "sample_turso"
               ],
               root
             )

    assert plan.database == :turso
    assert plan.turso_ex_path == turso_root

    assert New.generator_args(plan) == [
             "phx.new",
             Path.join(root, "sample_turso"),
             "--database",
             "sqlite3",
             "--no-install",
             "--no-version-check"
           ]

    assert New.runtime_profile_contents(plan) ==
             "format=1\ndatabase=turso\nnifs=turso_ex\n"
  end

  test "resolves a relative TursoEx checkout path containing spaces" do
    root = fixture_dir!()
    on_exit(fn -> File.rm_rf!(root) end)
    turso_root = turso_checkout!(root, "local TursoEx")

    assert {:ok, plan} =
             New.plan(
               [
                 "--os",
                 "ios",
                 "--database",
                 "turso",
                 "--turso-ex-path",
                 "local TursoEx",
                 "sample_app"
               ],
               root
             )

    assert plan.turso_ex_path == turso_root
  end

  test "Turso generation requires iOS and the explicit local source path" do
    root = fixture_dir!()
    on_exit(fn -> File.rm_rf!(root) end)
    turso_checkout!(root)

    assert {:error, message} =
             New.plan(
               [
                 "--os",
                 "android",
                 "--database",
                 "turso",
                 "--turso-ex-path",
                 "turso_ex",
                 "sample_turso"
               ],
               root
             )

    assert message =~ "supports the iOS runtime only"

    assert {:error, message} =
             New.plan(["--os", "ios", "--database", "turso", "sample_turso"], root)

    assert message =~ "--turso-ex-path"
  end

  test "records the runtime profile selected by database generation" do
    assert New.runtime_profile_contents(%{database: :sqlite}) ==
             "format=1\ndatabase=sqlite\nnifs=exqlite\n"

    assert New.runtime_profile_contents(%{database: :none}) ==
             "format=1\ndatabase=none\nnifs=none\n"
  end

  test "allows explicit no-mailer and no-dashboard Phoenix generator flags" do
    root = fixture_dir!()
    on_exit(fn -> File.rm_rf!(root) end)

    assert {:ok, plan} =
             New.plan(
               [
                 "--os",
                 "ios",
                 "--database",
                 "none",
                 "--no-mailer",
                 "--no-dashboard",
                 "sample_lite"
               ],
               root
             )

    assert plan.generator_flags == ["--no-mailer", "--no-dashboard"]

    assert New.generator_args(plan) == [
             "phx.new",
             Path.join(root, "sample_lite"),
             "--no-ecto",
             "--no-mailer",
             "--no-dashboard",
             "--no-install",
             "--no-version-check"
           ]

    refute "--no-live" in New.generator_args(plan)
    refute "--no-html" in New.generator_args(plan)
    refute "--no-assets" in New.generator_args(plan)
  end

  test "reconciles generated dev routes with optional dashboard and mailer flags" do
    root = fixture_dir!()
    on_exit(fn -> File.rm_rf!(root) end)
    app = Path.join(root, "sample_lite")
    router_path = Path.join(app, "lib/sample_lite_web/router.ex")
    File.mkdir_p!(Path.dirname(router_path))

    File.write!(router_path, """
    defmodule SampleLiteWeb.Router do
      use SampleLiteWeb, :router

      if Application.compile_env(:sample_lite, :dev_routes) do
        import Phoenix.LiveDashboard.Router

        scope "/dev" do
          pipe_through :browser
          live_dashboard "/dashboard", metrics: SampleLiteWeb.Telemetry
          forward "/mailbox", Plug.Swoosh.MailboxPreview
        end
      end
    end
    """)

    assert :ok = New.reconcile_optional_component_routes(app, ["--no-mailer", "--no-dashboard"])
    router = File.read!(router_path)
    refute router =~ "Phoenix.LiveDashboard.Router"
    refute router =~ "live_dashboard"
    refute router =~ "Plug.Swoosh.MailboxPreview"
    assert router =~ "scope \"/dev\""
  end

  test "keeps the enabled optional dev route when only one component is disabled" do
    root = fixture_dir!()
    on_exit(fn -> File.rm_rf!(root) end)
    app = Path.join(root, "sample_lite")
    router_path = Path.join(app, "lib/sample_lite_web/router.ex")
    File.mkdir_p!(Path.dirname(router_path))

    router = """
    import Phoenix.LiveDashboard.Router
    live_dashboard "/dashboard", metrics: SampleLiteWeb.Telemetry
    forward "/mailbox", Plug.Swoosh.MailboxPreview
    """

    File.write!(router_path, router)

    assert :ok = New.reconcile_optional_component_routes(app, ["--no-dashboard"])
    no_dashboard = File.read!(router_path)
    refute no_dashboard =~ "Phoenix.LiveDashboard.Router"
    refute no_dashboard =~ "live_dashboard"
    assert no_dashboard =~ "Plug.Swoosh.MailboxPreview"

    File.write!(router_path, router)
    assert :ok = New.reconcile_optional_component_routes(app, ["--no-mailer"])
    no_mailer = File.read!(router_path)
    assert no_mailer =~ "Phoenix.LiveDashboard.Router"
    assert no_mailer =~ "live_dashboard"
    refute no_mailer =~ "Plug.Swoosh.MailboxPreview"
  end

  test "maps every database and OS selection combination to generator arguments" do
    root = fixture_dir!()
    on_exit(fn -> File.rm_rf!(root) end)

    for database <- ["sqlite", "none"], os <- ["ios", "android", "both"] do
      app = "sample_#{database}_#{os}"
      assert {:ok, plan} = New.plan(["--os", os, "--database", database, app], root)
      assert plan.os == %{"ios" => :ios, "android" => :android, "both" => :both}[os]

      case database do
        "sqlite" ->
          assert New.generator_args(plan) == [
                   "phx.new",
                   Path.join(root, app),
                   "--database",
                   "sqlite3",
                   "--no-install",
                   "--no-version-check"
                 ]

        "none" ->
          assert New.generator_args(plan) == [
                   "phx.new",
                   Path.join(root, app),
                   "--no-ecto",
                   "--no-install",
                   "--no-version-check"
                 ]
      end
    end
  end

  test "accepts an explicit valid local desktop_setup checkout" do
    root = fixture_dir!()
    on_exit(fn -> File.rm_rf!(root) end)
    desktop_setup_path = Path.join(root, "desktop_setup")
    File.mkdir_p!(desktop_setup_path)

    File.write!(Path.join(desktop_setup_path, "mix.exs"), """
    defmodule DesktopSetup.MixProject do
      def project, do: [app: :desktop_setup]
    end
    """)

    assert {:ok, plan} =
             New.plan(
               ["sample_app", "--desktop-setup-path", "desktop_setup"],
               root
             )

    assert plan.desktop_setup_path == desktop_setup_path
  end

  test "rejects missing, unrelated, malformed, and duplicate local checkout options" do
    root = fixture_dir!()
    on_exit(fn -> File.rm_rf!(root) end)
    unrelated_path = Path.join(root, "unrelated")
    File.mkdir_p!(unrelated_path)
    File.write!(Path.join(unrelated_path, "mix.exs"), "defmodule Unrelated.MixProject do; end")
    malformed_path = Path.join(root, "malformed")
    File.mkdir_p!(malformed_path)
    File.write!(Path.join(malformed_path, "mix.exs"), "defmodule <broken")

    assert {:error, _} = New.plan(["sample_app", "--desktop-setup-path", "missing"], root)

    assert {:error, _} =
             New.plan(["sample_app", "--desktop-setup-path", "unrelated"], root)

    assert {:error, _} = New.plan(["sample_app", "--desktop-setup-path", "malformed"], root)

    assert {:error, _} =
             New.plan(
               [
                 "sample_app",
                 "--desktop-setup-path",
                 "unrelated",
                 "--desktop-setup-path",
                 "malformed"
               ],
               root
             )
  end

  test "validates the safe Phoenix generator flags for Turso through its SQLite Ecto scaffold" do
    assert :ok =
             New.validate_generator_help(
               "--no-install --no-version-check --database sqlite3",
               :turso
             )

    assert {:error, _} = New.validate_generator_help("--no-ecto", :turso)
  end

  test "rejects unsupported options, values, duplicate choices, and invalid app names" do
    root = fixture_dir!()
    on_exit(fn -> File.rm_rf!(root) end)

    assert {:error, _} = New.plan(["--no-live", "sample_app"], root)
    assert {:error, _} = New.plan(["--no-mailer", "--no-mailer", "sample_app"], root)
    assert {:error, _} = New.plan(["--no-dashboard", "--no-dashboard", "sample_app"], root)
    assert {:error, _} = New.plan(["--os", "macos", "sample_app"], root)
    assert {:error, _} = New.plan(["--database", "postgres", "sample_app"], root)
    assert {:error, _} = New.plan(["--os", "ios", "--os", "android", "sample_app"], root)
    assert {:error, _} = New.plan(["My App"], root)
  end

  test "requires an existing writable parent and refuses every existing destination" do
    root = fixture_dir!()
    on_exit(fn -> File.rm_rf!(root) end)
    target = Path.join(root, "existing_app")
    File.mkdir_p!(target)
    File.write!(Path.join(target, "keep.txt"), "preserve")

    assert {:error, message} = New.plan(["existing_app"], root)
    assert message =~ "already exists"
    assert File.read!(Path.join(target, "keep.txt")) == "preserve"
    assert {:error, _} = New.plan(["missing_parent/sample_app"], root)
  end

  test "checks that the local Phoenix generator supports only safe invocation flags" do
    assert :ok =
             New.validate_generator_help(
               "--no-install --no-version-check --database sqlite3",
               :sqlite
             )

    assert :ok = New.validate_generator_help("--no-install --no-version-check --no-ecto", :none)

    assert :ok =
             New.validate_generator_help(
               "--no-install --no-version-check --no-ecto --no-mailer --no-dashboard",
               :none,
               ["--no-mailer", "--no-dashboard"]
             )

    assert {:error, _} =
             New.validate_generator_help(
               "--no-install --no-version-check --no-ecto --no-dashboard",
               :none,
               ["--no-mailer", "--no-dashboard"]
             )

    assert {:error, _} = New.validate_generator_help("--database sqlite3", :sqlite)
  end

  test "adds a GitHub development dependency for future desktop setup tasks" do
    mix_exs = """
    defmodule SampleApp.MixProject do
      use Mix.Project

      defp deps do
        [
          {:phoenix, \"~> 1.8\"}
        ]
      end
    end
    """

    assert {:ok, updated} = New.ensure_tooling_dependency(mix_exs)
    assert {:ok, _ast} = Code.string_to_quoted(updated)

    assert updated =~
             ~s({:desktop_setup, github: "thehaigo/desktop_setup", only: :dev, env: :dev})

    refute updated =~ "/Users/"
    assert {:ok, ^updated} = New.ensure_tooling_dependency(updated)
  end

  test "pins the generated project's development dependency to the archive's tooling tag" do
    assert {:ok, updated} =
             New.ensure_tooling_dependency(
               "defp deps do\n  [\n  ]\nend\n",
               tooling_tag: "desktop_setup-v0.2.0"
             )

    assert {:ok, _ast} = Code.string_to_quoted(updated)

    assert updated =~
             ~s({:desktop_setup, github: "thehaigo/desktop_setup", tag: "desktop_setup-v0.2.0", only: :dev, env: :dev})
  end

  test "uses a relative path dependency only when a local checkout was selected" do
    root = DesktopSetup.Test.TempDir.create!("desktop-new-local")
    target_root = DesktopSetup.Test.TempDir.create!("desktop-new-target")
    desktop_setup_path = Path.join(root, "desktop_setup")
    target_path = Path.join(target_root, "sample_app")
    File.mkdir_p!(desktop_setup_path)
    File.mkdir_p!(target_path)

    on_exit(fn ->
      File.rm_rf!(root)
      File.rm_rf!(target_root)
    end)

    assert {:ok, updated} =
             New.ensure_tooling_dependency(
               "defp deps do\n  [\n  ]\nend\n",
               desktop_setup_path: desktop_setup_path,
               target_path: target_path
             )

    assert {:ok, _ast} = Code.string_to_quoted(updated)
    assert [_, relative_path] = Regex.run(~r/:desktop_setup, path: "([^"]+)"/, updated)

    {physical_target, 0} = System.cmd("/bin/pwd", ["-P"], cd: target_path)
    {physical_source, 0} = System.cmd("/bin/pwd", ["-P"], cd: desktop_setup_path)

    assert Path.expand(relative_path, String.trim(physical_target)) ==
             String.trim(physical_source)

    refute Regex.match?(~r/path: "\//, updated)
  end

  test "reports an unrecognized generated dependency block" do
    assert {:error, _} = New.ensure_tooling_dependency("defmodule SampleApp.MixProject do\nend\n")
  end

  test "reports generator, installer, and native scaffold failures and preserves retry inputs" do
    for {failed_stage, expected_exit, expected_events} <- [
          {:generator, 23, [:toolchain, :generator_preflight, :generator]},
          {:installer, 17, [:toolchain, :generator_preflight, :generator, :installer]},
          {:native_scaffold, 19,
           [:toolchain, :generator_preflight, :generator, :installer, :native_scaffold]}
        ] do
      root = fixture_dir!()
      on_exit(fn -> File.rm_rf!(root) end)
      app = "sample_#{failed_stage}"
      args = [Path.join(root, app), "--os", "android"]
      adapters = failure_adapters(self(), failed_stage)

      assert {:error, failure} = Mix.Tasks.Desktop.New.execute(args, adapters)
      assert failure.stage == Atom.to_string(failed_stage)
      assert failure.stage_exit_code == expected_exit
      assert failure.mix_exit_code == 1

      actual_events = for _ <- expected_events, do: receive_stage_event()
      assert actual_events == expected_events
      refute_receive {:stage, _}

      target = Path.join(root, app)
      marker = Path.join(target, "failure-fixture.marker")
      assert File.read!(marker) == "preserve me\n"

      if failed_stage != :generator do
        profile = Path.join(target, ".desktop-runtime-profile")
        assert File.read!(profile) == "format=1\ndatabase=sqlite\nnifs=exqlite\n"
      end

      assert {:error, retry_failure} = Mix.Tasks.Desktop.New.execute(args, adapters)
      assert retry_failure.stage == "arguments"
      assert retry_failure.stage_exit_code == 2
      assert retry_failure.mix_exit_code == 1
      assert File.read!(marker) == "preserve me\n"
    end
  end

  test "Mix task errors name the failed stage and retain both exit codes" do
    root = fixture_dir!()
    on_exit(fn -> File.rm_rf!(root) end)
    args = [Path.join(root, "sample_installer"), "--os", "android"]
    adapters = failure_adapters(self(), :installer, "fixture failure token=fixture-secret-value")

    error =
      assert_raise Mix.Error, fn ->
        Mix.Tasks.Desktop.New.run_with_adapters(args, adapters)
      end

    assert Exception.message(error) =~ "stage installer (stage exit 17; Mix task exit 1)"
    assert Exception.message(error) =~ "token=<redacted>"
    refute Exception.message(error) =~ "fixture-secret-value"

    assert File.read!(Path.join(root, "sample_installer/failure-fixture.marker")) ==
             "preserve me\n"
  end

  @tag timeout: 60_000
  test "Mix CLI reports child-process status, skips later stages, and refuses a partial-project retry" do
    root = DesktopSetup.Test.TempDir.create!("desktop-new-process")
    on_exit(fn -> File.rm_rf!(root) end)
    fake_mix = Path.join(root, "fake-mix")
    build_path = Path.join(root, "_build")
    target = Path.join(root, "sample_process_failure")
    events_path = Path.join(root, "generator-events.log")
    parent_file = Path.join(root, "keep-existing-user-file.txt")
    File.write!(parent_file, "keep parent data\n")
    write_fake_mix!(fake_mix)
    write_desktop_new_fixture_project!(root)

    mix = System.find_executable("mix")
    assert is_binary(mix), "mix executable must be available for the task integration fixture"

    args = [
      "desktop.new",
      target,
      "--os",
      "android",
      "--desktop-setup-path",
      File.cwd!()
    ]

    env = [
      {"MIX_ENV", "test"},
      {"MIX_BUILD_PATH", build_path},
      {"DESKTOP_SETUP_NEW_TEST_MIX_EXECUTABLE", fake_mix},
      {"DESKTOP_NEW_FAKE_EVENTS", events_path}
    ]

    {first_output, first_process_exit} =
      System.cmd(mix, args, cd: root, env: env, stderr_to_stdout: true)

    assert first_process_exit == 1,
           "expected Mix task failure, got exit #{first_process_exit}:\n#{first_output}"

    assert first_output =~ "stage generator (stage exit 23; Mix task exit 1)"
    assert first_output =~ "phx.new failed with exit status 23"
    refute first_output =~ "scaffold created"

    generated_user_file = Path.join(target, "user-data.txt")
    partial_marker = Path.join(target, ".partial-generation")
    generated_mix_file = Path.join(target, "mix.exs")
    generated_mix_contents = File.read!(generated_mix_file)

    assert File.read!(generated_user_file) == "user data from partial generator\n"
    assert File.read!(partial_marker) == "generator stopped after writing partial output\n"
    assert generated_mix_contents == "defmodule Partial.MixProject do\nend\n"
    assert File.read!(Path.join(target, "config/config.exs")) == "import Config\n"
    assert File.read!(parent_file) == "keep parent data\n"
    assert File.read!(events_path) == "help phx.new\nphx.new\n"
    refute File.exists?(Path.join(target, ".desktop-runtime-profile"))
    refute File.exists?(Path.join(target, "native"))

    {retry_output, retry_process_exit} =
      System.cmd(mix, args, cd: root, env: env, stderr_to_stdout: true)

    assert retry_process_exit == 1
    assert retry_output =~ "stage arguments (stage exit 2; Mix task exit 1)"
    assert retry_output =~ "destination already exists"
    refute retry_output =~ "scaffold created"
    assert File.read!(events_path) == "help phx.new\nphx.new\n"
    assert File.read!(generated_user_file) == "user data from partial generator\n"
    assert File.read!(partial_marker) == "generator stopped after writing partial output\n"
    assert File.read!(generated_mix_file) == generated_mix_contents
    assert File.read!(Path.join(target, "config/config.exs")) == "import Config\n"
    assert File.read!(parent_file) == "keep parent data\n"
    refute File.exists?(Path.join(target, ".desktop-runtime-profile"))
    refute File.exists?(Path.join(target, "native"))
  end

  defp failure_adapters(test_pid, failed_stage, installer_message \\ "fixture installer failure") do
    %{
      toolchain: fn ->
        send(test_pid, {:stage, :toolchain})
        {:ok, "/fixture/mix"}
      end,
      generator_preflight: fn _mix_path, _plan ->
        send(test_pid, {:stage, :generator_preflight})
        :ok
      end,
      generator: fn _mix_path, plan ->
        send(test_pid, {:stage, :generator})

        if failed_stage == :generator do
          File.mkdir_p!(plan.target_path)
          File.write!(Path.join(plan.target_path, "failure-fixture.marker"), "preserve me\n")
          {:error, 23, "fixture generator failure"}
        else
          create_generated_project!(plan)
          :ok
        end
      end,
      installer: fn _plan ->
        send(test_pid, {:stage, :installer})

        if failed_stage == :installer do
          {:error, 17, installer_message}
        else
          :ok
        end
      end,
      native_scaffold: fn plan ->
        send(test_pid, {:stage, :native_scaffold})

        if failed_stage == :native_scaffold do
          File.write!(Path.join(plan.target_path, "failure-fixture.marker"), "preserve me\n")
          {:error, 19, "fixture native scaffold failure"}
        else
          :ok
        end
      end,
      scaffold_validation: fn _plan ->
        send(test_pid, {:stage, :scaffold_validation})
        :ok
      end
    }
  end

  defp create_generated_project!(plan) do
    File.mkdir_p!(Path.join(plan.target_path, "config"))
    File.mkdir_p!(Path.join(plan.target_path, "lib"))
    File.write!(Path.join(plan.target_path, "mix.exs"), "defmodule Sample.MixProject do\nend\n")
    File.write!(Path.join(plan.target_path, "config/config.exs"), "import Config\n")
    File.write!(Path.join(plan.target_path, "lib/#{plan.app}.ex"), "defmodule Sample do\nend\n")
    File.write!(Path.join(plan.target_path, "failure-fixture.marker"), "preserve me\n")
  end

  defp write_desktop_new_fixture_project!(root) do
    desktop_setup_path = File.cwd!()
    owl_path = Path.join(desktop_setup_path, "deps/owl")

    File.write!(
      Path.join(root, "mix.exs"),
      """
      defmodule DesktopNewProcessFixture.MixProject do
        use Mix.Project

        def project do
          [
            app: :desktop_new_process_fixture,
            version: "0.1.0",
            deps: [
              {:desktop_setup, path: #{inspect(desktop_setup_path)}, only: [:dev, :test], env: :dev},
              {:owl, path: #{inspect(owl_path)}, override: true}
            ]
          ]
        end

        def application, do: [extra_applications: [:logger]]
      end
      """
    )
  end

  defp write_fake_mix!(fake_mix) do
    File.write!(
      fake_mix,
      """
      #!/bin/sh
      set -eu

      case "$1 ${2:-}" in
        "help phx.new")
          printf 'help phx.new\\n' >> "$DESKTOP_NEW_FAKE_EVENTS"
          printf '%s\\n' '--no-install --no-version-check --database sqlite3 --no-ecto'
          exit 0
          ;;
        "phx.new "*)
          target="$2"
          printf 'phx.new\\n' >> "$DESKTOP_NEW_FAKE_EVENTS"
          mkdir -p "$target/config" "$target/lib"
          printf 'defmodule Partial.MixProject do\\nend\\n' > "$target/mix.exs"
          printf 'import Config\\n' > "$target/config/config.exs"
          printf 'defmodule Partial do\\nend\\n' > "$target/lib/sample_process_failure.ex"
          printf 'user data from partial generator\\n' > "$target/user-data.txt"
          printf 'generator stopped after writing partial output\\n' > "$target/.partial-generation"
          exit 23
          ;;
        *)
          printf 'unexpected fake Mix arguments\\n' >&2
          exit 97
          ;;
      esac
      """
    )

    File.chmod!(fake_mix, 0o755)
  end

  defp receive_stage_event do
    receive do
      {:stage, stage} -> stage
    after
      1_000 -> flunk("expected a desktop.new stage callback")
    end
  end

  defp fixture_dir! do
    DesktopSetup.Test.TempDir.create!("desktop-new")
  end

  defp turso_checkout!(root, checkout_name \\ "turso_ex") do
    checkout = Path.join(root, checkout_name)

    packages = [
      {checkout, :turso_ex, nil},
      {Path.join(checkout, "native-assets/ios-device"), :turso_ex_ios_device,
       "priv/native/ios/aarch64-apple-ios/libturso_ex.a"},
      {Path.join(checkout, "native-assets/ios-simulator"), :turso_ex_ios_simulator,
       "priv/native/ios/aarch64-apple-ios-sim/libturso_ex.a"},
      {Path.join(checkout, "native-assets/android-arm64-v8a"), :turso_ex_android_arm64,
       "priv/native/android/aarch64-linux-android/libturso_ex.a"}
    ]

    Enum.each(packages, fn {package_root, app, archive} ->
      File.mkdir_p!(package_root)

      File.write!(Path.join(package_root, "mix.exs"), """
      defmodule Sample.MixProject do
        use Mix.Project
        def project, do: [app: #{inspect(app)}]
      end
      """)

      if archive do
        archive_path = Path.join(package_root, archive)
        File.mkdir_p!(Path.dirname(archive_path))
        archive_contents = "synthetic archive"
        File.write!(archive_path, archive_contents)

        checksum = :crypto.hash(:sha256, archive_contents) |> Base.encode16(case: :lower)

        File.write!(
          Path.join(package_root, "priv/native/SHA256SUMS"),
          "#{checksum}  #{archive}\n"
        )
      end
    end)

    checkout
  end
end
