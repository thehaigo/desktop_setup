defmodule MobileSetup.InstallTursoTransitionTest do
  use ExUnit.Case, async: false

  @turso_install_args [
    "--database",
    "turso",
    "--turso-ex-path",
    "local turso_ex",
    "--skip-deps",
    "--skip-format",
    "--defer-success"
  ]

  test "mobile.install upgrades and reinstalls an unchanged SQLite scaffold" do
    fixture = install_fixture!()
    on_exit(fn -> File.rm_rf!(fixture.root) end)

    assert File.read!(fixture.application_path) =~ "database.sq3"
    assert File.read!(fixture.repo_path) =~ "Ecto.Adapters.SQLite3"
    assert File.read!(fixture.profile_path) == "format=1\ndatabase=sqlite\nnifs=exqlite\n"

    run_install!(fixture.root, @turso_install_args)

    turso_application = File.read!(fixture.application_path)
    assert turso_application =~ "database.db"
    assert turso_application =~ "SampleApp.Repo.migration()"
    assert turso_application =~ "TursoEx.child_spec(sync_config)"
    assert File.read!(fixture.repo_path) =~ "adapter: TursoEx.Ecto"

    assert File.read!(fixture.mix_path) =~ "{:turso_ex, path: \"local turso_ex\"}"
    refute File.read!(fixture.mix_path) =~ "{:ecto_sqlite3,"
    assert File.read!(fixture.profile_path) == "format=1\ndatabase=turso\nnifs=turso_ex\n"
    assert {:ok, :turso_ex} = MobileSetup.AndroidNifAssets.read_profile(fixture.root)

    run_install!(fixture.root, @turso_install_args)

    assert File.read!(fixture.application_path) == turso_application
    assert File.read!(fixture.repo_path) =~ "adapter: TursoEx.Ecto"
    assert File.read!(fixture.profile_path) == "format=1\ndatabase=turso\nnifs=turso_ex\n"
    assert File.read!(fixture.legacy_database_path) == "existing SQLite bytes"
  end

  test "mobile.install adds the patched Saxy override exactly once to an existing scaffold" do
    fixture = install_fixture!()
    on_exit(fn -> File.rm_rf!(fixture.root) end)

    # A comment mentioning the old dependency is not a declaration.
    File.write!(fixture.mix_path, "\n# {:saxy, \"~> 1.4.0\"}\n", [:append])
    override = ~s({:saxy, "~> 1.7.0", override: true})

    run_install!(fixture.root, @turso_install_args)
    assert File.read!(fixture.mix_path) =~ override

    run_install!(fixture.root, @turso_install_args)
    assert length(:binary.matches(File.read!(fixture.mix_path), override)) == 1
  end

  test "mobile.install leaves a user's explicitly declared Saxy dependency alone" do
    fixture = install_fixture!()
    on_exit(fn -> File.rm_rf!(fixture.root) end)

    explicit_dep = ~s({:saxy, "~> 1.8", override: true})
    original = File.read!(fixture.mix_path)

    File.write!(
      fixture.mix_path,
      String.replace(original, "{:desktop,", "#{explicit_dep},\n      {:desktop,")
    )

    run_install!(fixture.root, @turso_install_args)

    updated = File.read!(fixture.mix_path)
    assert updated =~ explicit_dep
    assert length(:binary.matches(updated, "{:saxy,")) == 1
  end

  test "mobile.install accepts the untouched Phoenix context module on first Turso setup" do
    fixture = install_fixture!()
    on_exit(fn -> File.rm_rf!(fixture.root) end)

    File.write!(fixture.application_path, phoenix_context_module())
    File.rm!(fixture.profile_path)

    run_install!(fixture.root, @turso_install_args)

    assert File.read!(fixture.application_path) =~ "Path.join(config_dir(), \"database.db\")"
    assert File.read!(fixture.repo_path) =~ "adapter: TursoEx.Ecto"
    assert File.read!(fixture.profile_path) == "format=1\ndatabase=turso\nnifs=turso_ex\n"
  end

  test "custom application edits fail closed before any project files are changed" do
    fixture = install_fixture!()
    on_exit(fn -> File.rm_rf!(fixture.root) end)

    custom_source =
      File.read!(fixture.application_path)
      |> String.replace("\nend\n", "\n  def user_owned_startup_hook, do: :keep\nend\n")

    File.write!(fixture.application_path, custom_source)

    paths = [
      fixture.application_path,
      fixture.repo_path,
      fixture.mix_path,
      Path.join(fixture.root, "config/config.exs"),
      Path.join(fixture.root, "lib/sample_app_web/endpoint.ex"),
      Path.join(fixture.root, "config/runtime.exs"),
      fixture.profile_path
    ]

    before = Map.new(paths, &{&1, File.read!(&1)})

    assert_raise Mix.Error,
                 ~r/No files were changed.*merge custom application code manually/s,
                 fn ->
                   run_install!(fixture.root, @turso_install_args)
                 end

    assert Map.new(paths, &{&1, File.read!(&1)}) == before
    assert File.read!(fixture.legacy_database_path) == "existing SQLite bytes"
  end

  test "Turso installer rejects an Android target before modifying the app" do
    fixture = install_fixture!()
    on_exit(fn -> File.rm_rf!(fixture.root) end)
    before = File.read!(fixture.mix_path)

    assert_raise Mix.Error, ~r/Turso currently supports the iOS runtime only/, fn ->
      run_install!(fixture.root, ["--os", "android"] ++ @turso_install_args)
    end

    assert File.read!(fixture.mix_path) == before
    assert File.read!(fixture.profile_path) == "format=1\ndatabase=sqlite\nnifs=exqlite\n"
  end

  test "an unknown runtime profile fails before changing the app" do
    fixture = install_fixture!()
    on_exit(fn -> File.rm_rf!(fixture.root) end)
    File.write!(fixture.profile_path, "format=1\ndatabase=custom\nnifs=custom\n")

    before = %{
      mix: File.read!(fixture.mix_path),
      app: File.read!(fixture.application_path),
      repo: File.read!(fixture.repo_path),
      config: File.read!(Path.join(fixture.root, "config/config.exs")),
      profile: File.read!(fixture.profile_path)
    }

    assert_raise Mix.Error, ~r/unknown \.desktop-runtime-profile/, fn ->
      run_install!(fixture.root, @turso_install_args)
    end

    assert File.read!(fixture.mix_path) == before.mix
    assert File.read!(fixture.application_path) == before.app
    assert File.read!(fixture.repo_path) == before.repo
    assert File.read!(Path.join(fixture.root, "config/config.exs")) == before.config
    assert File.read!(fixture.profile_path) == before.profile
  end

  defp run_install!(root, args) do
    File.cd!(root, fn -> Mix.Tasks.Mobile.Install.run(args) end)
  end

  defp install_fixture! do
    root = MobileSetup.Test.TempDir.create!("desktop-install-turso-transition")
    app_path = Path.join(root, "lib/sample_app.ex")
    repo_path = Path.join(root, "lib/sample_app/repo.ex")
    config_path = Path.join(root, "config/config.exs")
    mix_path = Path.join(root, "mix.exs")
    profile_path = Path.join(root, ".desktop-runtime-profile")
    legacy_database_path = Path.join(root, "legacy.sqlite3")

    for path <- [
          Path.dirname(app_path),
          Path.dirname(repo_path),
          Path.dirname(config_path),
          Path.join(root, "lib/sample_app_web"),
          Path.join(root, "assets/js"),
          Path.join(root, "config")
        ] do
      File.mkdir_p!(path)
    end

    File.write!(mix_path, mix_project())
    File.write!(config_path, config_file(legacy_database_path))
    File.write!(Path.join(root, "config/runtime.exs"), "import Config\n")
    File.write!(Path.join(root, "config/prod.exs"), "import Config\n")
    File.write!(Path.join(root, "lib/sample_app_web/endpoint.ex"), endpoint_file())
    File.write!(repo_path, repo_file())
    File.write!(Path.join(root, "assets/js/app.js"), "const app = true;\n")
    File.write!(profile_path, "format=1\ndatabase=sqlite\nnifs=exqlite\n")
    File.write!(legacy_database_path, "existing SQLite bytes")
    write_turso_checkout!(Path.join(root, "local turso_ex"))

    config = %{
      app_name: "sample_app",
      app_namespace: "SampleApp",
      app_config_path: config_path,
      current_path: root
    }

    File.write!(
      app_path,
      Mix.Tasks.Mobile.Install.application_body(
        "sample_app",
        "SampleApp",
        config_path,
        :sqlite,
        true,
        root
      )
    )

    Map.merge(config, %{
      root: root,
      application_path: app_path,
      repo_path: repo_path,
      mix_path: mix_path,
      profile_path: profile_path,
      legacy_database_path: legacy_database_path
    })
  end

  defp mix_project do
    """
    defmodule SampleApp.MixProject do
      use Mix.Project

      def project do
        [app: :sample_app, version: "0.1.0", deps: deps()]
      end

      def application, do: [mod: {SampleApp.Application, []}]

      defp deps do
        [
          {:desktop, "~> 1.5"},
          {:ecto_sql, "~> 3.13"},
          {:ecto_sqlite3, "~> 0.25"},
          {:req, "~> 0.5"}
        ]
      end
    end
    """
  end

  defp config_file(legacy_database_path) do
    """
    import Config

    config :sample_app, SampleApp.Repo,
      database: #{inspect(legacy_database_path)}

    config :sample_app, SampleAppWeb.Endpoint,
      url: [host: "localhost"],
      adapter: Bandit.PhoenixAdapter,
      server: false
    """
  end

  defp endpoint_file do
    """
    defmodule SampleAppWeb.Endpoint do
      @session_options [store: :cookie]
    end
    """
  end

  defp phoenix_context_module do
    """
    defmodule SampleApp do
      @moduledoc \"\"\"
      SampleApp keeps the contexts that define your domain
      and business logic.

      Contexts are also responsible for managing your data, regardless
      if it comes from the database, an external API or others.
      \"\"\"
    end
    """
  end

  defp repo_file do
    """
    defmodule SampleApp.Repo do
      use Ecto.Repo,
        otp_app: :sample_app,
        adapter: Ecto.Adapters.SQLite3
    end
    """
  end

  defp write_turso_checkout!(root) do
    packages = [
      {root, :turso_ex, nil},
      {Path.join(root, "native-assets/ios-device"), :turso_ex_ios_device,
       "priv/native/ios/aarch64-apple-ios/libturso_ex.a"},
      {Path.join(root, "native-assets/ios-simulator"), :turso_ex_ios_simulator,
       "priv/native/ios/aarch64-apple-ios-sim/libturso_ex.a"},
      {Path.join(root, "native-assets/android-arm64-v8a"), :turso_ex_android_arm64,
       "priv/native/android/aarch64-linux-android/libturso_ex.a"}
    ]

    Enum.each(packages, fn {package_root, app, archive} ->
      File.mkdir_p!(package_root)

      File.write!(
        Path.join(package_root, "mix.exs"),
        """
        defmodule TursoFixture.MixProject do
          use Mix.Project
          def project, do: [app: #{inspect(app)}]
        end
        """
      )

      if archive do
        archive_path = Path.join(package_root, archive)
        File.mkdir_p!(Path.dirname(archive_path))
        contents = "fixture archive"
        File.write!(archive_path, contents)
        checksum = :crypto.hash(:sha256, contents) |> Base.encode16(case: :lower)

        File.write!(
          Path.join(package_root, "priv/native/SHA256SUMS"),
          "#{checksum}  #{archive}\n"
        )
      end
    end)
  end
end
