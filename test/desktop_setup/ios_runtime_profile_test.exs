defmodule DesktopSetup.IosRuntimeProfileTest do
  use ExUnit.Case, async: false

  alias DesktopSetup.IosRuntimeProfile

  defmodule FixtureProject do
    def project, do: Process.get({__MODULE__, :config})
  end

  @tag :tmp_dir
  test "no database does not inspect unused repo sources or load app code", %{tmp_dir: root} do
    write(root, "lib/unused.ex", "raise \"must never run\"\ndefmodule Fixture.Unused do end")
    assert detect(root, [], []) == {:ok, "none"}
    refute File.exists?(Path.join(root, "_build"))
    refute Code.loaded?(Fixture.Unused)
  end

  for {adapter, profile} <- [{"TursoEx.Ecto", "turso"}, {"Ecto.Adapters.SQLite3", "exqlite"}] do
    @tag :tmp_dir
    test "configured #{adapter} source selects #{profile} without compiling", %{tmp_dir: root} do
      write(root, "lib/repo.ex", """
      defmodule Fixture.Repo do
        use Ecto.Repo, otp_app: :profile_fixture, adapter: #{unquote(adapter)}
        raise "compilation is forbidden"
        def __adapter__, do: raise("must not call repo")
      end
      """)

      assert detect(root, [ecto_repos: [Fixture.Repo]], []) == {:ok, unquote(profile)}
      refute Code.loaded?(Fixture.Repo)
      refute File.exists?(Path.join(root, "_build"))
    end
  end

  @tag :tmp_dir
  test "direct Turso macro and multiple same-adapter repos are accepted", %{tmp_dir: root} do
    write(root, "lib/repos.ex", """
    defmodule Fixture.One do
      use TursoEx.Ecto, otp_app: :profile_fixture
    end
    defmodule Fixture.Two do
      use Ecto.Repo, otp_app: :profile_fixture, adapter: TursoEx.Ecto
    end
    """)

    assert detect(root, [ecto_repos: [Fixture.One, Fixture.Two]], []) == {:ok, "turso"}
  end

  @tag :tmp_dir
  test "mixed configured adapters fail instead of preferring either", %{tmp_dir: root} do
    repos(root)
    assert {:error, message} = detect(root, [ecto_repos: [Fixture.Turso, Fixture.SQLite]], [])
    assert message =~ "mix Turso and SQLite"
    assert message =~ "--profile"
  end

  @tag :tmp_dir
  test "conventional network databases require no optional native profile", %{tmp_dir: root} do
    for adapter <- ["Ecto.Adapters.Postgres", "Ecto.Adapters.MyXQL"] do
      write(
        root,
        "lib/network.ex",
        "defmodule Fixture.Network do\nuse Ecto.Repo, adapter: #{adapter}\nend"
      )

      assert detect(root, [ecto_repos: [Fixture.Network]], []) == {:ok, "none"}
      repos(root)
      assert detect(root, [ecto_repos: [Fixture.Network, Fixture.SQLite]], []) == {:ok, "exqlite"}
      assert detect(root, [ecto_repos: [Fixture.Network, Fixture.Turso]], []) == {:ok, "turso"}
    end
  end

  @tag :tmp_dir
  test "only configured repo modules count, not deps, strings or module names", %{tmp_dir: root} do
    repos(root)
    write(root, "deps/fake/lib/repo.ex", "not valid elixir")

    write(
      root,
      "lib/other.ex",
      "defmodule Fixture.TursoRepo do\n @text \"adapter: TursoEx.Ecto\"\nend"
    )

    assert detect(root, [ecto_repos: [Fixture.SQLite]], []) == {:ok, "exqlite"}
  end

  @tag :tmp_dir
  test "active environment and target imports determine configured repos", %{tmp_dir: root} do
    repos(root)

    write(root, "config/config.exs", """
    import Config
    config :profile_fixture, ecto_repos: [Fixture.Turso]
    import_config "\#{config_env()}.exs"
    if config_target() == :ios, do: config(:profile_fixture, ecto_repos: [Fixture.SQLite])
    """)

    write(root, "config/test.exs", "import Config\nconfig :profile_fixture, ecto_repos: []")
    write(root, "config/dev.exs", "import Config")
    assert in_project(root, [], :test, :host) == {:ok, "none"}
    assert in_project(root, [], :dev, :host) == {:ok, "turso"}
    assert in_project(root, [], :dev, :ios) == {:ok, "exqlite"}
  end

  @tag :tmp_dir
  test "iOS release context selects its adapter without changing the invoking Mix context", %{
    tmp_dir: root
  } do
    repos(root)

    write(root, "config/config.exs", """
    import Config
    config :profile_fixture, ecto_repos: [Fixture.SQLite]
    import_config "\#{config_env()}.exs"
    """)

    write(root, "config/dev.exs", "import Config")

    write(root, "config/prod.exs", """
    import Config
    if config_target() == :ios do
      config :profile_fixture, ecto_repos: [Fixture.Turso]
    end
    """)

    in_project(root, [], :dev, :host, fn ->
      before_env = Application.get_all_env(:profile_fixture)
      before_apps = Application.started_applications()

      assert IosRuntimeProfile.detect() == {:ok, "exqlite"}
      assert IosRuntimeProfile.detect(:prod, :host) == {:ok, "exqlite"}
      assert IosRuntimeProfile.detect(:dev, :ios) == {:ok, "exqlite"}
      assert IosRuntimeProfile.detect(:prod, :ios) == {:ok, "turso"}
      assert Mix.env() == :dev
      assert Mix.target() == :host
      assert Application.get_all_env(:profile_fixture) == before_env
      assert Application.started_applications() == before_apps
      refute Code.loaded?(Fixture.Turso)
      refute Code.loaded?(Fixture.SQLite)
    end)

    refute File.exists?(Path.join(root, "_build"))
  end

  @tag :tmp_dir
  test "custom config and active elixirc paths are used", %{tmp_dir: root} do
    write(
      root,
      "settings/build.exs",
      "import Config\nconfig :profile_fixture, ecto_repos: [Fixture.Repo]"
    )

    write(
      root,
      "source/repo.ex",
      "defmodule Fixture.Repo do\nuse Ecto.Repo, adapter: Ecto.Adapters.SQLite3\nend"
    )

    assert in_project(root, config_path: "settings/build.exs", elixirc_paths: ["source"]) ==
             {:ok, "exqlite"}
  end

  @tag :tmp_dir
  test "configuration read does not mutate application env and runtime config is not run", %{
    tmp_dir: root
  } do
    write(root, "config/runtime.exs", "raise \"runtime config must not run\"")
    before = Application.get_all_env(:profile_fixture)
    assert detect(root, [ecto_repos: []], []) == {:ok, "none"}
    assert Application.get_all_env(:profile_fixture) == before
  end

  @tag :tmp_dir
  test "aliases and nested repo modules are resolved without evaluating macros", %{tmp_dir: root} do
    write(root, "lib/repo.ex", """
    alias Ecto.Adapters.SQLite3, as: SQLite
    defmodule Fixture do
      defmodule Nested do
        alias Ecto.Repo, as: Repo
        use Repo, adapter: SQLite
      end
    end
    """)

    assert detect(root, [ecto_repos: [Fixture.Nested]], []) == {:ok, "exqlite"}
  end

  @tag :tmp_dir
  test "module-relative alias AST returns explicit guidance instead of raising", %{tmp_dir: root} do
    for source <- [
          """
          defmodule Fixture do
            defmodule __MODULE__.Repo do
              use Ecto.Repo, adapter: Ecto.Adapters.SQLite3
            end
          end
          """,
          """
          defmodule Fixture.Repo do
            alias __MODULE__.Local, as: Ecto
            use Ecto.Repo, adapter: Ecto.Adapters.Postgres
          end
          """,
          """
          defmodule Fixture.Repo do
            use Ecto.Repo, adapter: __MODULE__.Adapter
          end
          """
        ] do
      write(root, "lib/repo.ex", source)
      assert {:error, message} = detect(root, [ecto_repos: [Fixture.Repo]], [])
      assert message =~ "--profile"
    end
  end

  @tag :tmp_dir
  test "grouped aliases in or around a configured repo cannot hide adapter shadowing", %{
    tmp_dir: root
  } do
    for source <- [
          """
          alias Custom.{Ecto}
          defmodule Fixture.Repo do
            use Ecto.Repo, adapter: Ecto.Adapters.Postgres
          end
          """,
          """
          defmodule Fixture.Repo do
            alias Custom.{Ecto}
            use Ecto.Repo, adapter: Ecto.Adapters.Postgres
          end
          """
        ] do
      write(root, "lib/repo.ex", source)
      assert {:error, message} = detect(root, [ecto_repos: [Fixture.Repo]], [])
      assert message =~ "unsupported alias declaration"
      assert message =~ "--profile"
    end

    repos(root)
    assert detect(root, [ecto_repos: [Fixture.SQLite]], []) == {:ok, "exqlite"}
  end

  @tag :tmp_dir
  test "missing, dynamic, unknown, conditional and duplicate repo declarations fail closed", %{
    tmp_dir: root
  } do
    for source <- [
          "defmodule Fixture.Other do end",
          "defmodule Fixture.Repo do\nuse Ecto.Repo, adapter: Application.compile_env(:profile_fixture, :adapter)\nend",
          "if true do\ndefmodule Fixture.Repo do\nuse Ecto.Repo, adapter: TursoEx.Ecto\nend\nend",
          "defmodule Fixture.Repo do\nif true, do: use(Ecto.Repo, adapter: TursoEx.Ecto)\nend",
          "defmodule Fixture.Repo do\nuse MyCustomRepo\nend",
          "defmodule Fixture.Repo do\nuse Ecto.Repo, adapter: Ecto.Adapters.SQLite3, adapter: TursoEx.Ecto\nend",
          "defmodule Fixture.Repo do\nuse TursoEx.Ecto\nend\ndefmodule Fixture.Repo do\nuse TursoEx.Ecto\nend"
        ] do
      write(root, "lib/repo.ex", source)
      assert {:error, message} = detect(root, [ecto_repos: [Fixture.Repo]], [])
      assert message =~ "--profile"
    end
  end

  @tag :tmp_dir
  test "invalid configured repo list and invalid config return actionable errors", %{
    tmp_dir: root
  } do
    for value <- [nil, "Fixture.Repo", [nil], [:not_a_module]] do
      assert {:error, message} = detect(root, [ecto_repos: value], [])
      assert message =~ ":ecto_repos"
    end

    write(root, "config/config.exs", "raise \"secret must not be repeated\"")
    assert {:error, message} = in_project(root, [])
    refute message =~ "secret must"
    assert message =~ "MIX_ENV"
  end

  @tag :tmp_dir
  test "umbrella root considers configured child apps and each child's source paths", %{
    tmp_dir: root
  } do
    for {app, module, source_path, adapter} <- [
          {:profile_child_a, "ProfileChildA", "sources", "TursoEx.Ecto"},
          {:profile_child_b, "ProfileChildB", "lib", "Ecto.Adapters.SQLite3"}
        ] do
      write(root, "apps/#{app}/mix.exs", """
      defmodule #{module}.MixProject do
        use Mix.Project
        def project, do: [app: :#{app}, version: "0.1.0", elixirc_paths: ["#{source_path}"]]
      end
      """)

      write(
        root,
        "apps/#{app}/#{source_path}/repo.ex",
        "defmodule #{module}.Repo do\nuse Ecto.Repo, adapter: #{adapter}\nend"
      )
    end

    write(root, "config/config.exs", """
    import Config
    config :profile_child_a, ecto_repos: [ProfileChildA.Repo]
    config :profile_child_b, ecto_repos: []
    config :unrelated_dependency, ecto_repos: [Unrelated.Repo]
    """)

    assert in_project(root, apps_path: "apps", app: nil) == {:ok, "turso"}

    write(root, "config/config.exs", """
    import Config
    config :profile_child_a, ecto_repos: [ProfileChildA.Repo]
    config :profile_child_b, ecto_repos: [ProfileChildB.Repo]
    """)

    assert {:error, message} = in_project(root, apps_path: "apps", app: nil)
    assert message =~ "mix Turso and SQLite"

    assert in_project(Path.join(root, "apps/profile_child_b"),
             app: :profile_child_b,
             config_path: "../../config/config.exs"
           ) == {:ok, "exqlite"}

    refute File.exists?(Path.join(root, "_build"))
  end

  defp repos(root) do
    write(root, "lib/repos.ex", """
    defmodule Fixture.Turso do
      use Ecto.Repo, adapter: TursoEx.Ecto
    end
    defmodule Fixture.SQLite do
      use Ecto.Repo, adapter: Ecto.Adapters.SQLite3
    end
    """)
  end

  defp detect(root, config, project_options) do
    write(
      root,
      "config/config.exs",
      "import Config\nconfig :profile_fixture, #{inspect(config)}\n"
    )

    in_project(root, project_options)
  end

  defp in_project(root, options, env \\ :test, target \\ :host) do
    in_project(root, options, env, target, &IosRuntimeProfile.detect/0)
  end

  defp in_project(root, options, env, target, fun) do
    old_env = Mix.env()
    old_target = Mix.target()
    previous = Process.get({FixtureProject, :config})
    config = Keyword.merge([app: :profile_fixture, version: "0.1.0", deps: []], options)
    Process.put({FixtureProject, :config}, config)
    Mix.env(env)
    Mix.target(target)
    Mix.Project.push(FixtureProject, Path.join(root, "mix.exs"))

    try do
      File.cd!(root, fun)
    after
      Mix.Project.pop()
      Mix.env(old_env)
      Mix.target(old_target)
      Process.put({FixtureProject, :config}, previous)
    end
  end

  defp write(root, relative, contents) do
    path = Path.join(root, relative)
    File.mkdir_p!(Path.dirname(path))
    File.write!(path, contents)
  end
end
