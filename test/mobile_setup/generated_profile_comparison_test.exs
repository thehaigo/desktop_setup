defmodule MobileSetup.GeneratedProfileComparisonTest do
  use ExUnit.Case, async: false

  alias MobileSetup.AndroidRuntimeHandoff
  alias MobileSetup.New

  @abis ["arm64-v8a", "armeabi-v7a", "x86_64"]

  @moduledoc """
  Host-only regression for the app-profile handoff and Android template selection.

  The generator adapter writes a deterministic Phoenix-shaped fixture. This exercises
  the desktop installer and real Android scaffold/profile code without invoking
  phx.new, fetching dependencies, building an app, or contacting a device.
  """

  test "no-DB and SQLite scaffolds preserve slug-normalized web assets and select only required NIF ZIPs" do
    root = MobileSetup.Test.TempDir.create!("generated-profile-comparison")
    on_exit(fn -> File.rm_rf!(root) end)

    no_db = generate!(root, "profile_none", :none)
    sqlite = generate!(root, "profile_sqlite", :sqlite)

    assert File.read!(Path.join(no_db, ".desktop-runtime-profile")) ==
             New.runtime_profile_contents(%{database: :none})

    assert File.read!(Path.join(sqlite, ".desktop-runtime-profile")) ==
             New.runtime_profile_contents(%{database: :sqlite})

    for app <- [no_db, sqlite] do
      assert File.read!(Path.join(app, "mix.exs")) =~
               ~s({:saxy, "~> 1.7.0", override: true})
    end

    no_db_assets = web_assets(no_db)
    sqlite_assets = web_assets(sqlite)

    assert Map.keys(no_db_assets) == Map.keys(sqlite_assets)

    assert normalize_web_assets(no_db_assets, "profile_none") ==
             normalize_web_assets(sqlite_assets, "profile_sqlite")

    refute no_db_assets["js/app.js"] == sqlite_assets["js/app.js"]
    refute no_db_assets["css/app.css"] == sqlite_assets["css/app.css"]

    no_db_native_assets = android_assets(no_db)
    sqlite_native_assets = android_assets(sqlite)
    expected_nifs = MapSet.new(Enum.map(@abis, &"#{&1}-nif-exqlite.zip"))

    assert MapSet.difference(
             MapSet.new(Map.keys(sqlite_native_assets)),
             MapSet.new(Map.keys(no_db_native_assets))
           ) ==
             expected_nifs

    assert Map.drop(sqlite_native_assets, MapSet.to_list(expected_nifs)) == no_db_native_assets

    for abi <- @abis do
      path = Path.join([sqlite, "native/android/app/src/main/assets", "#{abi}-nif-exqlite.zip"])
      assert :ok = AndroidRuntimeHandoff.verify_nif_archive(path, abi)
    end
  end

  defp generate!(root, app, database) do
    target = Path.join(root, app)
    database_arg = if database == :none, do: "none", else: "sqlite"

    adapters = %{
      toolchain: fn -> {:ok, "fixture-mix"} end,
      generator_preflight: fn _mix_path, _plan -> :ok end,
      generator: fn _mix_path, plan ->
        write_phoenix_fixture!(plan)
        :ok
      end
    }

    assert {:ok, _plan} =
             Mix.Tasks.Mobile.New.execute(
               [target, "--os", "android", "--database", database_arg],
               adapters
             )

    target
  end

  defp write_phoenix_fixture!(plan) do
    app = plan.app
    namespace = Macro.camelize(app)
    config_dir = Path.join(plan.target_path, "config")
    lib_dir = Path.join(plan.target_path, "lib")
    assets_dir = Path.join(plan.target_path, "assets")

    for dir <- [
          config_dir,
          Path.join(lib_dir, "#{app}_web"),
          Path.join(assets_dir, "css"),
          Path.join(assets_dir, "js"),
          Path.join(assets_dir, "vendor")
        ],
        do: File.mkdir_p!(dir)

    File.write!(
      Path.join(plan.target_path, "mix.exs"),
      mix_project(app, namespace, plan.database)
    )

    File.write!(
      Path.join(config_dir, "config.exs"),
      """
      import Config
      config :#{app}, #{namespace}Web.Endpoint,
        url: [host: "localhost"],
        adapter: Bandit.PhoenixAdapter
      """
    )

    File.write!(Path.join(config_dir, "runtime.exs"), "import Config\n")

    File.write!(
      Path.join(lib_dir, "#{app}.ex"),
      "defmodule #{namespace}.Application do\n  use Application\nend\n"
    )

    File.write!(
      Path.join([lib_dir, "#{app}_web", "endpoint.ex"]),
      "defmodule #{namespace}Web.Endpoint do\n  @session_options [store: :cookie]\nend\n"
    )

    if plan.database == :sqlite do
      repo_dir = Path.join(lib_dir, app)
      File.mkdir_p!(repo_dir)

      File.write!(
        Path.join(repo_dir, "repo.ex"),
        "defmodule #{namespace}.Repo do\n  use Ecto.Repo, otp_app: :#{app}, adapter: Ecto.Adapters.SQLite3\nend\n"
      )
    end

    write_web_assets!(assets_dir, app)
  end

  defp mix_project(app, namespace, database) do
    deps =
      ["{:phoenix, \"~> 1.8\"}"] ++
        if(database == :sqlite, do: ["{:ecto_sqlite3, \"~> 0.25\"}"], else: [])

    deps_block = Enum.map_join(deps, ",\n", &"      #{&1}")

    """
    defmodule #{namespace}.MixProject do
      use Mix.Project

      def project do
        [app: :#{app}, version: "0.1.0", deps: deps()]
      end

      defp deps do
        [
    #{deps_block}
        ]
      end
    end
    """
  end

  defp write_web_assets!(assets_dir, app) do
    File.write!(
      Path.join([assets_dir, "js", "app.js"]),
      """
      import { Socket } from "phoenix"
      import { LiveSocket } from "phoenix_live_view"
      import { hooks as colocatedHooks } from "phoenix-colocated/#{app}"

      let liveSocket = new LiveSocket("/live", Socket, {hooks: colocatedHooks})
      liveSocket.connect()
      """
    )

    File.write!(
      Path.join([assets_dir, "css", "app.css"]),
      """
      @import "phoenix-colocated/#{app}/colocated.css";
      @source "../../lib/#{app}_web";
      @source "../../_build/dev/phoenix-colocated/#{app}/*/";
      """
    )

    File.write!(Path.join([assets_dir, "tsconfig.json"]), "{\"compilerOptions\":{}}\n")
    File.write!(Path.join([assets_dir, "vendor", "heroicons.js"]), "export default {};\n")
    File.write!(Path.join([assets_dir, "vendor", "topbar.js"]), "export default {};\n")
  end

  defp web_assets(app_root) do
    assets_root = Path.join(app_root, "assets")

    assets_root
    |> Path.join("**/*")
    |> Path.wildcard()
    |> Enum.filter(&File.regular?/1)
    |> Map.new(fn path ->
      {Path.relative_to(path, assets_root), File.read!(path)}
    end)
  end

  defp normalize_web_assets(assets, app) do
    Map.new(assets, fn {path, contents} ->
      {path, String.replace(contents, app, "<APP>")}
    end)
  end

  defp android_assets(app_root) do
    assets_root = Path.join(app_root, "native/android/app/src/main/assets")

    assets_root
    |> Path.join("*")
    |> Path.wildcard()
    |> Enum.filter(&File.regular?/1)
    |> Map.new(fn path ->
      {Path.basename(path), File.read!(path)}
    end)
  end
end
