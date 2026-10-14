defmodule DesktopSetup.InstallTemplateTest do
  use ExUnit.Case, async: true

  test "mobile reconnect source retains the default argument syntax" do
    source = Mix.Tasks.Desktop.Install.mobile_reconnect_body("SampleApp")

    assert source =~ "def start_link(opts \\\\ []) do"
    assert {:ok, _ast} = Code.string_to_quoted(source)
  end

  test "native window startup follows endpoint server configuration" do
    config_path = temp_config_path!("desktop_setup-bandit-config")

    File.write!(
      config_path,
      "config :sample_app, SampleAppWeb.Endpoint, server: true, adapter: Bandit.PhoenixAdapter"
    )

    on_exit(fn -> File.rm(config_path) end)

    source =
      Mix.Tasks.Desktop.Install.application_body(
        "sample_app",
        "SampleApp",
        config_path,
        :no_ecto
      )

    [_before, server_enabled_body] =
      String.split(
        source,
        "if Application.get_env(:sample_app, SampleAppWeb.Endpoint, [])[:server] do\n",
        parts: 2
      )

    [native_block | _rest] = String.split(server_enabled_body, "\n    end", parts: 2)

    assert native_block =~ "Bandit.PhoenixAdapter.server_info(SampleAppWeb.Endpoint, :http)"
    assert native_block =~ "Desktop.Window"
    assert source =~ "{Finch, name: SampleApp.Finch}"
    assert {:ok, _ast} = Code.string_to_quoted(source)
  end

  test "generated app startup can omit an unneeded Finch child" do
    config_path = temp_config_path!("desktop_setup-no-finch-config")

    File.write!(
      config_path,
      "config :sample_app, SampleAppWeb.Endpoint, adapter: Bandit.PhoenixAdapter"
    )

    on_exit(fn -> File.rm(config_path) end)

    source =
      Mix.Tasks.Desktop.Install.application_body(
        "sample_app",
        "SampleApp",
        config_path,
        :no_ecto,
        false
      )

    refute source =~ "{Finch, name: SampleApp.Finch}"
    assert source =~ "{Phoenix.PubSub, name: SampleApp.PubSub}"
    assert source =~ "SampleAppWeb.Endpoint"
    assert {:ok, _ast} = Code.string_to_quoted(source)
  end

  test "SQLite startup preserves existing repository configuration" do
    config_path = temp_config_path!("desktop_setup-sqlite-config")

    File.write!(
      config_path,
      "config :sample_app, SampleAppWeb.Endpoint, adapter: Bandit.PhoenixAdapter"
    )

    on_exit(fn -> File.rm(config_path) end)

    source =
      Mix.Tasks.Desktop.Install.application_body(
        "sample_app",
        "SampleApp",
        config_path,
        :sqlite
      )

    assert source =~
             "if @env != :test do\n          repo_config = Application.get_env(:sample_app, SampleApp.Repo, [])"

    assert source =~ "Keyword.put(repo_config, :database"
    assert source =~ "if @env != :test do\n          SampleApp.Repo.migration()\n        end"
    assert {:ok, _ast} = Code.string_to_quoted(source)
  end

  test "Turso startup uses a private database, runs migrations, and leaves sync opt-in" do
    config_path = temp_config_path!("desktop_setup-turso-config")

    File.write!(
      config_path,
      "config :sample_app, SampleAppWeb.Endpoint, adapter: Bandit.PhoenixAdapter"
    )

    on_exit(fn -> File.rm(config_path) end)

    source =
      Mix.Tasks.Desktop.Install.application_body(
        "sample_app",
        "SampleApp",
        config_path,
        :turso
      )

    assert source =~ "Path.join(config_dir(), \"database.db\")"
    assert source =~ "SampleApp.Repo.migration()"
    assert source =~ "TursoEx.child_spec(sync_config)"
    assert source =~ "def sync_after_auth(token)"
    assert source =~ "{:error, :sync_not_configured}"
    refute source =~ "TursoEx.update_token(repo_config, \""
    assert {:ok, _ast} = Code.string_to_quoted(source)
  end

  defp temp_config_path!(prefix) do
    root = DesktopSetup.Test.TempDir.create!(prefix)
    ExUnit.Callbacks.on_exit(fn -> File.rm_rf!(root) end)
    Path.join(root, "config.exs")
  end
end
