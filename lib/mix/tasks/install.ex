defmodule Mix.Tasks.Desktop.Install do
  @moduledoc "Installer Mix task for Elixir Desktop: `mix desktop.install`"
  use Mix.Task

  @shortdoc "Setup ElixirDesktop app"
  def run(args) do
    {parsed_args, _, _} =
      OptionParser.parse(args, strict: [namespace: :string, os: :string, database: :string])

    host_project_config = DesktopSetup.Util.get_host_project_config(parsed_args)
    database = get_database(host_project_config)

    update_config_exs_if_needed(host_project_config)
    update_endpoint_ex_if_needed(host_project_config)
    update_application_ex_if_needed(host_project_config, database)
    update_mobile_reconnect_ex_if_needed(host_project_config)
    update_mix_exs_application_if_needed(host_project_config)
    update_mix_exs_deps_if_needed(host_project_config, database)
    update_repo_ex_if_needed(host_project_config, database)
    update_prod_ex_if_needed(host_project_config, database)
    update_app_js_if_needed(host_project_config)
    rename_runtime_exs_if_needed(host_project_config)
    clean_build_path(host_project_config)
    format_config_files()

    IO.puts("\nYour Phoenix app is ready to use ElixirDesktop!\n")
    IO.puts("\nStart your Desktop app with: \n \n $ iex -S mix\n")
    :ok
  end

  defp update_config_exs_if_needed(%{app_config_path: path}) do
    # Update project's config.exs to modified for desktop if needed.
    replace_string = "http: [ip: {127, 0, 0, 1}, port: 10_000 + :rand.uniform(45_000)],"

    full_replace_string =
      Enum.join([
        replace_string,
        "\n",
        " server: true,",
        "\n",
        "secret_key_base: :crypto.strong_rand_bytes(32),",
        "\n"
      ])

    {:ok, app_config_body} = File.read(path)

    if String.contains?(app_config_body, replace_string) do
      IO.puts("config.exs already modified, skipping...")
    else
      Owl.IO.puts([Owl.Data.tag("* updating ", :yellow), "config/config.exs"])

      updated_app_config_body =
        String.replace(app_config_body, "url: [host: \"localhost\"],", full_replace_string)

      File.write!(path, updated_app_config_body)
    end
  end

  defp update_endpoint_ex_if_needed(%{endpoint_path: path, app_name: app_name}) do
    replace_string = "store: :ets"

    full_replace_string =
      "@session_options [\n store: :ets,\n key: \"_#{app_name}_key\",\n table: :session\n ]"

    {:ok, config_body} = File.read(path)

    if String.contains?(config_body, replace_string) do
      IO.puts("endpoint.ex already modified, skipping...")
    else
      Owl.IO.puts([Owl.Data.tag("* updating ", :yellow), "endpoint.ex"])

      updated_config_body =
        config_body
        |> String.replace(~r/@session_options \[[\s\S]*?\]/, full_replace_string)

      File.write!(path, updated_config_body)
    end
  end

  defp update_mobile_reconnect_ex_if_needed(%{
         current_path: current_path,
         app_name: app_name,
         app_namespace: app_namespace
       }) do
    path = Path.join([current_path, "lib", app_name, "mobile_reconnect.ex"])

    if File.exists?(path) do
      IO.puts("mobile_reconnect.ex already exists, skipping...")
    else
      Owl.IO.puts([Owl.Data.tag("* creating ", :yellow), "mobile_reconnect.ex"])
      File.mkdir_p!(Path.dirname(path))
      File.write!(path, mobile_reconnect_body(app_namespace))
    end
  end

  defp mobile_reconnect_body(app_namespace) do
    """
    defmodule #{app_namespace}.MobileReconnect do
      @moduledoc false

      use GenServer

      require Logger

      @subscribe_retry_ms 500
      @dedupe_window_ms 1_000

      def start_link(opts \\ []) do
        GenServer.start_link(__MODULE__, opts, name: __MODULE__)
      end

      @impl true
      def init(_opts) do
        {:ok, %{last_reconnect_at: nil}, {:continue, :subscribe}}
      end

      @impl true
      def handle_continue(:subscribe, state) do
        {:noreply, ensure_subscription(state)}
      end

      @impl true
      def handle_info(:subscribe, state) do
        {:noreply, ensure_subscription(state)}
      end

      def handle_info(:reconnect, state) do
        now = System.monotonic_time(:millisecond)

        if recent_reconnect?(state.last_reconnect_at, now) do
          Logger.debug("Mobile reconnect monitor ignored duplicate :reconnect event")
          {:noreply, state}
        else
          case recover_http_listener() do
            :ok ->
              Logger.info("Mobile reconnect monitor restored HTTP listener")

            {:error, reason} ->
              Logger.error("Mobile reconnect monitor failed to restore HTTP listener: \#{inspect(reason)}")
          end

          {:noreply, %{state | last_reconnect_at: now}}
        end
      end

      def handle_info(_message, state) do
        {:noreply, state}
      end

      defp ensure_subscription(state) do
        if Desktop.OS.type() == IOS do
          try do
            :ok = :wx.subscribe_events()
            Logger.info("Mobile reconnect monitor subscribed to bridge events")
            state
          catch
            :exit, reason ->
              Logger.warning("Mobile reconnect monitor subscribe failed: \#{inspect(reason)}")
              Process.send_after(self(), :subscribe, @subscribe_retry_ms)
              state
          end
        else
          state
        end
      end

      defp recent_reconnect?(nil, _now), do: false
      defp recent_reconnect?(last_reconnect_at, now), do: now - last_reconnect_at < @dedupe_window_ms

      defp recover_http_listener do
        cond do
          Code.ensure_loaded?(Bandit.PhoenixAdapter) and
              function_exported?(Bandit.PhoenixAdapter, :bandit_pid, 2) ->
            recover_bandit_listener()

          Code.ensure_loaded?(:ranch) ->
            recover_ranch_listener()

          true ->
            {:error, :unsupported_http_adapter}
        end
      end

      defp recover_bandit_listener do
        with {:ok, bandit_pid} <- apply(Bandit.PhoenixAdapter, :bandit_pid, [#{app_namespace}Web.Endpoint, :http]),
             :ok <- apply(ThousandIsland.Server, :suspend, [bandit_pid]),
             :ok <- apply(ThousandIsland.Server, :resume, [bandit_pid]) do
          :ok
        else
          reason ->
            Logger.warning("Bandit suspend/resume failed during mobile reconnect: \#{inspect(reason)}")
            restart_endpoint()
        end
      end

      defp recover_ranch_listener do
        with :ok <- apply(:ranch, :suspend_listener, [#{app_namespace}Web.Endpoint.HTTP]),
             :ok <- apply(:ranch, :resume_listener, [#{app_namespace}Web.Endpoint.HTTP]) do
          :ok
        else
          reason ->
            Logger.warning("Ranch suspend/resume failed during mobile reconnect: \#{inspect(reason)}")
            restart_endpoint()
        end
      end

      defp restart_endpoint do
        supervisor = #{app_namespace}.Supervisor
        child_id = #{app_namespace}Web.Endpoint

        with :ok <- terminate_endpoint(supervisor, child_id),
             {:ok, _pid} <- restart_endpoint(supervisor, child_id) do
          :ok
        else
          {:ok, _pid, _info} ->
            :ok

          {:error, :running} ->
            :ok

          {:error, reason} = error ->
            Logger.error("Endpoint restart failed during mobile reconnect: \#{inspect(reason)}")
            error
        end
      end

      defp terminate_endpoint(supervisor, child_id) do
        case Supervisor.terminate_child(supervisor, child_id) do
          :ok -> :ok
          {:error, :not_found} -> :ok
          {:error, reason} -> {:error, reason}
        end
      end

      defp restart_endpoint(supervisor, child_id) do
        case Supervisor.restart_child(supervisor, child_id) do
          {:ok, pid} -> {:ok, pid}
          {:ok, pid, info} -> {:ok, pid, info}
          {:error, reason} -> {:error, reason}
        end
      end
    end
    """
  end

  defp update_mix_exs_application_if_needed(%{
         mix_config_path: path,
         app_namespace: app_namespace
       }) do
    replace_string = "mod: {#{app_namespace}, []},"

    {:ok, config_body} = File.read(path)

    if String.contains?(config_body, replace_string) do
      IO.puts("mix.exs application already modified, skipping...")
    else
      Owl.IO.puts([Owl.Data.tag("* updating ", :yellow), "mix.exs"])

      updated_config_body =
        config_body
        |> String.replace(~r/#{app_namespace}.Application/, app_namespace)

      File.write!(path, updated_config_body)
    end
  end

  defp get_database(%{mix_config_path: path}) do
    {:ok, config_body} = File.read(path)

    cond do
      String.contains?(config_body, ":ecto_sqlite3") ->
        :sqlite

      String.contains?(config_body, ":postgrex") ->
        :postgresql

      true ->
        :no_ecto
    end
  end

  defp update_mix_exs_deps_if_needed(%{mix_config_path: path}, database) do
    replace_string = "{:desktop, \"~> 1.5\"}"

    {:ok, config_body} = File.read(path)

    if String.contains?(config_body, replace_string) do
      IO.puts("mix.exs deps already modified, skipping...")
    else
      Owl.IO.puts([Owl.Data.tag("* updating ", :yellow), "mix.exs"])

      updated_config_body =
        config_body
        |> String.replace(
          ~r/defp deps do\n    \[\n/,
          "defp deps do\n    \[\n       {:desktop, \"~> 1.5\"}, \n{:wx, \"~> 1.1\", hex: :bridge, targets: [:android, :ios]},\n {:plug_crypto, github: \"thehaigo/plug_crypto\", override: true},\n #{if database == :sqlite, do: "{:exqlite, github: \"elixir-desktop/exqlite\", override: true},\n", else: ""}"
        )

      File.write!(path, updated_config_body)
      System.cmd("mix", ["deps.get"])
    end
  end

  defp update_application_ex_if_needed(
         %{
           application_path: path,
           app_name: app_name,
           app_namespace: app_namespace,
           app_config_path: config_path
         },
         database
       ) do
    replace_string = "Desktop.OS.home()"

    {:ok, config_body} = File.read(path)

    if String.contains?(config_body, replace_string) do
      IO.puts("#{app_name}.ex already modified, skipping...")
    else
      Owl.IO.puts([Owl.Data.tag("* updating ", :yellow), "#{app_name}.ex"])

      updated_config_body = application_body(app_name, app_namespace, config_path, database)

      File.write!(path, updated_config_body)
    end
  end

  defp application_body(app_name, app_namespace, config_path, database) do
    adapter = adapter_setting(app_namespace, config_path)
    repo = repo_setting(app_name, app_namespace)

    """
    defmodule #{app_namespace} do
      use Application
      @env Mix.env()
      def config_dir() do
        case(@env) do
          :test ->
            "tmp"

          _ ->
            {path, _} =
              Code.eval_string("Path.join([Desktop.OS.home(), dir, app])",
                dir: ".config",
                app: "#{app_name}"
              )

            path
        end
      end

      @app Mix.Project.config()[:app]
      def start(:normal, []) do
        File.mkdir_p!(config_dir())

        #{if database == :sqlite, do: "Application.put_env(:#{app_name}, #{app_namespace}.Repo,
        database: Path.join(config_dir(), \"/database.sq3\"))"}

        :session = :ets.new(:session, [:named_table, :public, read_concurrency: true])

        children = [
          #{repo}
          {Phoenix.PubSub, name: #{app_namespace}.PubSub},
          {Finch, name: #{app_namespace}.Finch},
          #{app_namespace}Web.Endpoint
        ]

        opts = [strategy: :one_for_one, name: #{app_namespace}.Supervisor]
        {:ok, sup} = Supervisor.start_link(children, opts)

        #{if database == :sqlite, do: "#{app_namespace}.Repo.migration()"}

        #{adapter}

        {:ok, _} =
          Supervisor.start_child(sup, {
            Desktop.Window,
            [
              app: @app,
              id: #{app_namespace}Window,
              title: "#{app_name}",
              size: {400, 800},
              url: "http://localhost:\#{port}"
            ]
          })

        if Desktop.OS.type() == IOS do
          {:ok, _} = Supervisor.start_child(sup, #{app_namespace}.MobileReconnect)
        end

        {:ok, sup}
      end

      def config_change(changed, _new, removed) do
        #{app_namespace}Web.Endpoint.config_change(changed, removed)
        :ok
      end
    end
    """
  end

  defp repo_setting(app_name, app_namespace) do
    current_path = File.cwd!()

    if File.exists?(Path.join([current_path, "lib", app_name, "repo.ex"])) do
      "#{app_namespace}.Repo,"
    else
      ""
    end
  end

  defp adapter_setting(app_namespace, config_path) do
    {:ok, config_body} = File.read(config_path)

    if String.contains?(config_body, "Phoenix.Endpoint.Cowboy2Adapter") do
      "port = :ranch.get_port(#{app_namespace}Web.Endpoint.HTTP)"
    else
      "{:ok, {_ip, port}} = Bandit.PhoenixAdapter.server_info(#{app_namespace}Web.Endpoint, :http)"
    end
  end

  defp update_repo_ex_if_needed(
         %{repo_path: path, app_namespace: app_namespace, app_name: app_name},
         :sqlite
       ) do
    replace_string = "migration"
    {:ok, repo_body} = File.read(path)

    if String.contains?(repo_body, replace_string) do
      IO.puts("repo.ex deps already modified, skipping...")
    else
      Owl.IO.puts([Owl.Data.tag("* updating ", :yellow), "repo.ex"])

      updated_config_body =
        repo_body
        |> String.replace(
          ~r/adapter: Ecto.Adapters.SQLite3/,
          """
          adapter: Ecto.Adapters.SQLite3

          def migration do
            migrations_path = Application.app_dir(:#{app_name}, "priv/repo/migrations")

            if File.dir?(migrations_path) do
              Ecto.Migrator.run(__MODULE__, migrations_path, :up, all: true)
            else
              compiled_migrations()
              |> Enum.sort_by(&elem(&1, 0))
              |> Enum.each(fn {version, mod} ->
                try do
                  Ecto.Migrator.up(__MODULE__, version, mod)
                rescue
                  e ->
                    require Logger
                    Logger.warning("Migration \#{inspect(mod)} v\#{version} failed: \#{inspect(e)}")
                end
              end)
            end
          end

          defp compiled_migrations do
            {:ok, modules} = :application.get_key(:#{app_name}, :modules)
            Enum.filter(modules, fn mod ->
              Atom.to_string(mod) |> String.contains?("#{app_namespace}.Migrations.")
            end)
            |> Enum.map(&{&1.version(), &1})
          end
          """
        )

      File.write!(path, updated_config_body)
    end
  end

  defp update_repo_ex_if_needed(_, _), do: :ok

  defp update_prod_ex_if_needed(
         %{prod_path: path, app_name: app_name, app_namespace: app_namespace},
         :postgresql
       ) do
    replace_string = "#{app_namespace}.Repo"
    {:ok, repo_body} = File.read(path)

    if String.contains?(repo_body, replace_string) do
      IO.puts("prod.exs deps already modified, skipping...")
    else
      Owl.IO.puts([Owl.Data.tag("* updating ", :yellow), "prod.ex"])

      updated_config_body =
        repo_body
        |> String.replace(
          ~r/import Config/,
          """
          import Config

          config :#{app_name}, #{app_namespace}.Repo,
          username: "postgres",
          password: "postgres",
          database: "#{app_name}_dev",
          stacktrace: true,
          show_sensitive_data_on_connection_error: true,
          pool_size: 10

          if Mix.target() == :ios do
          config :#{app_name}, #{app_namespace}.Repo, hostname: "127.0.0.1"
          end

          if Mix.target() == :android do
          config :#{app_name}, #{app_namespace}.Repo, hostname: "10.0.2.2"
          end
          """
        )

      File.write!(path, updated_config_body)
    end
  end

  defp update_prod_ex_if_needed(_, _) do
    IO.puts("prod.exs no use postgrex, skipping...")
  end

  defp update_app_js_if_needed(%{app_js_path: path}) do
    if !File.exists?(path) do
      IO.puts("app.js not found, skipping...")
    else
      {:ok, body} = File.read(path)

      cond do
        String.contains?(body, "window.liveSocket = liveSocket") ->
          IO.puts("app.js already modified, skipping...")

        String.contains?(body, "let liveSocket") or String.contains?(body, "const liveSocket") ->
          Owl.IO.puts([Owl.Data.tag("* updating ", :yellow), "assets/js/app.js"])

          updated_body =
            body
            # Expose liveSocket to window for native Bridge reconnect control
            |> String.replace(
              "liveSocket.connect()",
              "liveSocket.connect()\nwindow.liveSocket = liveSocket"
            )

          File.write!(path, updated_body)

        true ->
          IO.puts("app.js: liveSocket declaration not found, skipping...")
      end
    end
  end

  defp rename_runtime_exs_if_needed(%{runtime_path: path}) do
    if File.exists?(path) do
      Owl.IO.puts([Owl.Data.tag("* renaming ", :yellow), "runtime.exs"])
      current_path = File.cwd!()
      File.rename(path, "#{current_path}/config/disabled_runtime.exs")
    else
      IO.puts("runtime.exs already renamed, skipping...")
    end
  end

  defp format_config_files do
    System.cmd("mix", ["format"])
  end

  defp clean_build_path(%{build_path: build_path}) do
    # Clear _build path to ensure it's rebuilt with new Config
    File.rm_rf(build_path)
  end
end
