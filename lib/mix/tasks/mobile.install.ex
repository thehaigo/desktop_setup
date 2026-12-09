defmodule Mix.Tasks.Mobile.Install do
  @moduledoc """
  Installer Mix task for Elixir Desktop: `mix mobile.install`.

  Database selection can be explicit with `--database sqlite|postgresql|none|turso`.
  Turso is iOS-only and requires `--turso-ex-path PATH` to an unpublished local TursoEx checkout.
  If `--os` is supplied with Turso, it must be `ios`.
  Without `--database`, the existing dependencies are used to infer the adapter.
  """
  use Mix.Task

  @deps_list_start ~r/defp deps do\n    \[\n/

  @shortdoc "Setup elixir-mobile app"
  def run(args) do
    {parsed_args, positional, invalid} =
      OptionParser.parse(args,
        strict: [
          namespace: :string,
          os: :string,
          database: :string,
          turso_ex_path: :string,
          skip_deps: :boolean,
          skip_format: :boolean,
          defer_success: :boolean
        ]
      )

    if positional != [] or invalid != [] do
      Mix.raise("Unsupported mobile.install arguments.")
    end

    host_project_config = MobileSetup.Util.get_host_project_config(parsed_args)
    database = get_database(host_project_config, parsed_args[:database])

    if database == :turso, do: validate_turso_target_os!(parsed_args[:os])

    if parsed_args[:turso_ex_path] && database != :turso do
      Mix.raise("--turso-ex-path is only valid with --database turso.")
    end

    turso_ex_path =
      if database == :turso do
        resolve_turso_project!(host_project_config, parsed_args[:turso_ex_path])
      end

    if database == :turso do
      preflight_turso_install!(host_project_config)
    end

    update_config_exs_if_needed(host_project_config)
    update_endpoint_ex_if_needed(host_project_config)
    update_application_ex_if_needed(host_project_config, database)
    update_mobile_reconnect_ex_if_needed(host_project_config)
    update_mix_exs_application_if_needed(host_project_config)

    update_mix_exs_deps_if_needed(
      host_project_config,
      database,
      parsed_args[:skip_deps] == true,
      turso_ex_path
    )

    update_repo_ex_if_needed(host_project_config, database)
    update_prod_ex_if_needed(host_project_config, database)
    update_app_js_if_needed(host_project_config)
    rename_runtime_exs_if_needed(host_project_config)
    clean_build_path(host_project_config)
    if parsed_args[:skip_format] != true, do: format_config_files()

    if database == :turso do
      case MobileSetup.TursoScaffold.write_turso_runtime_profile(host_project_config.current_path) do
        :ok -> :ok
        {:error, reason} -> Mix.raise(reason)
      end
    end

    unless parsed_args[:defer_success] do
      IO.puts("\nYour Phoenix app is ready to use elixir-mobile!\n")
      IO.puts("\nStart your Desktop app with: \n \n $ iex -S mix\n")
    end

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

  @doc false
  def mobile_reconnect_body(app_namespace) do
    """
    defmodule #{app_namespace}.MobileReconnect do
      @moduledoc false

      use GenServer

      require Logger

      @subscribe_retry_ms 500
      @dedupe_window_ms 1_000

      def start_link(opts \\\\ []) do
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

  defp get_database(%{}, selected) when is_binary(selected) do
    case selected do
      "sqlite" -> :sqlite
      "postgresql" -> :postgresql
      "turso" -> :turso
      "none" -> :no_ecto
      "no_ecto" -> :no_ecto
      _ -> Mix.raise("Unsupported --database value. Choose sqlite, postgresql, none, or turso.")
    end
  end

  defp get_database(%{mix_config_path: path}, nil) do
    {:ok, config_body} = File.read(path)

    cond do
      String.contains?(config_body, "{:turso_ex,") ->
        :turso

      String.contains?(config_body, ":ecto_sqlite3") ->
        :sqlite

      String.contains?(config_body, ":postgrex") ->
        :postgresql

      true ->
        :no_ecto
    end
  end

  defp resolve_turso_project!(
         %{current_path: root, mix_config_path: mix_path} = config,
         option_path
       ) do
    mix_contents = File.read!(mix_path)

    source_path =
      case MobileSetup.TursoScaffold.resolve_source_path(option_path, root, mix_contents) do
        {:ok, path} -> path
        {:error, reason} -> Mix.raise(reason)
      end

    unless File.regular?(config.repo_path) do
      Mix.raise("Turso requires an existing Ecto Repo at #{config.repo_path}.")
    end

    repo_contents = File.read!(config.repo_path)

    case MobileSetup.TursoScaffold.configure_repo(
           repo_contents,
           config.app_name,
           config.app_namespace
         ) do
      {:ok, _updated} -> :ok
      {:error, reason} -> Mix.raise(reason)
    end

    case MobileSetup.TursoScaffold.ensure_dependencies(mix_contents, root, source_path) do
      {:ok, _updated} -> source_path
      {:error, reason} -> Mix.raise(reason)
    end
  end

  defp validate_turso_target_os!(nil), do: :ok
  defp validate_turso_target_os!("ios"), do: :ok

  defp validate_turso_target_os!(_os) do
    Mix.raise(
      "Turso currently supports the iOS runtime only. Pass --os ios; Android packaging is unsupported."
    )
  end

  defp preflight_turso_install!(config) do
    case MobileSetup.TursoScaffold.validate_turso_runtime_profile_transition(config.current_path) do
      :ok -> :ok
      {:error, reason} -> Mix.raise(reason)
    end

    application_body = File.read!(config.application_path)

    case resolve_turso_application_update(application_body, config) do
      {:ok, _action, _updated_body} -> :ok
      {:error, reason} -> Mix.raise(reason)
    end
  end

  @doc false
  def resolve_turso_application_update(current_body, config)
      when is_binary(current_body) and is_map(config) do
    include_finch = finch_dependency?(config.mix_config_path)

    target_body =
      application_body(
        config.app_name,
        config.app_namespace,
        config.app_config_path,
        :turso,
        include_finch,
        config.current_path
      )

    current_normalized = normalize_application_source(current_body)

    generated_variants =
      Enum.map([true, false], fn include_finch_variant ->
        sqlite_body =
          application_body(
            config.app_name,
            config.app_namespace,
            config.app_config_path,
            :sqlite,
            include_finch_variant,
            config.current_path
          )

        turso_body =
          application_body(
            config.app_name,
            config.app_namespace,
            config.app_config_path,
            :turso,
            include_finch_variant,
            config.current_path
          )

        {normalize_application_source(sqlite_body), normalize_application_source(turso_body),
         turso_body}
      end)

    cond do
      turso_target =
          Enum.find(generated_variants, fn {_sqlite, turso, _target} ->
            current_normalized == turso
          end) ->
        {:ok, :unchanged, elem(turso_target, 2)}

      sqlite_target =
          Enum.find(generated_variants, fn {sqlite, _turso, _target} ->
            current_normalized == sqlite
          end) ->
        {:ok, :updated_sqlite_scaffold, elem(sqlite_target, 2)}

      current_normalized ==
          normalize_application_source(phoenix_context_body(config.app_namespace)) ->
        {:ok, :fresh_phoenix_project, target_body}

      current_normalized ==
          normalize_application_source(fresh_test_application_body(config.app_namespace)) ->
        {:ok, :fresh_phoenix_project, target_body}

      true ->
        {:error,
         "Refusing to switch this app to Turso because #{config.app_name}.ex is not an unchanged generated Phoenix, SQLite mobile_setup, or Turso mobile_setup module. No files were changed. Review and merge custom application code manually, then rerun mix mobile.install. This installer never copies, migrates, or deletes existing database files."}
    end
  end

  defp normalize_application_source(source) do
    source
    |> Code.format_string!()
    |> IO.iodata_to_binary()
  rescue
    _ -> :invalid_application_source
  end

  defp phoenix_context_body(app_namespace) do
    """
    defmodule #{app_namespace} do
      @moduledoc \"\"\"
      #{app_namespace} keeps the contexts that define your domain
      and business logic.

      Contexts are also responsible for managing your data, regardless
      if it comes from the database, an external API or others.
      \"\"\"
    end
    """
  end

  defp fresh_test_application_body(app_namespace) do
    """
    defmodule #{app_namespace}.Application do
      use Application
    end
    """
  end

  defp update_mix_exs_deps_if_needed(
         %{mix_config_path: path, current_path: current_path},
         database,
         skip_deps,
         turso_ex_path
       ) do
    replace_string = "{:desktop, \"~> 1.5\"}"

    {:ok, config_body} = File.read(path)

    config_body =
      if String.contains?(config_body, replace_string) do
        IO.puts("mix.exs desktop deps already modified, skipping...")
        config_body
      else
        Owl.IO.puts([Owl.Data.tag("* updating ", :yellow), "mix.exs"])

        String.replace(
          config_body,
          @deps_list_start,
          "defp deps do\n    \[\n       {:desktop, \"~> 1.5\"}, \n{:wx, \"~> 1.1\", hex: :bridge, targets: [:android, :ios]},\n {:plug_crypto, github: \"thehaigo/plug_crypto\", override: true},\n #{if database == :sqlite, do: "{:exqlite, github: \"elixir-desktop/exqlite\", override: true},\n", else: ""}"
        )
      end

    config_body = ensure_patched_saxy_dependency!(config_body)

    updated_config_body =
      if database == :turso do
        case MobileSetup.TursoScaffold.ensure_dependencies(
               config_body,
               current_path,
               turso_ex_path
             ) do
          {:ok, updated} -> updated
          {:error, reason} -> Mix.raise(reason)
        end
      else
        config_body
      end

    changed? = updated_config_body != File.read!(path)

    if changed? do
      File.write!(path, updated_config_body)

      if skip_deps do
        IO.puts("Skipping mix deps.get (--skip-deps).")
      else
        case System.cmd("mix", ["deps.get"], stderr_to_stdout: true) do
          {_output, 0} -> :ok
          {output, status} -> raise "mix deps.get failed with exit status #{status}: #{output}"
        end
      end
    end
  end

  defp ensure_patched_saxy_dependency!(contents) do
    # Both ex_sni and ex_dbus pin Saxy below 1.5. Keep their tray integration,
    # but let the host app resolve the patched 1.7.x release.
    {_, declared?} =
      contents
      |> Code.string_to_quoted!()
      |> Macro.prewalk(false, fn
        {:saxy, _} = entry, _ -> {entry, true}
        {:{}, _, [:saxy | _]} = entry, _ -> {entry, true}
        node, declared? -> {node, declared?}
      end)

    if declared? do
      contents
    else
      updated =
        Regex.replace(
          @deps_list_start,
          contents,
          fn opening -> opening <> ~s(      {:saxy, "~> 1.7.0", override: true},\n) end,
          global: false
        )

      if updated == contents do
        Mix.raise("Could not locate deps in mix.exs to add the patched Saxy dependency.")
      end

      updated
    end
  end

  defp update_application_ex_if_needed(
         %{
           current_path: current_path,
           application_path: path,
           app_name: app_name,
           app_namespace: app_namespace,
           app_config_path: config_path,
           mix_config_path: mix_config_path
         },
         database
       ) do
    {:ok, config_body} = File.read(path)

    if database == :turso do
      config = %{
        current_path: current_path,
        app_name: app_name,
        app_namespace: app_namespace,
        app_config_path: config_path,
        mix_config_path: mix_config_path
      }

      case resolve_turso_application_update(config_body, config) do
        {:ok, :unchanged, _updated} ->
          IO.puts("#{app_name}.ex already matches the Turso desktop scaffold, skipping...")

        {:ok, _action, updated} ->
          Owl.IO.puts([Owl.Data.tag("* updating ", :yellow), "#{app_name}.ex"])
          File.write!(path, updated)

        {:error, reason} ->
          Mix.raise(reason)
      end
    else
      if String.contains?(config_body, "Desktop.OS.home()") do
        IO.puts("#{app_name}.ex already modified, skipping...")
      else
        Owl.IO.puts([Owl.Data.tag("* updating ", :yellow), "#{app_name}.ex"])

        include_finch = finch_dependency?(mix_config_path)

        updated_config_body =
          application_body(app_name, app_namespace, config_path, database, include_finch)

        File.write!(path, updated_config_body)
      end
    end
  end

  defp finch_dependency?(mix_config_path) do
    {:ok, mix_config} = File.read(mix_config_path)
    Regex.match?(~r/\{\s*:(?:req|finch)\s*,/, mix_config)
  end

  @doc false
  def application_body(
        app_name,
        app_namespace,
        config_path,
        database,
        include_finch \\ true,
        project_root \\ File.cwd!()
      ) do
    adapter = adapter_setting(app_namespace, config_path)
    repo = repo_setting(app_name, app_namespace, project_root)
    finch = if include_finch, do: "{Finch, name: #{app_namespace}.Finch},", else: ""

    repo_config_update =
      if database in [:sqlite, :turso] do
        database_file = if database == :turso, do: "database.db", else: "database.sq3"

        "if @env != :test do\n" <>
          "          repo_config = Application.get_env(:#{app_name}, #{app_namespace}.Repo, [])\n" <>
          "          Application.put_env(:#{app_name}, #{app_namespace}.Repo,\n" <>
          "            Keyword.put(repo_config, :database, Path.join(config_dir(), \"#{database_file}\")))\n" <>
          "        end"
      else
        ""
      end

    migration =
      if database in [:sqlite, :turso] do
        "if @env != :test do\n          #{app_namespace}.Repo.migration()\n        end"
      else
        ""
      end

    sync_children =
      if database == :turso, do: "children ++ turso_sync_children()", else: "children"

    sync_helpers = if database == :turso, do: turso_sync_helpers(app_namespace), else: ""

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

        #{repo_config_update}

        :session = :ets.new(:session, [:named_table, :public, read_concurrency: true])

        children = [
          #{repo}
          {Phoenix.PubSub, name: #{app_namespace}.PubSub},
          #{finch}
          #{app_namespace}Web.Endpoint
        ]
        children = #{sync_children}

        opts = [strategy: :one_for_one, name: #{app_namespace}.Supervisor]
        {:ok, sup} = Supervisor.start_link(children, opts)

        #{migration}

        if Application.get_env(:#{app_name}, #{app_namespace}Web.Endpoint, [])[:server] do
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
        end

        if Desktop.OS.type() == IOS do
          {:ok, _} = Supervisor.start_child(sup, #{app_namespace}.MobileReconnect)
        end

        {:ok, sup}
      end

      def config_change(changed, _new, removed) do
        #{app_namespace}Web.Endpoint.config_change(changed, removed)
        :ok
      end

      #{sync_helpers}
    end
    """
  end

  defp turso_sync_helpers(app_namespace) do
    """
    def sync_after_auth(token) when is_binary(token) and byte_size(token) > 0 do
      repo_config = #{app_namespace}.Repo.config()

      with remote_url when is_binary(remote_url) <- Keyword.get(repo_config, :remote_url),
           :ok <- TursoEx.update_token(repo_config, token) do
        TursoEx.sync(#{app_namespace}.SyncPool)
      else
        nil -> {:error, :sync_not_configured}
        {:error, _reason} = error -> error
      end
    end

    def sync_after_auth(_token), do: {:error, :missing_auth_token}

    defp turso_sync_children do
      repo_config = #{app_namespace}.Repo.config()

      if is_binary(Keyword.get(repo_config, :remote_url)) do
        sync_config =
          repo_config
          |> Keyword.take([:database, :remote_url, :auth_token, :pool_size])
          |> Keyword.put(:name, #{app_namespace}.SyncPool)

        [TursoEx.child_spec(sync_config)]
      else
        []
      end
    end
    """
  end

  defp repo_setting(app_name, app_namespace, project_root) do
    if File.exists?(Path.join([project_root, "lib", app_name, "repo.ex"])) do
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

  defp update_repo_ex_if_needed(
         %{repo_path: path, app_name: app_name, app_namespace: app_namespace},
         :turso
       ) do
    {:ok, repo_body} = File.read(path)

    case MobileSetup.TursoScaffold.configure_repo(repo_body, app_name, app_namespace) do
      {:ok, updated} when updated == repo_body ->
        IO.puts("repo.ex already uses TursoEx, skipping...")

      {:ok, updated} ->
        Owl.IO.puts([Owl.Data.tag("* updating ", :yellow), "repo.ex"])
        File.write!(path, updated)

      {:error, reason} ->
        Mix.raise(reason)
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
    case System.cmd("mix", ["format"], stderr_to_stdout: true) do
      {_output, 0} -> :ok
      {output, status} -> raise "mix format failed with exit status #{status}: #{output}"
    end
  end

  defp clean_build_path(%{build_path: build_path}) do
    # Clear _build path to ensure it's rebuilt with new Config
    File.rm_rf(build_path)
  end
end
