defmodule DesktopSetup.New do
  @moduledoc false

  @app_slug ~r/\A[a-z][a-z0-9]*(?:_[a-z0-9]+)*\z/
  @supported_os ~w(both android ios)
  @supported_databases ~w(sqlite none turso)

  def plan(args, cwd \\ File.cwd!())

  def plan(args, cwd) when is_list(args) do
    {options, positional, invalid} =
      OptionParser.parse(args,
        strict: [
          os: :string,
          database: :string,
          desktop_setup_path: :string,
          turso_ex_path: :string,
          no_mailer: :boolean,
          no_dashboard: :boolean
        ]
      )

    with :ok <- validate_options(args, invalid, positional),
         {:ok, os} <- single_option(options, :os, "both", @supported_os),
         {:ok, database} <- single_option(options, :database, "sqlite", @supported_databases),
         :ok <- validate_database_target(os, database),
         {:ok, desktop_setup_path} <-
           validate_desktop_setup_path(Keyword.get(options, :desktop_setup_path), cwd),
         {:ok, turso_ex_path} <-
           validate_turso_ex_path(Keyword.get(options, :turso_ex_path), database, cwd),
         {:ok, generator_flags} <- generator_flags(options),
         {:ok, target_path} <- validate_target(List.first(positional), cwd) do
      {:ok,
       %{
         os: %{"both" => :both, "android" => :android, "ios" => :ios}[os],
         database: %{"sqlite" => :sqlite, "none" => :none, "turso" => :turso}[database],
         generator_flags: generator_flags,
         desktop_setup_path: desktop_setup_path,
         turso_ex_path: turso_ex_path,
         app: Path.basename(target_path),
         target_path: target_path
       }}
    end
  end

  def plan(_, _), do: {:error, "Expected a project path and supported options."}

  def generator_args(%{target_path: path, database: :sqlite} = plan) do
    ["phx.new", path, "--database", "sqlite3"] ++ plan.generator_flags ++ safe_generator_flags()
  end

  def generator_args(%{target_path: path, database: :turso} = plan) do
    ["phx.new", path, "--database", "sqlite3"] ++ plan.generator_flags ++ safe_generator_flags()
  end

  def generator_args(%{target_path: path, database: :none} = plan) do
    ["phx.new", path, "--no-ecto"] ++ plan.generator_flags ++ safe_generator_flags()
  end

  def runtime_profile_contents(%{database: database}) when database in [:sqlite, :none, :turso] do
    nifs =
      case database do
        :none -> "none"
        :sqlite -> "exqlite"
        :turso -> "turso_ex"
      end

    "format=1\ndatabase=#{database}\nnifs=#{nifs}\n"
  end

  def generator_flags(options) when is_list(options) do
    flags =
      []
      |> maybe_add_flag(Keyword.get(options, :no_mailer, false), "--no-mailer")
      |> maybe_add_flag(Keyword.get(options, :no_dashboard, false), "--no-dashboard")

    {:ok, flags}
  end

  def generator_flags(_), do: {:error, "Expected Phoenix generator options."}

  @doc false
  def reconcile_optional_component_routes(_target_path, []), do: :ok

  def reconcile_optional_component_routes(target_path, flags)
      when is_binary(target_path) and is_list(flags) do
    router_path =
      Path.join(target_path, "lib/#{Path.basename(target_path)}_web/router.ex")

    with {:ok, router} <- File.read(router_path) do
      router =
        router
        |> maybe_remove_route(
          flags,
          "--no-dashboard",
          ~r/^[ \t]*import Phoenix\.LiveDashboard\.Router[ \t]*\r?\n/m
        )
        |> maybe_remove_route(flags, "--no-dashboard", ~r/^[ \t]*live_dashboard\b[^\r\n]*\r?\n/m)
        |> maybe_remove_route(
          flags,
          "--no-mailer",
          ~r/^[ \t]*forward \"[^\"]+\", Plug\.Swoosh\.MailboxPreview[ \t]*\r?\n/m
        )

      unresolved_dashboard? =
        "--no-dashboard" in flags and
          (String.contains?(router, "Phoenix.LiveDashboard.Router") or
             Regex.match?(~r/^[ \t]*live_dashboard\b/m, router))

      unresolved_mailer? =
        "--no-mailer" in flags and
          Regex.match?(~r/^[ \t]*forward \"[^\"]+\", Plug\.Swoosh\.MailboxPreview\b/m, router)

      cond do
        unresolved_dashboard? ->
          {:error, "The generated router still references LiveDashboard after --no-dashboard."}

        unresolved_mailer? ->
          {:error, "The generated router still references the Swoosh mailbox after --no-mailer."}

        true ->
          File.write(router_path, router)
      end
    else
      _ -> {:error, "Could not read the generated Phoenix router for optional-component cleanup."}
    end
  rescue
    _ -> {:error, "Could not reconcile optional Phoenix component routes safely."}
  end

  def reconcile_optional_component_routes(_, _),
    do: {:error, "Expected a generated project path and a list of Phoenix generator flags."}

  defp maybe_remove_route(router, flags, flag, pattern) do
    if flag in flags, do: Regex.replace(pattern, router, ""), else: router
  end

  def ensure_tooling_dependency(contents, options \\ [])

  def ensure_tooling_dependency(contents, options)
      when is_binary(contents) and is_list(options) do
    if String.contains?(contents, "{:desktop_setup,") do
      {:ok, contents}
    else
      case Regex.run(~r/defp deps do\r?\n([ \t]*)\[\r?\n/, contents, capture: :all) do
        [opening, indent] ->
          dependency = tooling_dependency(options)
          dependency = "#{indent}  #{dependency},\n"

          {:ok, String.replace(contents, opening, opening <> dependency, global: false)}

        _ ->
          {:error,
           "Could not locate the generated project's dependency list for desktop_setup tooling."}
      end
    end
  end

  def ensure_tooling_dependency(_, _), do: {:error, "Expected generated mix.exs contents."}

  def validate_generator_help(help, database),
    do: validate_generator_help(help, database, [])

  def validate_generator_help(help, database, generator_flags)
      when is_binary(help) and is_list(generator_flags) do
    required_options = safe_generator_flags() ++ generator_flags

    required_options =
      case database do
        :sqlite -> required_options ++ ["--database", "sqlite3"]
        :turso -> required_options ++ ["--database", "sqlite3"]
        :none -> required_options ++ ["--no-ecto"]
      end

    if Enum.all?(required_options, &String.contains?(help, &1)) do
      :ok
    else
      {:error, "The installed phx_new does not support the requested safe generation options."}
    end
  end

  def validate_generator_help(_, _, _),
    do: {:error, "Invalid Phoenix generator help output or options."}

  def mix_executable do
    elixir_app_dir = Application.app_dir(:elixir)
    mix_path = Path.expand("../../bin/mix", elixir_app_dir)

    case File.stat(mix_path) do
      {:ok, %{type: :regular, mode: mode}} when Bitwise.band(mode, 0o111) > 0 ->
        {:ok, mix_path}

      _ ->
        {:error, "Could not locate the current Elixir installation's Mix executable."}
    end
  rescue
    _ -> {:error, "Could not locate the current Elixir installation's Mix executable."}
  end

  def mix_env(mix_path) do
    path = Path.dirname(mix_path) <> ":" <> System.get_env("PATH", "")
    [{"PATH", path}]
  end

  defp validate_options(args, invalid, positional) do
    cond do
      invalid != [] ->
        {:error,
         "Unsupported option. Use --os both|android|ios, --database sqlite|none|turso, --desktop-setup-path PATH, --turso-ex-path PATH, --no-mailer, or --no-dashboard."}

      length(positional) != 1 ->
        {:error,
         "Usage: mix desktop.new PATH [--os both|android|ios] [--database sqlite|none|turso] [--desktop-setup-path PATH] [--turso-ex-path PATH] [--no-mailer] [--no-dashboard]"}

      Enum.any?(
        [
          "--os",
          "--database",
          "--desktop-setup-path",
          "--turso-ex-path",
          "--no-mailer",
          "--no-dashboard"
        ],
        &duplicate_option?(args, &1)
      ) ->
        {:error, "Specify each desktop.new option at most once."}

      true ->
        :ok
    end
  end

  defp duplicate_option?(args, option) do
    Enum.count(args, fn arg -> arg == option or String.starts_with?(arg, option <> "=") end) > 1
  end

  defp maybe_add_flag(flags, true, flag), do: flags ++ [flag]
  defp maybe_add_flag(flags, false, _flag), do: flags

  defp safe_generator_flags, do: ["--no-install", "--no-version-check"]

  defp single_option(options, key, default, allowed) do
    value = Keyword.get(options, key, default)

    if value in allowed do
      {:ok, value}
    else
      {:error,
       case key do
         :os -> "Unsupported OS selection. Choose both, android, or ios."
         :database -> "Unsupported database selection. Choose sqlite, none, or turso."
       end}
    end
  end

  defp validate_desktop_setup_path(nil, _cwd), do: {:ok, nil}

  defp validate_desktop_setup_path(path, cwd) when is_binary(path) and path != "" do
    expanded_path = Path.expand(path, cwd)
    mix_file = Path.join(expanded_path, "mix.exs")

    with true <- File.dir?(expanded_path),
         true <- File.regular?(mix_file),
         {:ok, contents} <- File.read(mix_file),
         {:ok, ast} <- Code.string_to_quoted(contents),
         true <- desktop_setup_project?(ast) do
      {:ok, expanded_path}
    else
      _ ->
        {:error,
         "--desktop-setup-path must point to a directory containing a valid mix.exs for the :desktop_setup project."}
    end
  end

  defp validate_desktop_setup_path(_, _cwd) do
    {:error,
     "--desktop-setup-path must point to a directory containing the desktop_setup checkout."}
  end

  defp validate_database_target(_os, database) when database != "turso", do: :ok

  defp validate_database_target("ios", "turso"), do: :ok

  defp validate_database_target(_os, "turso"),
    do: {:error, "Turso currently supports the iOS runtime only. Pass --os ios."}

  defp validate_turso_ex_path(nil, database, _cwd) when database != "turso", do: {:ok, nil}

  defp validate_turso_ex_path(path, database, _cwd)
       when is_binary(path) and database != "turso" do
    {:error, "--turso-ex-path is valid only with --database turso."}
  end

  defp validate_turso_ex_path(path, "turso", cwd) when is_binary(path) and path != "" do
    path = Path.expand(path, cwd)

    case DesktopSetup.TursoScaffold.validate_source_path(path) do
      {:ok, path} -> {:ok, path}
      {:error, reason} -> {:error, reason}
    end
  end

  defp validate_turso_ex_path(nil, "turso", _cwd),
    do:
      {:error, "--database turso requires --turso-ex-path PATH to an unpublished local checkout."}

  defp validate_turso_ex_path(_, "turso", _cwd),
    do: {:error, "--turso-ex-path must name a local TursoEx checkout."}

  defp validate_turso_ex_path(_, _, _), do: {:error, "Invalid TursoEx local dependency path."}

  defp desktop_setup_project?({:app, :desktop_setup}), do: true

  defp desktop_setup_project?(list) when is_list(list),
    do: Enum.any?(list, &desktop_setup_project?/1)

  defp desktop_setup_project?(tuple) when is_tuple(tuple),
    do: tuple |> Tuple.to_list() |> Enum.any?(&desktop_setup_project?/1)

  defp desktop_setup_project?(_), do: false

  defp tooling_dependency(options) do
    case {Keyword.get(options, :desktop_setup_path), Keyword.get(options, :target_path)} do
      {nil, _} ->
        tag =
          case Keyword.get(options, :tooling_tag) do
            nil -> ""
            version_tag -> ", tag: #{inspect(version_tag)}"
          end

        ~s({:desktop_setup, github: "thehaigo/desktop_setup"#{tag}, only: :dev, env: :dev})

      {source_path, target_path} when is_binary(source_path) and is_binary(target_path) ->
        relative_path = relative_path_from(target_path, source_path)
        "{:desktop_setup, path: #{inspect(relative_path)}, only: :dev, env: :dev}"

      _ ->
        raise ArgumentError,
              "Both :desktop_setup_path and :target_path are required for a local dependency."
    end
  end

  defp relative_path_from(base_path, target_path) do
    with {:ok, physical_base} <- physical_path(base_path),
         {:ok, physical_target} <- physical_path(target_path) do
      relative_path_between(physical_base, physical_target)
    else
      _ -> Path.expand(target_path)
    end
  end

  defp relative_path_between(base_path, target_path) do
    base_parts = Path.split(base_path)
    target_parts = Path.split(target_path)

    shared_parts =
      Enum.zip(base_parts, target_parts)
      |> Enum.take_while(fn {base_part, target_part} -> base_part == target_part end)
      |> length()

    if shared_parts == 0 do
      target_path
    else
      upward_parts = List.duplicate("..", length(base_parts) - shared_parts)
      downward_parts = Enum.drop(target_parts, shared_parts)

      case upward_parts ++ downward_parts do
        [] -> "."
        parts -> Path.join(parts)
      end
    end
  end

  defp physical_path(path) do
    case System.cmd("/bin/pwd", ["-P"], cd: path, stderr_to_stdout: true) do
      {output, 0} -> {:ok, String.trim(output)}
      {_output, _status} -> {:error, :cannot_resolve_physical_path}
    end
  rescue
    _ -> {:error, :cannot_resolve_physical_path}
  end

  defp validate_target(path, cwd) when is_binary(path) and path != "" do
    target_path = Path.expand(path, cwd)
    parent = Path.dirname(target_path)
    app = Path.basename(target_path)

    cond do
      not Regex.match?(@app_slug, app) or byte_size(app) > 64 ->
        {:error,
         "Project directory name must be a lowercase Phoenix app slug (for example, sample_app)."}

      not File.dir?(parent) ->
        {:error, "Project parent directory does not exist: #{parent}"}

      not writable_parent?(parent) ->
        {:error, "Project parent directory is not writable: #{parent}"}

      true ->
        case File.lstat(target_path) do
          {:error, :enoent} ->
            {:ok, target_path}

          {:ok, _} ->
            {:error, "Project destination already exists; refusing to overwrite: #{target_path}"}

          {:error, _} ->
            {:error, "Project destination cannot be inspected: #{target_path}"}
        end
    end
  end

  defp validate_target(_, _), do: {:error, "Provide a project path that does not already exist."}

  defp writable_parent?(path) do
    case File.stat(path) do
      {:ok, %{type: :directory, mode: mode}} ->
        Bitwise.band(mode, 0o222) > 0 and Bitwise.band(mode, 0o111) > 0

      _ ->
        false
    end
  end
end
