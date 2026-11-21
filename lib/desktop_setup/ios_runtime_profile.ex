defmodule DesktopSetup.IosRuntimeProfile do
  @moduledoc """
  Infers an iOS runtime profile from the current Mix project's configured repos.

  Reads build-time config for the selected Mix environment/target, then inspects
  the configured repo modules' source AST. It does not compile/load app modules,
  start applications, invoke repo callbacks, or open databases. Runtime config
  is deliberately not evaluated. Runtime-only repos and dynamic/custom repo
  macros and unresolved aliases require an explicit profile from the caller.

  PostgreSQL and MyXQL need no optional NIF managed by this selector, so they
  do not conflict with a SQLite/Turso selection; alone they return "none".
  Explicit profile/manifest/marker precedence belongs to the calling task.
  """

  @guidance "Choose --profile turso|exqlite|none explicitly after checking the active repos."

  @doc "Detects using the caller's active Mix environment and target."
  @spec detect() :: {:ok, String.t()} | {:error, String.t()}
  def detect, do: detect(Mix.env(), Mix.target())

  @doc """
  Detects using the given environment and target for `Config.Reader` only.

  The loaded Mix project still supplies its source paths. Applications whose
  release repos live outside those paths must select a profile explicitly.
  This does not change the caller's active Mix environment or target.
  """
  @spec detect(atom(), atom()) :: {:ok, String.t()} | {:error, String.t()}
  def detect(env, target) when is_atom(env) and is_atom(target) do
    if Mix.Project.get() do
      config = Mix.Project.config()
      root = Mix.Project.project_file() |> Path.dirname() |> Path.expand()

      with {:ok, configured} <- read_config(config, root, env, target),
           {:ok, projects} <- projects(config, root),
           {:ok, repos} <- configured_repos(configured, projects),
           {:ok, profiles} <- repo_profiles(repos, projects) do
        case profiles |> Enum.reject(&(&1 == "none")) |> Enum.uniq() do
          [] ->
            {:ok, "none"}

          [profile] ->
            {:ok, profile}

          _ ->
            error(
              "Configured repos mix Turso and SQLite adapters; one runtime profile cannot be selected safely."
            )
        end
      end
    else
      error("Run profile detection from the caller's Mix project.")
    end
  end

  defp read_config(config, root, env, target) do
    path = Path.expand(config[:config_path] || "config/config.exs", root)

    cond do
      File.regular?(path) ->
        # Config.Reader returns config without mutating Application environment.
        {:ok, Config.Reader.read!(path, env: env, target: target)}

      path == Path.join(root, "config/config.exs") and not File.exists?(path) ->
        {:ok, []}

      true ->
        error("The caller's build config file is missing or unreadable.")
    end
  rescue
    _ ->
      error(
        "Could not evaluate the caller's build config for MIX_ENV=#{env} and MIX_TARGET=#{target}."
      )
  end

  defp projects(config, root) do
    if Mix.Project.umbrella?(config) do
      children = Mix.Project.apps_paths(config) || %{}

      children
      |> Enum.sort()
      |> Enum.reduce_while({:ok, []}, fn {app, path}, {:ok, projects} ->
        child_root = Path.expand(path, root)

        # Loads only the child Mix project definition, not its application code.
        project =
          Mix.Project.in_project(app, child_root, fn _ ->
            source_project(Mix.Project.config(), child_root)
          end)

        case project do
          {:ok, value} -> {:cont, {:ok, projects ++ [value]}}
          error -> {:halt, error}
        end
      end)
    else
      with {:ok, project} <- source_project(config, root), do: {:ok, [project]}
    end
  rescue
    _ -> error("Could not inspect the caller's umbrella child project definitions.")
  end

  defp source_project(config, root) do
    app = config[:app]
    paths = config[:elixirc_paths] || ["lib"]

    if is_atom(app) and app not in [nil, false, true] and is_list(paths) and
         Enum.all?(paths, &is_binary/1) do
      {:ok, %{app: app, paths: Enum.map(paths, &Path.expand(&1, root))}}
    else
      error("The caller must declare an app and valid elixirc_paths in its Mix project.")
    end
  end

  defp configured_repos(config, projects) do
    Enum.reduce_while(projects, {:ok, []}, fn %{app: app}, {:ok, repos} ->
      app_config = Keyword.get(config, app, [])

      active =
        if Keyword.keyword?(app_config), do: Keyword.get(app_config, :ecto_repos, []), else: nil

      if is_list(active) and Enum.all?(active, &repo_module?/1) do
        {:cont, {:ok, Enum.uniq(repos ++ active)}}
      else
        {:halt, error("#{inspect(app)} :ecto_repos must be a list of repo modules.")}
      end
    end)
  end

  defp repo_module?(module),
    do: is_atom(module) and String.starts_with?(Atom.to_string(module), "Elixir.")

  defp repo_profiles([], _projects), do: {:ok, []}

  defp repo_profiles(repos, projects) do
    files =
      projects
      |> Enum.flat_map(& &1.paths)
      |> Enum.flat_map(&Path.wildcard(Path.join(&1, "**/*.ex")))
      |> Enum.uniq()
      |> Enum.sort()

    with {:ok, modules} <- read_modules(files) do
      Enum.reduce_while(repos, {:ok, []}, fn repo, {:ok, profiles} ->
        name = repo |> Atom.to_string() |> String.trim_leading("Elixir.")

        case Enum.filter(modules, &(&1.name == name)) do
          [%{conditional: false} = module] ->
            case adapter_profile(module) do
              {:ok, profile} -> {:cont, {:ok, profiles ++ [profile]}}
              error -> {:halt, error}
            end

          [] ->
            {:halt,
             error(
               "Configured repo #{inspect(repo)} has no source in the caller's active elixirc_paths."
             )}

          _ ->
            {:halt,
             error(
               "Configured repo #{inspect(repo)} has conditional or duplicate source definitions."
             )}
        end
      end)
    end
  end

  defp read_modules(files) do
    Enum.reduce_while(files, {:ok, []}, fn file, {:ok, modules} ->
      with {:ok, source} <- File.read(file),
           {:ok, ast} <- Code.string_to_quoted(source) do
        {:cont, {:ok, modules ++ modules(ast, nil, %{}, false)}}
      else
        _ ->
          {:halt,
           error(
             "Could not parse caller source #{Path.basename(file)}; no app code was compiled."
           )}
      end
    end)
  end

  defp modules({:__block__, _, statements}, namespace, aliases, conditional),
    do: module_statements(statements, namespace, aliases, conditional)

  defp modules({:defmodule, _, [name, [do: body]]}, namespace, aliases, conditional) do
    case module_name(name, aliases) do
      nil ->
        []

      name ->
        name =
          if namespace && not String.contains?(name, "."),
            do: namespace <> "." <> name,
            else: name

        [
          %{name: name, body: body, aliases: aliases, conditional: conditional}
          | modules(body, name, aliases, conditional)
        ]
    end
  end

  # A quoted or function-local module is not an unconditional repo declaration.
  defp modules({:quote, _, _}, _, _, _), do: []

  defp modules(value, namespace, aliases, _conditional) when is_tuple(value),
    do: value |> Tuple.to_list() |> Enum.flat_map(&modules(&1, namespace, aliases, true))

  defp modules(value, namespace, aliases, conditional) when is_list(value),
    do: Enum.flat_map(value, &modules(&1, namespace, aliases, conditional))

  defp modules(_, _, _, _), do: []

  defp module_statements(statements, namespace, aliases, conditional) do
    {result, _} =
      Enum.reduce(statements, {[], aliases}, fn statement, {result, aliases} ->
        {result ++ modules(statement, namespace, aliases, conditional),
         add_alias(statement, aliases)}
      end)

    result
  end

  defp adapter_profile(%{name: name, body: body, aliases: aliases}) do
    statements =
      case body do
        {:__block__, _, values} -> values
        value -> [value]
      end

    {uses, aliases} =
      Enum.reduce(statements, {[], aliases}, fn
        {:use, _, [module | options]} = statement, {uses, aliases} ->
          profile =
            case module_name(module, aliases) do
              "TursoEx.Ecto" -> {:ok, "turso"}
              "Ecto.Repo" -> ecto_profile(options, aliases)
              _ -> :custom
            end

          {[profile | uses], add_alias(statement, aliases)}

        statement, {uses, aliases} ->
          # Do not guess a conditional or macro-generated use declaration.
          {if(contains_use?(statement), do: [:dynamic | uses], else: uses),
           add_alias(statement, aliases)}
      end)

    case {Map.get(aliases, :unresolved_alias, false), uses} do
      {true, _} ->
        error("Configured repo #{name} has an unsupported alias declaration in scope.")

      {false, [{:ok, profile}]} ->
        {:ok, profile}

      _ ->
        error(
          "Configured repo #{name} has an unsupported, dynamic, or ambiguous adapter declaration."
        )
    end
  end

  defp ecto_profile([options], aliases) when is_list(options) do
    if Keyword.keyword?(options) and length(Keyword.get_values(options, :adapter)) == 1 do
      case module_name(options[:adapter], aliases) do
        "TursoEx.Ecto" -> {:ok, "turso"}
        "Ecto.Adapters.SQLite3" -> {:ok, "exqlite"}
        adapter when adapter in ["Ecto.Adapters.Postgres", "Ecto.Adapters.MyXQL"] -> {:ok, "none"}
        _ -> :unsupported
      end
    else
      :unsupported
    end
  end

  defp ecto_profile(_, _), do: :unsupported

  defp contains_use?({:use, _, _}), do: true
  defp contains_use?({:quote, _, _}), do: false

  defp contains_use?(value) when is_tuple(value),
    do: value |> Tuple.to_list() |> Enum.any?(&contains_use?/1)

  defp contains_use?(value) when is_list(value), do: Enum.any?(value, &contains_use?/1)
  defp contains_use?(_), do: false

  defp add_alias({:alias, _, [module | options]}, aliases) do
    name = module_name(module, aliases)

    as =
      case options do
        [[as: as]] -> module_name(as, %{})
        [] -> name && List.last(String.split(name, "."))
        _ -> nil
      end

    if name && as && not String.contains?(as, ".") do
      Map.put(aliases, as, name)
    else
      # Grouped and dynamic aliases can shadow an otherwise recognized name.
      # Keep that uncertainty in the lexical scope instead of guessing.
      Map.put(aliases, :unresolved_alias, true)
    end
  end

  defp add_alias(_, aliases), do: aliases

  defp module_name({:__aliases__, _, [first | rest]}, aliases) when is_atom(first) do
    if Enum.all?(rest, &is_atom/1) do
      case first do
        Elixir ->
          Enum.join(rest, ".")

        head ->
          head = Atom.to_string(head)
          Enum.join([Map.get(aliases, head, head) | rest], ".")
      end
    end
  end

  defp module_name(module, _) when is_atom(module) and module not in [nil, false, true],
    do: module |> Atom.to_string() |> String.trim_leading("Elixir.")

  defp module_name(_, _), do: nil

  defp error(message), do: {:error, message <> " " <> @guidance}
end
