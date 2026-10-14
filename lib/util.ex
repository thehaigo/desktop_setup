defmodule DesktopSetup.Util do
  def get_host_project_config(parsed_args, current_path \\ File.cwd!()) do
    # Define some paths for the host project
    current_path = Path.expand(current_path)
    mix_config_path = Path.join(current_path, "mix.exs")
    build_path = Path.join(current_path, "_build")
    namespace = parsed_args[:namespace] || infer_app_namespace(mix_config_path)
    app_name = infer_app_name(mix_config_path, namespace)

    %{
      app_name: app_name,
      app_config_path: Path.join(current_path, "config/config.exs"),
      runtime_path: Path.join(current_path, "config/runtime.exs"),
      prod_path: Path.join(current_path, "config/prod.exs"),
      application_path: Path.join(current_path, "lib/#{app_name}.ex"),
      repo_path: Path.join(current_path, "lib/#{app_name}/repo.ex"),
      endpoint_path: Path.join(current_path, "lib/#{app_name}_web/endpoint.ex"),
      app_namespace: namespace,
      build_path: build_path,
      current_path: current_path,
      native_path: Path.join(current_path, "native"),
      libs_path: Path.join(build_path, "dev/lib"),
      mix_config_path: mix_config_path,
      app_js_path: Path.join(current_path, "assets/js/app.js")
    }
  end

  def infer_app_namespace(config_path) do
    with {:ok, config} <- File.read(config_path),
         {:ok, mix_project_ast} <- Code.string_to_quoted(config),
         {:ok, namespace} <- find_mix_project_namespace(mix_project_ast) do
      "#{namespace}"
    else
      _ ->
        raise "Could not infer Mix project namespace from mix.exs. Please provide it manually using the --namespace argument."
    end
  end

  defp infer_app_name(config_path, namespace) do
    with {:ok, config} <- File.read(config_path),
         {:ok, mix_project_ast} <- Code.string_to_quoted(config),
         {:ok, app_name} <- find_mix_project_app_name(mix_project_ast) do
      app_name
    else
      _ -> Macro.underscore(namespace)
    end
  end

  defp find_mix_project_app_name(ast) when is_list(ast) do
    Enum.find_value(ast, {:error, :cannot_infer_app_name}, fn node ->
      case find_mix_project_app_name(node) do
        {:ok, _app_name} = result -> result
        _ -> nil
      end
    end)
  end

  defp find_mix_project_app_name({:defmodule, _, [_module | contents]}) do
    find_mix_project_app_name(contents)
  end

  defp find_mix_project_app_name({:def, _, [{:project, _, _}, [do: project_config]]}) do
    find_project_app_name(project_config)
  end

  defp find_mix_project_app_name({:__block__, _, contents}) do
    find_mix_project_app_name(contents)
  end

  defp find_mix_project_app_name(ast) when is_tuple(ast) do
    ast
    |> Tuple.to_list()
    |> find_mix_project_app_name()
  end

  defp find_mix_project_app_name(_ast), do: {:error, :cannot_infer_app_name}

  defp find_project_app_name({:__block__, _, [project_config]}) do
    find_project_app_name(project_config)
  end

  defp find_project_app_name(project_config) when is_list(project_config) do
    case Keyword.fetch(project_config, :app) do
      {:ok, app_name} when is_atom(app_name) -> {:ok, Atom.to_string(app_name)}
      {:ok, app_name} when is_binary(app_name) -> {:ok, app_name}
      _ -> {:error, :cannot_infer_app_name}
    end
  end

  defp find_project_app_name(_project_config), do: {:error, :cannot_infer_app_name}

  defp find_mix_project_namespace(ast) do
    case ast do
      ast when is_list(ast) ->
        ast
        |> Enum.reduce_while({:error, :cannot_infer_app_name}, fn node, _acc ->
          {status, result} = find_mix_project_namespace(node)
          acc_op = if status == :ok, do: :halt, else: :cont

          {acc_op, {status, result}}
        end)

      {:defmodule, _, [{:__aliases__, _, [namespace, :MixProject]} | _rest]} ->
        {:ok, namespace}

      {:__block__, _, contents} ->
        find_mix_project_namespace(contents)

      _ ->
        {:error, :cannot_infer_app_name}
    end
  end
end
