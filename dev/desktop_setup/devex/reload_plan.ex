defmodule DesktopSetup.Devex.ReloadPlan do
  @moduledoc "Plans source-change handling by layer; it never executes a reload."

  @asset_exts ~w(.js .mjs .cjs .css .scss .sass .svg .png .jpg .jpeg .webp .woff .woff2)
  @beam_exts ~w(.ex .heex)
  @native_exts ~w(.swift .kt .java .cpp .c .h .hpp .gradle .pbxproj)

  def plan(paths, os, allowlisted_modules \\ [], compiled_modules \\ [])

  def plan(paths, os, allowlisted_modules, compiled_modules)
      when is_list(paths) and os in [:ios, :android, "ios", "android"] and
             is_list(allowlisted_modules) and is_list(compiled_modules) do
    paths = Enum.uniq(paths)

    cond do
      paths == [] or Enum.any?(paths, &(not safe_relative_path?(&1))) ->
        {:error, :invalid_changed_paths}

      length(Enum.uniq(Enum.map(paths, &change_layer/1))) > 1 ->
        {:error, :mixed_change_set_requires_separate_plans}

      Enum.all?(paths, &(&1 |> change_layer() == :native_runtime)) ->
        {:ok, runtime_plan(os, paths)}

      Enum.all?(paths, &(&1 |> change_layer() == :native_shell)) ->
        {:ok, native_plan(os, paths)}

      Enum.all?(paths, &(&1 |> change_layer() == :web_assets)) ->
        {:ok, asset_plan(os, paths)}

      Enum.all?(paths, &(&1 |> change_layer() == :beam)) ->
        {:ok, beam_plan(paths, allowlisted_modules, compiled_modules)}

      true ->
        {:error, :unsupported_change_set}
    end
  end

  def plan(_, _, _, _), do: {:error, :invalid_plan}

  defp beam_plan(paths, allowlist, compiled_modules) do
    compiled_modules = Enum.uniq(compiled_modules)
    allowlisted = compiled_modules != [] and Enum.all?(compiled_modules, &(&1 in allowlist))
    has_heex = Enum.any?(paths, &(Path.extname(&1) == ".heex"))

    %{
      "change_layer" => "beam",
      "status" => if(allowlisted, do: "planned", else: "blocked"),
      "changed_paths" => paths,
      "steps" => [
        %{"name" => "compile", "command" => ["mix", "compile", "--force"]},
        %{
          "name" => "bundle_allowlisted_modules",
          "modules" => compiled_modules,
          "status" => if(allowlisted, do: "planned", else: "blocked")
        },
        %{"name" => "authenticated_target_module_reload", "status" => "not_run"}
      ],
      "dependent_recompile_required" => has_heex,
      "module_reload_available" => allowlisted,
      "restart_required" => not allowlisted,
      "native_reinstall_required" => false,
      "failure_fallback" =>
        "restore previous module BEAM; require app restart if rollback is incomplete"
    }
  end

  defp asset_plan(os, paths) do
    %{
      "change_layer" => "web_assets",
      "status" => "planned",
      "changed_paths" => paths,
      "steps" => [
        %{"name" => "deploy_assets", "command" => ["mix", "assets.deploy"]},
        %{
          "name" => "rebuild_app_zip",
          "command" => ["mix", "desktop.build", "--os", os_string(os)]
        },
        %{"name" => "rebuild_native_artifact", "status" => "required"},
        %{"name" => "install_and_relaunch", "status" => "required"},
        %{"name" => "verify_webview_reload", "status" => "not_run"}
      ],
      "dependent_recompile_required" => false,
      "module_reload_available" => false,
      "restart_required" => true,
      "native_reinstall_required" => true
    }
  end

  defp native_plan(os, paths) do
    %{
      "change_layer" => "native_shell",
      "status" => "planned",
      "changed_paths" => paths,
      "steps" => [
        %{"name" => "native_rebuild", "os" => os_string(os), "status" => "required"},
        %{"name" => "reinstall_and_relaunch", "status" => "required"}
      ],
      "dependent_recompile_required" => false,
      "module_reload_available" => false,
      "restart_required" => true,
      "native_reinstall_required" => true
    }
  end

  defp runtime_plan(os, paths) do
    %{
      "change_layer" => "native_runtime",
      "status" => "planned",
      "changed_paths" => paths,
      "steps" => [
        %{"name" => "rebuild_runtime_package", "os" => os_string(os), "status" => "required"},
        %{
          "name" => "rebuild_app_zip",
          "command" => ["mix", "desktop.build", "--os", os_string(os)]
        },
        %{"name" => "rebuild_native_artifact", "status" => "required"},
        %{"name" => "reinstall_and_restart_vm", "status" => "required"}
      ],
      "dependent_recompile_required" => false,
      "module_reload_available" => false,
      "restart_required" => true,
      "native_reinstall_required" => true
    }
  end

  defp runtime_change?(path) do
    path_components = Path.split(path)
    extension = Path.extname(path)

    "erts" in path_components or "otp" in path_components or "c_src" in path_components or
      (extension in [".so", ".dylib", ".a"] and
         Enum.any?(path_components, &(&1 in ["priv", "c_src", "native", "runtime"])))
  end

  defp change_layer(path) do
    cond do
      runtime_change?(path) -> :native_runtime
      native_change?(path) -> :native_shell
      asset_change?(path) -> :web_assets
      beam_change?(path) -> :beam
      true -> :unsupported
    end
  end

  defp native_change?(path), do: Path.extname(path) in @native_exts

  defp asset_change?(path) do
    Path.extname(path) in @asset_exts or
      (String.starts_with?(path, "assets/") and Path.extname(path) in @asset_exts)
  end

  defp beam_change?(path), do: Path.extname(path) in @beam_exts

  defp safe_relative_path?(path) when is_binary(path) do
    path != "" and not String.contains?(path, ["\\", <<0>>]) and Path.type(path) == :relative and
      Enum.all?(Path.split(path), &(&1 not in [".", "..", ""]))
  end

  defp safe_relative_path?(_), do: false

  defp os_string(os) when is_atom(os), do: Atom.to_string(os)
  defp os_string(os), do: os
end
