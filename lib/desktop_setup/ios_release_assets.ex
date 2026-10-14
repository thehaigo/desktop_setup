defmodule DesktopSetup.IosReleaseAssets do
  @moduledoc false

  @host_turso_nif "libturso_ex.so"

  @doc false
  def prune_host_turso_nif(release_dir, target \\ System.get_env("MIX_TARGET"))

  def prune_host_turso_nif(release_dir, "ios") when is_binary(release_dir) do
    release_root = Path.expand(release_dir)
    release_lib = Path.join(release_root, "lib")

    with :ok <- require_directory(release_root, :release_root),
         :ok <- require_directory(release_lib, :release_lib),
         {:ok, app_dirs} <- list_app_directories(release_lib),
         {:ok, candidates} <- collect_candidates(app_dirs) do
      remove_candidates(candidates, release_root)
    end
  end

  def prune_host_turso_nif(_release_dir, "ios"), do: {:error, :invalid_release_dir}
  def prune_host_turso_nif(_release_dir, _target), do: {:ok, []}

  defp require_directory(path, component) do
    case File.lstat(path) do
      {:ok, %File.Stat{type: :directory}} -> :ok
      {:ok, %File.Stat{type: :symlink}} -> {:error, {:symlink_component, component, path}}
      {:ok, %File.Stat{type: type}} -> {:error, {:not_directory, component, path, type}}
      {:error, :enoent} -> {:error, {:missing_directory, component, path}}
      {:error, reason} -> {:error, {:lstat_failed, component, path, reason}}
    end
  end

  defp list_app_directories(release_lib) do
    with {:ok, entries} <- File.ls(release_lib) do
      Enum.reduce_while(entries, {:ok, []}, fn entry, {:ok, app_dirs} ->
        app_path = Path.join(release_lib, entry)

        case File.lstat(app_path) do
          {:ok, %File.Stat{type: :directory}} ->
            {:cont, {:ok, [app_path | app_dirs]}}

          {:ok, %File.Stat{type: :symlink}} ->
            {:halt, {:error, {:symlink_component, :application, app_path}}}

          {:ok, %File.Stat{type: type}} ->
            {:halt, {:error, {:unexpected_release_entry, app_path, type}}}

          {:error, reason} ->
            {:halt, {:error, {:lstat_failed, :application, app_path, reason}}}
        end
      end)
      |> case do
        {:ok, app_dirs} -> {:ok, Enum.reverse(app_dirs)}
        error -> error
      end
    end
  end

  defp collect_candidates(app_dirs) do
    Enum.reduce_while(app_dirs, {:ok, []}, fn app_dir, {:ok, candidates} ->
      case collect_app_candidate(app_dir) do
        {:ok, app_candidates} -> {:cont, {:ok, candidates ++ app_candidates}}
        {:error, reason} -> {:halt, {:error, reason}}
      end
    end)
  end

  defp collect_app_candidate(app_dir) do
    with {:ok, priv_dir} <- optional_directory(Path.join(app_dir, "priv"), :priv) do
      case priv_dir do
        nil ->
          {:ok, []}

        priv_dir ->
          with {:ok, native_dir} <- optional_directory(Path.join(priv_dir, "native"), :native) do
            if native_dir do
              collect_nif_file(Path.join(native_dir, @host_turso_nif))
            else
              {:ok, []}
            end
          end
      end
    end
  end

  defp optional_directory(path, component) do
    case File.lstat(path) do
      {:ok, %File.Stat{type: :directory}} -> {:ok, path}
      {:ok, %File.Stat{type: :symlink}} -> {:error, {:symlink_component, component, path}}
      {:ok, %File.Stat{type: type}} -> {:error, {:not_directory, component, path, type}}
      {:error, :enoent} -> {:ok, nil}
      {:error, reason} -> {:error, {:lstat_failed, component, path, reason}}
    end
  end

  defp collect_nif_file(path) do
    case File.lstat(path) do
      {:ok, %File.Stat{type: :regular}} -> {:ok, [path]}
      {:ok, %File.Stat{type: :symlink}} -> {:error, {:symlink_component, :turso_nif, path}}
      {:ok, %File.Stat{type: type}} -> {:error, {:not_regular_file, path, type}}
      {:error, :enoent} -> {:ok, []}
      {:error, reason} -> {:error, {:lstat_failed, :turso_nif, path, reason}}
    end
  end

  defp remove_candidates(candidates, release_root) do
    Enum.reduce_while(candidates, {:ok, []}, fn path, {:ok, removed} ->
      case File.rm(path) do
        :ok ->
          relative_path = Path.relative_to(path, release_root)
          {:cont, {:ok, [relative_path | removed]}}

        {:error, reason} ->
          {:halt, {:error, {:remove_failed, path, reason}}}
      end
    end)
    |> case do
      {:ok, removed} -> {:ok, Enum.reverse(removed)}
      error -> error
    end
  end
end
