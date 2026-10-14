defmodule DesktopSetup.Devex.NativeArtifact do
  @moduledoc false

  @type ios_identity :: %{
          required(:bundle_identifier) => String.t(),
          required(:executable) => String.t(),
          required(:executable_sha256) => String.t(),
          required(:executable_mode) => non_neg_integer(),
          required(:debug_dylib_sha256) => String.t() | nil,
          required(:app_zip_sha256) => String.t() | nil,
          required(:tree_sha256) => String.t()
        }

  @doc false
  def capture_ios(path) when is_binary(path) do
    root = Path.expand(path)
    plist = Path.join(root, "Info.plist")

    with {:ok, %{type: :directory}} <- File.lstat(root),
         {:ok, %{type: :regular}} <- File.lstat(plist),
         {:ok, bundle_identifier} <- plist_value(plist, "CFBundleIdentifier"),
         {:ok, executable} <- plist_value(plist, "CFBundleExecutable"),
         :ok <- validate_executable_name(executable),
         {:ok, executable_sha256, executable_mode} <-
           regular_file_identity(Path.join(root, executable)),
         {:ok, tree_sha256, file_hashes} <- tree_sha256(root) do
      {:ok,
       %{
         bundle_identifier: bundle_identifier,
         executable: executable,
         executable_sha256: executable_sha256,
         executable_mode: executable_mode,
         debug_dylib_sha256: Map.get(file_hashes, executable <> ".debug.dylib"),
         app_zip_sha256: Map.get(file_hashes, "app.zip"),
         tree_sha256: tree_sha256
       }}
    else
      {:error, _} -> {:error, :invalid_artifact}
      _ -> {:error, :invalid_artifact}
    end
  rescue
    _ -> {:error, :invalid_artifact}
  catch
    _, _ -> {:error, :invalid_artifact}
  end

  def capture_ios(_), do: {:error, :invalid_artifact}

  @doc false
  def stage_ios(source, expected_identity)
      when is_binary(source) and is_map(expected_identity),
      do: stage_ios(source, expected_identity, :read_only, nil, %{})

  def stage_ios(_, _), do: {:error, :stage_failed}

  @doc false
  def stage_ios(source, expected_identity, stage_root_ops_overrides)
      when is_binary(source) and is_map(expected_identity) and is_map(stage_root_ops_overrides) do
    stage_ios(source, expected_identity, :read_only, nil, stage_root_ops_overrides)
  end

  def stage_ios(source, expected_identity, mode)
      when is_binary(source) and is_map(expected_identity) and
             mode in [:read_only, :product_compatible],
      do: stage_ios(source, expected_identity, mode, nil, %{})

  def stage_ios(_, _, _), do: {:error, :stage_failed}

  @doc false
  def stage_ios(source, expected_identity, mode, expected_mode_identity)
      when is_binary(source) and is_map(expected_identity) and
             mode in [:read_only, :product_compatible] and
             (is_nil(expected_mode_identity) or is_map(expected_mode_identity)),
      do: stage_ios(source, expected_identity, mode, expected_mode_identity, %{})

  def stage_ios(_, _, _, _), do: {:error, :stage_failed}

  @doc false
  def stage_ios(
        source,
        expected_identity,
        mode,
        expected_mode_identity,
        stage_root_ops_overrides
      )
      when is_binary(source) and is_map(expected_identity) and
             mode in [:read_only, :product_compatible] and
             (is_nil(expected_mode_identity) or is_map(expected_mode_identity)) and
             is_map(stage_root_ops_overrides) do
    stage_root_ops = Map.merge(default_stage_root_ops(), stage_root_ops_overrides)

    case capture_ios(source) do
      {:ok, ^expected_identity} ->
        with {:ok, mode_identity} <- expected_product_modes(source, mode, expected_mode_identity) do
          case create_stage_root(stage_root_ops) do
            {:ok, stage_root} ->
              stage_path = Path.join(stage_root.root, "selected.app")

              case copy_and_verify_stage(
                     source,
                     stage_root,
                     stage_path,
                     expected_identity,
                     mode,
                     mode_identity
                   ) do
                :ok ->
                  {:ok,
                   Map.merge(stage_root, %{
                     path: stage_path,
                     identity: expected_identity,
                     mode: mode,
                     mode_identity: mode_identity
                   })}

                {:error, reason} ->
                  cleanup_status = cleanup_stage(stage_root, stage_root_ops)
                  {:error, stage_error(reason, cleanup_status, stage_root.root)}
              end

            {:error, {:stage_error, _reason, _cleanup_status, _root} = stage_error} ->
              {:error, stage_error}

            {:error, _reason} ->
              {:error, :stage_failed}
          end
        else
          {:error, :identity_changed} ->
            {:error, :identity_changed}

          _ ->
            {:error, :stage_failed}
        end

      {:ok, _different_identity} ->
        {:error, :identity_changed}

      {:error, _reason} ->
        {:error, :stage_failed}
    end
  rescue
    _ -> {:error, :stage_failed}
  catch
    _, _ -> {:error, :stage_failed}
  end

  def stage_ios(_, _, _, _, _), do: {:error, :stage_failed}

  @doc false
  def capture_product_modes(path) when is_binary(path) do
    root = Path.expand(path)

    with {:ok, %{type: :directory, mode: root_mode}} <- File.lstat(root),
         {:ok, entries} <- all_paths(root),
         {:ok, modes} <- mode_entries(root, root_mode, entries) do
      {:ok, modes}
    else
      _ -> {:error, :invalid_artifact}
    end
  rescue
    _ -> {:error, :invalid_artifact}
  catch
    _, _ -> {:error, :invalid_artifact}
  end

  def capture_product_modes(_), do: {:error, :invalid_artifact}

  @doc false
  def matches_product_modes?(path, expected_modes)
      when is_binary(path) and is_map(expected_modes) do
    case capture_product_modes(path) do
      {:ok, ^expected_modes} -> true
      _ -> false
    end
  end

  def matches_product_modes?(_, _), do: false

  @doc false
  def matches?(path, expected_identity) when is_binary(path) and is_map(expected_identity) do
    case capture_ios(path) do
      {:ok, ^expected_identity} -> true
      _ -> false
    end
  end

  def matches?(_, _), do: false

  defp copy_and_verify_stage(
         source,
         stage_root,
         stage_path,
         expected_identity,
         mode,
         mode_identity
       ) do
    with :ok <- verify_stage_root(stage_root),
         {:ok, _copied} <- File.cp_r(source, stage_path, dereference_symlinks: false),
         :ok <- apply_staging_mode(stage_path, mode, mode_identity),
         {:ok, ^expected_identity} <- capture_ios(stage_path),
         :ok <- verify_mode_identity(source, stage_path, mode, mode_identity),
         :ok <- verify_stage_root(stage_root) do
      :ok
    else
      {:ok, _different_identity} -> {:error, :identity_changed}
      {:error, _reason} -> {:error, :stage_failed}
      _ -> {:error, :stage_failed}
    end
  rescue
    _ -> {:error, :stage_failed}
  catch
    _, _ -> {:error, :stage_failed}
  end

  defp expected_product_modes(_source, :read_only, _expected), do: {:ok, nil}

  defp expected_product_modes(source, :product_compatible, nil),
    do: capture_product_modes(source)

  defp expected_product_modes(source, :product_compatible, expected) do
    if matches_product_modes?(source, expected),
      do: {:ok, expected},
      else: {:error, :identity_changed}
  end

  defp apply_staging_mode(path, :read_only, _mode_identity), do: make_tree_read_only(path)

  defp apply_staging_mode(path, :product_compatible, mode_identity),
    do: apply_product_modes(path, mode_identity)

  defp verify_mode_identity(_source, _stage, :read_only, _mode_identity), do: :ok

  defp verify_mode_identity(source, stage, :product_compatible, mode_identity) do
    if matches_product_modes?(source, mode_identity) and
         matches_product_modes?(stage, mode_identity) do
      :ok
    else
      {:error, :mode_identity_changed}
    end
  end

  defp mode_entries(root, root_mode, entries) do
    root_entry = %{type: :directory, mode: Bitwise.band(root_mode, 0o777)}

    Enum.reduce_while(entries, {:ok, %{"." => root_entry}}, fn {path, type}, {:ok, acc} ->
      case File.lstat(path) do
        {:ok, %{type: ^type, mode: mode}} ->
          entry_mode = if type == :symlink, do: nil, else: Bitwise.band(mode, 0o777)
          relative = Path.relative_to(path, root)
          {:cont, {:ok, Map.put(acc, relative, %{type: type, mode: entry_mode})}}

        _ ->
          {:halt, {:error, :tree_changed}}
      end
    end)
  end

  defp apply_product_modes(root, mode_identity) when is_map(mode_identity) do
    entries = Enum.reject(mode_identity, fn {relative, _entry} -> relative == "." end)

    regular_files =
      entries
      |> Enum.filter(fn {_relative, entry} -> entry.type == :regular end)

    directories =
      entries
      |> Enum.filter(fn {_relative, entry} -> entry.type == :directory end)
      |> Enum.sort_by(fn {relative, _entry} -> path_depth(relative) end, :desc)

    Enum.each(regular_files, fn {relative, entry} ->
      File.chmod!(Path.join(root, relative), entry.mode)
    end)

    Enum.each(directories, fn {relative, entry} ->
      File.chmod!(Path.join(root, relative), entry.mode)
    end)

    File.chmod(root, Map.fetch!(mode_identity, ".").mode)
  rescue
    _ -> {:error, :stage_failed}
  catch
    _, _ -> {:error, :stage_failed}
  end

  defp path_depth(path), do: path |> Path.split() |> length()

  @doc false
  def identity_ref(identity) when is_map(identity) do
    %{
      "bundle_identifier" => identity.bundle_identifier,
      "executable" => identity.executable,
      "executable_sha256" => identity.executable_sha256,
      "executable_mode" => identity.executable_mode,
      "debug_dylib_sha256" => identity.debug_dylib_sha256,
      "app_zip_sha256" => identity.app_zip_sha256,
      "tree_sha256" => identity.tree_sha256
    }
  end

  defp plist_value(plist, key) do
    case System.find_executable("plutil") do
      nil ->
        {:error, :plutil_unavailable}

      executable ->
        case System.cmd(executable, ["-extract", key, "raw", "-o", "-", plist],
               stderr_to_stdout: true
             ) do
          {value, 0} ->
            value = String.trim(value)
            if value == "", do: {:error, :invalid_plist_value}, else: {:ok, value}

          {_output, _status} ->
            {:error, :invalid_plist_value}
        end
    end
  end

  defp validate_executable_name(name) do
    if name != "" and Path.basename(name) == name and not String.contains?(name, "/") do
      :ok
    else
      {:error, :invalid_executable_name}
    end
  end

  defp regular_file_identity(path) do
    with {:ok, %{type: :regular, mode: mode}} <- File.lstat(path),
         executable_mode <- Bitwise.band(mode, 0o111),
         true <- executable_mode != 0 do
      {:ok, hash_file(path), executable_mode}
    else
      _ -> {:error, :invalid_executable}
    end
  end

  defp tree_sha256(root) do
    with {:ok, entries} <- entries(root, root),
         {:ok, digest, hashes} <- digest_entries(entries) do
      {:ok, digest, hashes}
    end
  end

  defp entries(root, directory) do
    directory
    |> File.ls()
    |> case do
      {:ok, names} ->
        names
        |> Enum.sort()
        |> Enum.reduce_while({:ok, []}, fn name, {:ok, acc} ->
          path = Path.join(directory, name)
          relative = Path.relative_to(path, root)

          case File.lstat(path) do
            {:ok, %{type: :directory}} ->
              with {:ok, children} <- entries(root, path) do
                {:cont, {:ok, [{relative, :directory, "", 0} | children ++ acc]}}
              else
                _ -> {:halt, {:error, :tree_unreadable}}
              end

            {:ok, %{type: :regular, mode: mode}} ->
              executable_mode = Bitwise.band(mode, 0o111)
              {:cont, {:ok, [{relative, :regular, hash_file(path), executable_mode} | acc]}}

            {:ok, %{type: :symlink}} ->
              with {:ok, target} <- File.read_link(path),
                   :ok <- validate_symlink_target(root, path, target) do
                {:cont, {:ok, [{relative, :symlink, target, 0} | acc]}}
              else
                _ -> {:halt, {:error, :unsafe_symlink}}
              end

            _ ->
              {:halt, {:error, :unsupported_file_type}}
          end
        end)

      _ ->
        {:error, :tree_unreadable}
    end
  end

  defp validate_symlink_target(root, path, target) do
    expanded_target =
      if Path.type(target) == :absolute,
        do: Path.expand(target),
        else: Path.expand(target, Path.dirname(path))

    if expanded_target == root or String.starts_with?(expanded_target, root <> "/") do
      :ok
    else
      {:error, :unsafe_symlink}
    end
  end

  defp digest_entries(entries) do
    # The identity covers sorted relative paths, node types, file-content hashes,
    # executable bits, and symlink text. Other POSIX mode bits and extended
    # attributes are intentionally excluded.
    entries
    |> Enum.sort_by(&elem(&1, 0))
    |> Enum.reduce(
      {:crypto.hash_init(:sha256), %{}},
      fn {relative, type, value, executable_mode}, {ctx, hashes} ->
        type_name = Atom.to_string(type)
        path_size = <<byte_size(relative)::unsigned-64>>
        type_bytes = type_name
        type_size = <<byte_size(type_bytes)::unsigned-8>>

        identity_value =
          if type == :regular,
            do: value <> <<executable_mode::unsigned-16>>,
            else: value

        value_size = <<byte_size(identity_value)::unsigned-64>>
        record = [path_size, relative, type_size, type_bytes, value_size, identity_value]
        next_hashes = if type == :regular, do: Map.put(hashes, relative, value), else: hashes
        {:crypto.hash_update(ctx, record), next_hashes}
      end
    )
    |> then(fn {ctx, hashes} ->
      {:ok, ctx |> :crypto.hash_final() |> Base.encode16(case: :lower), hashes}
    end)
  end

  defp hash_file(path) do
    path
    |> File.stream!(1_048_576, [])
    |> Enum.reduce(:crypto.hash_init(:sha256), &:crypto.hash_update(&2, &1))
    |> :crypto.hash_final()
    |> Base.encode16(case: :lower)
  end

  defp create_stage_root(stage_root_ops) do
    stage_root = Path.join(System.tmp_dir!(), "desktop-run-ios-" <> random_suffix())

    case call_stage_root_op(stage_root_ops.mkdir, [stage_root]) do
      :ok ->
        case call_stage_root_op(stage_root_ops.identity, [stage_root]) do
          {:ok, root_identity} ->
            stage = %{root: stage_root, root_identity: root_identity}

            case call_stage_root_op(stage_root_ops.chmod, [stage_root, 0o700]) do
              :ok ->
                {:ok, stage}

              _ ->
                cleanup_status = cleanup_stage(stage, stage_root_ops)
                {:error, stage_error(:stage_unavailable, cleanup_status, stage_root)}
            end

          _ ->
            # The directory exists, but without a verified identity it is not
            # safe to remove or otherwise mutate it.
            {:error, stage_error(:stage_unavailable, :unverified, stage_root)}
        end

      {:error, _reason} ->
        {:error, :stage_unavailable}

      _ ->
        {:error, :stage_unavailable}
    end
  end

  defp default_stage_root_ops do
    %{
      mkdir: &File.mkdir/1,
      identity: &stage_root_identity/1,
      chmod: &File.chmod/2,
      remove: &remove_stage/1
    }
  end

  defp cleanup_stage(stage, stage_root_ops) do
    case call_stage_root_op(stage_root_ops.remove, [stage]) do
      :ok -> :removed
      {:error, :stage_cleanup_unverified} -> :unverified
      _ -> :failed
    end
  end

  defp stage_error(reason, cleanup_status, root),
    do: {:stage_error, reason, cleanup_status, root}

  defp call_stage_root_op(operation, arguments) do
    apply(operation, arguments)
  rescue
    _ -> {:error, :operation_failed}
  catch
    _, _ -> {:error, :operation_failed}
  end

  defp random_suffix do
    :crypto.strong_rand_bytes(12) |> Base.encode16(case: :lower)
  end

  defp make_tree_read_only(root) do
    with {:ok, entries} <- all_paths(root) do
      Enum.each(entries, fn {path, type} ->
        case type do
          :directory ->
            File.chmod!(path, 0o500)

          :regular ->
            {:ok, stat} = File.stat(path)
            File.chmod!(path, Bitwise.band(stat.mode, 0o555))

          :symlink ->
            :ok
        end
      end)

      File.chmod(root, 0o500)
    end
  end

  defp all_paths(root) do
    case File.ls(root) do
      {:ok, names} ->
        names
        |> Enum.sort()
        |> Enum.reduce_while({:ok, []}, fn name, {:ok, acc} ->
          path = Path.join(root, name)

          case File.lstat(path) do
            {:ok, %{type: :directory}} ->
              with {:ok, children} <- all_paths(path) do
                {:cont, {:ok, [{path, :directory} | children ++ acc]}}
              else
                _ -> {:halt, {:error, :tree_unreadable}}
              end

            {:ok, %{type: type}} when type in [:regular, :symlink] ->
              {:cont, {:ok, [{path, type} | acc]}}

            _ ->
              {:halt, {:error, :tree_unreadable}}
          end
        end)

      _ ->
        {:error, :tree_unreadable}
    end
  end

  @doc false
  def remove_stage(%{root: root, root_identity: root_identity})
      when is_binary(root) and is_map(root_identity) do
    with :ok <- verify_stage_root(%{root: root, root_identity: root_identity}),
         :ok <- make_tree_writable(root, root_identity),
         :ok <- verify_stage_root(%{root: root, root_identity: root_identity}),
         {:ok, _removed} <- File.rm_rf(root) do
      :ok
    else
      {:error, :stage_cleanup_unverified} -> {:error, :stage_cleanup_unverified}
      _ -> {:error, :stage_cleanup_failed}
    end
  rescue
    _ -> {:error, :stage_cleanup_failed}
  end

  def remove_stage(%{root: root}) when is_binary(root),
    do: {:error, :stage_cleanup_unverified}

  def remove_stage(_), do: :ok

  defp stage_root_identity(path) do
    case File.lstat(path) do
      {:ok,
       %{
         type: :directory,
         inode: inode,
         major_device: major_device,
         minor_device: minor_device
       }} ->
        {:ok, %{inode: inode, major_device: major_device, minor_device: minor_device}}

      _ ->
        {:error, :stage_cleanup_unverified}
    end
  end

  defp verify_stage_root(%{root: root, root_identity: expected}) do
    with {:ok, actual} <- stage_root_identity(root),
         true <- actual == expected do
      :ok
    else
      _ -> {:error, :stage_cleanup_unverified}
    end
  end

  defp make_tree_writable(root, root_identity) do
    stage = %{root: root, root_identity: root_identity}

    with :ok <- verify_stage_root(stage),
         {:ok, entries} <- all_paths(root),
         :ok <- verify_stage_root(stage) do
      Enum.each(entries, fn {path, type} ->
        if type == :directory, do: File.chmod!(path, 0o700)
      end)

      with :ok <- verify_stage_root(stage), do: File.chmod(root, 0o700)
    end
  end
end
