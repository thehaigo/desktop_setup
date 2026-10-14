defmodule DesktopSetup.Devex.StatusDevBundle do
  @moduledoc """
  Builds and verifies an external, target-specific status-only BEAM bundle.

  The bundle contains a fixed set of status transport/provider modules under
  `ebin/`; it never contains the app's reload modules. The only app modules it
  names are the independent `status_module_allowlist` used for optional hashes.
  Bundles are stored under the host Mix build directory and are not release or
  native resources.
  """

  alias DesktopSetup.Devex.{
    RuntimeStatus,
    StatusBootstrap,
    StatusBootstrapStore,
    StatusClient,
    StatusDiagnostic,
    StatusTargetRuntime,
    StatusTLSClient
  }

  @format "elixir-desktop-dev-status-bundle"
  @schema_version 1
  @max_manifest_bytes 1_048_576
  @max_module_bytes 4 * 1024 * 1024
  @module_name ~r/\A[A-Z][A-Za-z0-9_]*(?:\.[A-Z][A-Za-z0-9_]*)*\z/
  @app_name ~r/\A[a-z][a-z0-9_]{0,63}\z/
  @digest ~r/\A[0-9a-f]{64}\z/
  @support_modules [
    RuntimeStatus,
    StatusBootstrap,
    StatusBootstrapStore,
    StatusClient,
    StatusDiagnostic,
    StatusTLSClient,
    __MODULE__,
    StatusTargetRuntime
  ]
  @manifest_keys ~w(format schema_version bundle_id target target_arch app app_version app_build_id runtime_profile runtime_identity status_module_allowlist modules)
  @target_keys ~w(app_id os device)
  @profile_keys ~w(database nifs)
  @runtime_identity_keys ~w(elixir_version otp_release erts_version)
  @module_keys ~w(name path sha256 size_bytes)

  def support_modules, do: @support_modules
  def max_manifest_bytes, do: @max_manifest_bytes
  def max_module_bytes, do: @max_module_bytes

  def bundle_id(attrs) when is_map(attrs) do
    with :ok <- validate_attrs(attrs),
         {:ok, modules} <- support_beams() do
      {:ok, manifest(attrs, modules)["bundle_id"]}
    end
  rescue
    _ -> {:error, :invalid_status_bundle}
  end

  def bundle_id(_), do: {:error, :invalid_status_bundle}

  @doc "Builds a separate status bundle from the already compiled host modules."
  def build(output, attrs) when is_binary(output) and is_map(attrs) do
    do_build(output, attrs, nil)
  end

  def build(_, _), do: {:error, :invalid_status_bundle}

  @doc "Builds a status bundle beneath an existing directory, creating private child directories."
  def build_in(output, attrs, root)
      when is_binary(output) and is_map(attrs) and is_binary(root) do
    do_build(output, attrs, root)
  end

  def build_in(_, _, _), do: {:error, :invalid_status_bundle}

  defp do_build(output, attrs, parent_root) do
    with :ok <- validate_attrs(attrs),
         {:ok, module_entries} <- support_beams(),
         manifest <- manifest(attrs, module_entries),
         {:ok, prepared} <- prepare(manifest, module_entries),
         {:ok, result} <- write_bundle(Path.expand(output), prepared, parent_root) do
      {:ok, result}
    end
  rescue
    _ -> {:error, :invalid_status_bundle}
  catch
    _, _ -> {:error, :invalid_status_bundle}
  end

  @doc "Verifies the status bundle root and each fixed support BEAM before startup."
  def verify(root) when is_binary(root) do
    root = Path.expand(root)

    with :ok <- safe_root(root),
         {:ok, contents} <- read_regular(Path.join(root, "manifest.json"), @max_manifest_bytes),
         manifest when is_map(manifest) <- :json.decode(contents),
         :ok <- validate_manifest(manifest),
         {:ok, modules} <- verify_modules(root, manifest["modules"]) do
      {:ok, %{path: root, manifest: manifest, modules: modules}}
    else
      {:error, _reason} = error -> error
      _ -> {:error, :invalid_status_bundle}
    end
  rescue
    _ -> {:error, :invalid_status_bundle}
  catch
    _, _ -> {:error, :invalid_status_bundle}
  end

  def verify(_), do: {:error, :invalid_status_bundle}

  defp validate_attrs(attrs) do
    required = [
      :target,
      :target_arch,
      :app,
      :app_version,
      :app_build_id,
      :runtime_profile,
      :status_module_allowlist
    ]

    if Enum.all?(required, &Map.has_key?(attrs, &1)) and valid_target?(attrs.target) and
         valid_arch?(attrs.target["os"], attrs.target_arch) and is_atom(attrs.app) and
         Regex.match?(@app_name, Atom.to_string(attrs.app)) and valid_text?(attrs.app_version) and
         valid_digest?(attrs.app_build_id) and valid_profile?(attrs.runtime_profile) and
         valid_allowlist?(attrs.status_module_allowlist) do
      :ok
    else
      {:error, :invalid_status_bundle_identity}
    end
  rescue
    _ -> {:error, :invalid_status_bundle_identity}
  end

  defp support_beams do
    Enum.reduce_while(@support_modules, {:ok, []}, fn module, {:ok, acc} ->
      name = module |> Atom.to_string() |> String.replace_prefix("Elixir.", "")
      path = :code.which(module) |> List.to_string()

      with true <- path != "non_existing",
           {:ok, %{type: :regular, size: size}} <- File.lstat(path),
           true <- size in 1..@max_module_bytes,
           {:ok, beam} <- File.read(path) do
        entry = %{
          "name" => name,
          "path" => "ebin/Elixir.#{name}.beam",
          "sha256" => sha256(beam),
          "size_bytes" => byte_size(beam),
          beam: beam
        }

        {:cont, {:ok, [entry | acc]}}
      else
        _ -> {:halt, {:error, :status_support_module_unavailable}}
      end
    end)
    |> case do
      {:ok, entries} -> {:ok, Enum.reverse(entries)}
      error -> error
    end
  end

  defp manifest(attrs, modules) do
    target = Map.take(attrs.target, @target_keys)

    %{
      "format" => @format,
      "schema_version" => @schema_version,
      "target" => target,
      "target_arch" => attrs.target_arch,
      "app" => Atom.to_string(attrs.app),
      "app_version" => attrs.app_version,
      "app_build_id" => attrs.app_build_id,
      "runtime_profile" => Map.take(attrs.runtime_profile, @profile_keys),
      "runtime_identity" => %{
        "elixir_version" => System.version(),
        "otp_release" => System.otp_release(),
        "erts_version" => List.to_string(:erlang.system_info(:version))
      },
      "status_module_allowlist" =>
        attrs.status_module_allowlist |> Enum.map(&normalize_module_name/1) |> Enum.sort(),
      "modules" => Enum.map(modules, &Map.drop(&1, [:beam]))
    }
    |> then(fn core -> Map.put(core, "bundle_id", sha256(canonical_json(core))) end)
  end

  defp prepare(manifest, modules) do
    {:ok,
     %{
       manifest: manifest,
       modules: Map.new(modules, &{&1["path"], &1.beam})
     }}
  end

  defp write_bundle(output, prepared, parent_root) do
    case ensure_parent(Path.dirname(output), parent_root) do
      {:ok, created_parents} ->
        case verify(output) do
          {:ok, %{manifest: %{"bundle_id" => id} = manifest}} ->
            if id == prepared.manifest["bundle_id"],
              do: {:ok, %{path: output, manifest: manifest, reused: true}},
              else: {:error, :different_bundle_exists}

          {:error, :enoent} ->
            write_new(output, prepared, created_parents)

          {:error, :invalid_status_bundle} ->
            case File.lstat(output) do
              {:error, :enoent} -> write_new(output, prepared, created_parents)
              _ -> {:error, :unsafe_existing_bundle}
            end

          _ ->
            {:error, :unsafe_existing_bundle}
        end

      {:error, _reason} = error ->
        error
    end
  end

  defp write_new(output, prepared, created_parents) do
    case create_bundle_root(output) do
      {:ok, root_identity} ->
        result =
          with ebin <- Path.join(output, "ebin"),
               :ok <- File.mkdir(ebin),
               :ok <- File.chmod(ebin, 0o700),
               :ok <- write_payloads(output, prepared.modules),
               :ok <-
                 write_new_file(
                   Path.join(output, "manifest.json"),
                   :json.encode(prepared.manifest) |> IO.iodata_to_binary()
                 ) do
            :ok
          end

        case result do
          :ok ->
            {:ok, %{path: output, manifest: prepared.manifest, reused: false}}

          {:error, reason} ->
            cleanup_owned_directory(output, root_identity)
            cleanup_created_directories(created_parents)
            {:error, reason}
        end

      {:error, reason} ->
        cleanup_created_directories(created_parents)
        {:error, reason}
    end
  end

  defp create_bundle_root(path) do
    case File.mkdir(path) do
      :ok ->
        case File.lstat(path) do
          {:ok, %File.Stat{type: :directory} = stat} ->
            identity = directory_identity(stat)

            with :ok <- File.chmod(path, 0o700),
                 {:ok, %File.Stat{type: :directory} = current} <- File.lstat(path),
                 true <- identity == directory_identity(current) do
              {:ok, identity}
            else
              _ ->
                cleanup_owned_empty_directory(path, identity)
                {:error, :unsafe_status_bundle}
            end

          _ ->
            {:error, :unsafe_status_bundle}
        end

      {:error, _reason} ->
        {:error, :unsafe_status_bundle}
    end
  end

  defp ensure_parent(parent, nil) do
    case File.lstat(parent) do
      {:ok, %File.Stat{type: :directory}} -> {:ok, []}
      _ -> {:error, :unsafe_status_bundle_parent}
    end
  end

  defp ensure_parent(parent, root) do
    root = Path.expand(root)
    relative = parent |> Path.expand() |> Path.relative_to(root)

    with {:ok, %File.Stat{type: :directory}} <- File.lstat(root),
         :ok <- valid_parent_relative_path(relative) do
      ensure_parent_components(root, relative)
    else
      _ -> {:error, :unsafe_status_bundle_parent}
    end
  end

  defp valid_parent_relative_path("."), do: :ok

  defp valid_parent_relative_path(relative) do
    parts = Path.split(relative)

    if Path.type(relative) == :relative and parts != [] and
         Enum.all?(parts, &(&1 not in [".", "..", ""])) do
      :ok
    else
      {:error, :unsafe_status_bundle_parent}
    end
  end

  defp ensure_parent_components(_root, "."), do: {:ok, []}

  defp ensure_parent_components(root, relative) do
    relative
    |> Path.split()
    |> Enum.reduce_while({:ok, root, []}, fn component, {:ok, current, created} ->
      path = Path.join(current, component)

      case ensure_parent_component(path) do
        {:ok, identity, created?} ->
          created = if created?, do: [{path, identity} | created], else: created
          {:cont, {:ok, path, created}}

        {:error, _} ->
          {:halt, {:error, :unsafe_status_bundle_parent, created}}
      end
    end)
    |> case do
      {:ok, _path, created} ->
        {:ok, created}

      {:error, _reason, created} ->
        cleanup_created_directories(created)
        {:error, :unsafe_status_bundle_parent}
    end
  end

  defp ensure_parent_component(path) do
    case File.lstat(path) do
      {:ok, %File.Stat{type: :directory} = stat} ->
        {:ok, directory_identity(stat), false}

      {:ok, _} ->
        {:error, :unsafe_status_bundle_parent}

      {:error, :enoent} ->
        create_parent_directory(path)

      {:error, _} ->
        {:error, :unsafe_status_bundle_parent}
    end
  end

  defp create_parent_directory(path) do
    case File.mkdir(path) do
      :ok ->
        case File.lstat(path) do
          {:ok, %File.Stat{type: :directory} = stat} ->
            identity = directory_identity(stat)

            with :ok <- File.chmod(path, 0o700),
                 {:ok, %File.Stat{type: :directory} = current} <- File.lstat(path),
                 true <- identity == directory_identity(current) do
              {:ok, identity, true}
            else
              _ ->
                cleanup_owned_empty_directory(path, identity)
                {:error, :unsafe_status_bundle_parent}
            end

          _ ->
            {:error, :unsafe_status_bundle_parent}
        end

      {:error, :eexist} ->
        case File.lstat(path) do
          {:ok, %File.Stat{type: :directory} = stat} ->
            {:ok, directory_identity(stat), false}

          _ ->
            {:error, :unsafe_status_bundle_parent}
        end

      {:error, _} ->
        {:error, :unsafe_status_bundle_parent}
    end
  end

  defp cleanup_created_directories(created) do
    Enum.each(created, fn
      {path, identity} -> cleanup_owned_empty_directory(path, identity)
      _existing_path -> :ok
    end)
  end

  defp cleanup_owned_directory(path, identity) do
    case File.lstat(path) do
      {:ok, %File.Stat{type: :directory} = stat} ->
        if directory_identity(stat) == identity, do: File.rm_rf(path), else: :ok

      _ ->
        :ok
    end
  end

  defp cleanup_owned_empty_directory(path, identity) do
    case File.lstat(path) do
      {:ok, %File.Stat{type: :directory} = stat} ->
        if directory_identity(stat) == identity, do: File.rmdir(path), else: :ok

      _ ->
        :ok
    end
  end

  defp directory_identity(stat), do: {stat.major_device, stat.minor_device, stat.inode}

  defp write_payloads(root, payloads) do
    Enum.reduce_while(payloads, :ok, fn {relative, bytes}, :ok ->
      case write_new_file(Path.join(root, relative), bytes) do
        :ok -> {:cont, :ok}
        {:error, _} = error -> {:halt, error}
      end
    end)
  end

  defp write_new_file(path, bytes) when is_binary(bytes) do
    case File.open(path, [:write, :binary, :exclusive]) do
      {:ok, io} ->
        result =
          with :ok <- File.chmod(path, 0o600),
               :ok <- IO.binwrite(io, bytes) do
            :ok
          end

        close = File.close(io)
        if result == :ok and close == :ok, do: :ok, else: {:error, :bundle_write_failed}

      {:error, reason} ->
        {:error, reason}
    end
  end

  defp validate_manifest(manifest) do
    core = Map.delete(manifest, "bundle_id")

    with true <- exact_keys?(manifest, @manifest_keys),
         true <- manifest["format"] == @format and manifest["schema_version"] == @schema_version,
         true <- valid_digest?(manifest["bundle_id"]),
         true <- manifest["bundle_id"] == sha256(canonical_json(core)),
         true <- valid_target?(manifest["target"]),
         true <- valid_arch?(manifest["target"]["os"], manifest["target_arch"]),
         true <- Regex.match?(@app_name, manifest["app"]),
         true <- valid_text?(manifest["app_version"]),
         true <- valid_digest?(manifest["app_build_id"]),
         true <- valid_profile?(manifest["runtime_profile"]),
         true <- valid_runtime_identity?(manifest["runtime_identity"]),
         true <- valid_allowlist?(manifest["status_module_allowlist"]),
         :ok <- validate_module_manifest(manifest["modules"]) do
      :ok
    else
      _ -> {:error, :invalid_status_manifest}
    end
  rescue
    _ -> {:error, :invalid_status_manifest}
  end

  defp validate_module_manifest(modules) when is_list(modules) do
    expected =
      Enum.map(@support_modules, fn module ->
        module |> Atom.to_string() |> String.replace_prefix("Elixir.", "")
      end)
      |> Enum.sort()

    names = Enum.map(modules, & &1["name"])

    if Enum.sort(names) == expected and length(names) == length(expected) and
         Enum.all?(modules, fn entry ->
           exact_keys?(entry, @module_keys) and Regex.match?(@module_name, entry["name"]) and
             entry["path"] == "ebin/Elixir.#{entry["name"]}.beam" and
             valid_digest?(entry["sha256"]) and is_integer(entry["size_bytes"]) and
             entry["size_bytes"] in 1..@max_module_bytes
         end) do
      :ok
    else
      {:error, :invalid_status_module_manifest}
    end
  end

  defp validate_module_manifest(_), do: {:error, :invalid_status_module_manifest}

  defp verify_modules(root, modules) do
    ebin = Path.join(root, "ebin")

    with {:ok, %{type: :directory}} <- File.lstat(ebin),
         {:ok, names} <- File.ls(ebin),
         expected <- Enum.map(modules, &Path.basename(&1["path"])) |> Enum.sort(),
         true <- Enum.sort(names) == expected do
      Enum.reduce_while(modules, {:ok, %{}}, fn entry, {:ok, acc} ->
        path = Path.join(root, entry["path"])

        case read_regular(path, @max_module_bytes) do
          {:ok, bytes} ->
            if byte_size(bytes) == entry["size_bytes"] and sha256(bytes) == entry["sha256"],
              do: {:cont, {:ok, Map.put(acc, entry["name"], bytes)}},
              else: {:halt, {:error, :status_module_hash_mismatch}}

          _ ->
            {:halt, {:error, :status_module_unavailable}}
        end
      end)
    else
      _ -> {:error, :status_modules_unavailable}
    end
  end

  defp safe_root(root) do
    case File.lstat(root) do
      {:ok, %{type: :directory}} -> :ok
      {:ok, _} -> {:error, :unsafe_status_bundle}
      {:error, :enoent} -> {:error, :enoent}
      {:error, _} -> {:error, :unsafe_status_bundle}
    end
  end

  defp read_regular(path, limit) do
    with {:ok, %{type: :regular, size: size}} <- File.lstat(path),
         true <- size in 1..limit,
         {:ok, bytes} <- File.read(path),
         true <- byte_size(bytes) == size do
      {:ok, bytes}
    else
      _ -> {:error, :unsafe_status_bundle_file}
    end
  end

  defp valid_target?(target) when is_map(target) do
    exact_keys?(target, @target_keys) and
      is_binary(target["app_id"]) and
      Regex.match?(~r/\A[A-Za-z0-9-]+(?:\.[A-Za-z0-9-]+)+\z/, target["app_id"]) and
      target["os"] in ["ios", "android"] and is_binary(target["device"]) and
      byte_size(target["device"]) in 1..128 and
      Regex.match?(~r/\A[A-Za-z0-9][A-Za-z0-9._:-]{0,127}\z/, target["device"])
  rescue
    _ -> false
  end

  defp valid_target?(_), do: false

  defp valid_arch?("ios", arch),
    do: arch in ["ios-simulator-arm64", "ios-simulator-x86_64", "ios-device-arm64"]

  defp valid_arch?("android", arch),
    do: arch in ["android-arm64-v8a", "android-armeabi-v7a", "android-x86_64"]

  defp valid_arch?(_, _), do: false

  defp valid_profile?(profile) when is_map(profile) do
    exact_keys?(profile, @profile_keys) and
      profile["database"] in ["none", "sqlite", "postgresql"] and
      profile["nifs"] in ["none", "exqlite"]
  end

  defp valid_profile?(_), do: false

  defp valid_runtime_identity?(identity) when is_map(identity) do
    exact_keys?(identity, @runtime_identity_keys) and
      Enum.all?(@runtime_identity_keys, &valid_text?(identity[&1]))
  end

  defp valid_runtime_identity?(_), do: false

  defp valid_allowlist?(values) when is_list(values) and length(values) <= 64 do
    normalized = Enum.map(values, &normalize_module_name/1)

    Enum.all?(normalized, &Regex.match?(@module_name, &1)) and
      length(Enum.uniq(normalized)) == length(normalized)
  rescue
    _ -> false
  end

  defp valid_allowlist?(_), do: false

  defp valid_text?(value) when is_binary(value) and byte_size(value) in 1..128,
    do: not String.contains?(value, ["\r", "\n", <<0>>])

  defp valid_text?(_), do: false

  defp normalize_module_name(module) when is_atom(module) do
    module |> Atom.to_string() |> String.replace_prefix("Elixir.", "")
  end

  defp normalize_module_name("Elixir." <> name), do: name
  defp normalize_module_name(name) when is_binary(name), do: name
  defp normalize_module_name(_), do: nil

  defp exact_keys?(map, keys) when is_map(map), do: Enum.sort(Map.keys(map)) == Enum.sort(keys)
  defp exact_keys?(_, _), do: false

  defp canonical_json(value) when is_map(value) do
    value
    |> Enum.sort_by(&elem(&1, 0))
    |> Map.new(fn {key, nested} -> {key, canonical_value(nested)} end)
    |> :json.encode()
    |> IO.iodata_to_binary()
  end

  defp canonical_value(value) when is_map(value),
    do:
      value
      |> Enum.sort_by(&elem(&1, 0))
      |> Map.new(fn {key, nested} -> {key, canonical_value(nested)} end)

  defp canonical_value(value) when is_list(value), do: Enum.map(value, &canonical_value/1)
  defp canonical_value(value), do: value

  defp valid_digest?(value), do: is_binary(value) and Regex.match?(@digest, value)
  defp sha256(bytes), do: :crypto.hash(:sha256, bytes) |> Base.encode16(case: :lower)
end
