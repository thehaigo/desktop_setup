defmodule DesktopSetup.Devex.IexDevBundle do
  @moduledoc """
  Builds and verifies the fixed support bundle for one target-bound IEx grant.

  It contains only the protocol/runtime support modules listed below. App
  modules and user code are never copied into this bundle. Output belongs under
  the host Mix build directory and is separate from release/native assets.
  """

  alias DesktopSetup.Devex.{
    IexBootstrap,
    IexBootstrapStore,
    IexHostSession,
    IexProtocol,
    IexSession,
    IexTargetRuntime,
    IexTLSClient,
    IexTLSHostListener,
    IexWire,
    StatusTLSClient
  }

  @format "elixir-desktop-iex-support-bundle"
  @schema_version 1
  @max_manifest_bytes 1_048_576
  @max_module_bytes 4 * 1024 * 1024
  @max_bundle_bytes 20 * 1024 * 1024
  @target_keys ~w(app_build_id app_id device elixir_version erts_version otp_release os target_arch)
  @runtime_keys ~w(elixir_version erts_version otp_release)
  @module_keys ~w(name path sha256 size_bytes)
  @manifest_keys ~w(app bundle_id format modules runtime_identity schema_version target)
  @module_name ~r/\A[A-Z][A-Za-z0-9_]*(?:\.[A-Z][A-Za-z0-9_]*)*\z/
  @app_name ~r/\A[a-z][a-z0-9_]{0,63}\z/
  @sha256 ~r/\A[0-9a-f]{64}\z/
  @app_id ~r/\A[A-Za-z0-9-]+(?:\.[A-Za-z0-9-]+)+\z/
  @device_id ~r/\A[A-Za-z0-9][A-Za-z0-9._:-]{0,127}\z/
  @ios_udid ~r/\A[0-9A-Fa-f]{8}-[0-9A-Fa-f]{4}-[0-9A-Fa-f]{4}-[0-9A-Fa-f]{4}-[0-9A-Fa-f]{12}\z/

  @support_modules [
    IexBootstrap,
    IexBootstrapStore,
    __MODULE__,
    IexHostSession,
    IexProtocol,
    IexSession,
    IexTargetRuntime,
    IexTLSClient,
    IexTLSHostListener,
    IexWire,
    StatusTLSClient
  ]

  def support_modules, do: @support_modules
  def max_module_bytes, do: @max_module_bytes
  def max_manifest_bytes, do: @max_manifest_bytes

  def bundle_id(target, app) when is_map(target) and is_atom(app) do
    with :ok <- validate_target(target),
         {:ok, modules} <- support_beams() do
      {:ok, prepare(target, app, modules).manifest["bundle_id"]}
    end
  rescue
    _ -> {:error, :invalid_iex_bundle}
  end

  def bundle_id(_, _), do: {:error, :invalid_iex_bundle}

  def build(output, target, app) when is_binary(output) and is_map(target) and is_atom(app) do
    output = Path.expand(output)

    with :ok <- validate_target(target),
         {:ok, modules} <- support_beams(),
         prepared <- prepare(target, app, modules),
         :ok <- ensure_output_parent(Path.dirname(output)),
         {:ok, result} <- write_or_reuse(output, prepared) do
      {:ok, result}
    end
  rescue
    _ -> {:error, :invalid_iex_bundle}
  catch
    _, _ -> {:error, :invalid_iex_bundle}
  end

  def build(_, _, _), do: {:error, :invalid_iex_bundle}

  def verify(root) when is_binary(root) do
    root = Path.expand(root)

    with :ok <- safe_directory(root),
         {:ok, bytes} <- read_regular(Path.join(root, "manifest.json"), @max_manifest_bytes),
         manifest when is_map(manifest) <- :json.decode(bytes),
         :ok <- validate_manifest(manifest),
         {:ok, modules} <- verify_modules(root, manifest["modules"]) do
      {:ok, %{path: root, manifest: manifest, modules: modules}}
    else
      {:error, _reason} = error -> error
      _ -> {:error, :invalid_iex_bundle}
    end
  rescue
    _ -> {:error, :invalid_iex_bundle}
  catch
    _, _ -> {:error, :invalid_iex_bundle}
  end

  def verify(_), do: {:error, :invalid_iex_bundle}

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
        _ -> {:halt, {:error, :iex_support_module_unavailable}}
      end
    end)
    |> case do
      {:ok, modules} -> {:ok, Enum.reverse(modules)}
      error -> error
    end
  end

  defp prepare(target, app, modules) do
    core = %{
      "format" => @format,
      "schema_version" => @schema_version,
      "app" => Atom.to_string(app),
      "target" => target,
      "runtime_identity" => %{
        "elixir_version" => System.version(),
        "erts_version" => List.to_string(:erlang.system_info(:version)),
        "otp_release" => System.otp_release()
      },
      "modules" => Enum.map(modules, &Map.drop(&1, [:beam]))
    }

    manifest = Map.put(core, "bundle_id", sha256(canonical_json(core)))

    %{
      manifest: manifest,
      modules: Map.new(modules, &{&1["path"], &1.beam})
    }
  end

  defp write_or_reuse(output, prepared) do
    case verify(output) do
      {:ok, %{manifest: %{"bundle_id" => id} = manifest}} ->
        if id == prepared.manifest["bundle_id"],
          do: {:ok, %{path: output, manifest: manifest, reused: true}},
          else: {:error, :different_bundle_exists}

      {:error, :enoent} ->
        write_new(output, prepared)

      {:error, :invalid_iex_bundle} ->
        case File.lstat(output) do
          {:error, :enoent} -> write_new(output, prepared)
          _ -> {:error, :unsafe_existing_bundle}
        end

      _ ->
        {:error, :unsafe_existing_bundle}
    end
  end

  defp write_new(output, prepared) do
    case File.mkdir(output) do
      :ok ->
        write_owned_bundle(output, prepared)

      _ ->
        {:error, :unsafe_existing_bundle}
    end
  end

  defp write_owned_bundle(output, prepared) do
    identity =
      case File.lstat(output) do
        {:ok, %File.Stat{type: :directory} = stat} -> directory_identity(stat)
        _ -> nil
      end

    result =
      with true <- is_tuple(identity),
           :ok <- File.chmod(output, 0o700),
           {:ok, %File.Stat{type: :directory} = current} <- File.lstat(output),
           true <- identity == directory_identity(current),
           ebin <- Path.join(output, "ebin"),
           :ok <- File.mkdir(ebin),
           :ok <- File.chmod(ebin, 0o700),
           :ok <- write_payloads(output, prepared.modules),
           manifest_bytes <- :json.encode(prepared.manifest) |> IO.iodata_to_binary(),
           true <- byte_size(manifest_bytes) in 1..@max_manifest_bytes,
           :ok <- write_new_file(Path.join(output, "manifest.json"), manifest_bytes) do
        {:ok, %{path: output, manifest: prepared.manifest, reused: false}}
      else
        _ -> {:error, :bundle_write_failed}
      end

    case result do
      {:ok, _} = success ->
        success

      _ ->
        cleanup_owned_directory(output, identity)
        {:error, :bundle_write_failed}
    end
  end

  defp write_payloads(root, payloads) do
    Enum.reduce_while(payloads, :ok, fn {relative, bytes}, :ok ->
      case write_new_file(Path.join(root, relative), bytes) do
        :ok -> {:cont, :ok}
        error -> {:halt, error}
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

        close_result = File.close(io)
        if result == :ok and close_result == :ok, do: :ok, else: {:error, :write_failed}

      _ ->
        {:error, :write_failed}
    end
  end

  defp validate_manifest(manifest) do
    core = Map.delete(manifest, "bundle_id")

    with true <- exact_keys?(manifest, @manifest_keys),
         true <- manifest["format"] == @format,
         true <- manifest["schema_version"] == @schema_version,
         true <- is_binary(manifest["app"]) and Regex.match?(@app_name, manifest["app"]),
         true <- is_binary(manifest["bundle_id"]) and Regex.match?(@sha256, manifest["bundle_id"]),
         true <- manifest["bundle_id"] == sha256(canonical_json(core)),
         :ok <- validate_target(manifest["target"]),
         :ok <- validate_runtime_identity(manifest["runtime_identity"]),
         :ok <- validate_module_manifest(manifest["modules"]) do
      :ok
    else
      _ -> {:error, :invalid_iex_manifest}
    end
  rescue
    _ -> {:error, :invalid_iex_manifest}
  end

  defp validate_module_manifest(modules) when is_list(modules) do
    expected =
      Enum.map(
        @support_modules,
        &(&1 |> Atom.to_string() |> String.replace_prefix("Elixir.", ""))
      )
      |> Enum.sort()

    names = Enum.map(modules, & &1["name"])

    if Enum.sort(names) == expected and length(names) == length(expected) and
         Enum.all?(modules, fn entry ->
           exact_keys?(entry, @module_keys) and Regex.match?(@module_name, entry["name"]) and
             entry["path"] == "ebin/Elixir.#{entry["name"]}.beam" and
             is_binary(entry["sha256"]) and Regex.match?(@sha256, entry["sha256"]) and
             is_integer(entry["size_bytes"]) and entry["size_bytes"] in 1..@max_module_bytes
         end) and Enum.sum(Enum.map(modules, & &1["size_bytes"])) <= @max_bundle_bytes do
      :ok
    else
      {:error, :invalid_iex_module_manifest}
    end
  rescue
    _ -> {:error, :invalid_iex_module_manifest}
  end

  defp validate_module_manifest(_), do: {:error, :invalid_iex_module_manifest}

  defp verify_modules(root, modules) do
    ebin = Path.join(root, "ebin")

    with {:ok, %{type: :directory}} <- File.lstat(ebin),
         {:ok, names} <- File.ls(ebin),
         expected <- Enum.map(modules, &Path.basename(&1["path"])) |> Enum.sort(),
         true <- Enum.sort(names) == expected do
      Enum.reduce_while(modules, {:ok, %{}}, fn entry, {:ok, acc} ->
        case read_regular(Path.join(root, entry["path"]), @max_module_bytes) do
          {:ok, bytes} ->
            if byte_size(bytes) == entry["size_bytes"] and sha256(bytes) == entry["sha256"],
              do: {:cont, {:ok, Map.put(acc, entry["name"], bytes)}},
              else: {:halt, {:error, :iex_module_hash_mismatch}}

          _ ->
            {:halt, {:error, :iex_module_unavailable}}
        end
      end)
    else
      _ -> {:error, :iex_modules_unavailable}
    end
  end

  defp validate_target(target) when is_map(target) do
    with true <- exact_keys?(target, @target_keys),
         true <- is_binary(target["app_id"]) and Regex.match?(@app_id, target["app_id"]),
         true <-
           is_binary(target["app_build_id"]) and Regex.match?(@sha256, target["app_build_id"]),
         true <- is_binary(target["device"]),
         true <- valid_device?(target["os"], target["device"]),
         true <-
           target["target_arch"] in [
             "ios-simulator-arm64",
             "ios-simulator-x86_64",
             "ios-device-arm64",
             "android-arm64-v8a",
             "android-armeabi-v7a",
             "android-x86_64"
           ],
         true <- arch_matches_os?(target["os"], target["target_arch"]),
         true <- valid_text?(target["elixir_version"], 32),
         true <- valid_text?(target["erts_version"], 32),
         true <- valid_text?(target["otp_release"], 32),
         true <- target["elixir_version"] == System.version(),
         true <- target["otp_release"] == System.otp_release(),
         true <- target["erts_version"] == List.to_string(:erlang.system_info(:version)) do
      :ok
    else
      _ -> {:error, :invalid_iex_target}
    end
  rescue
    _ -> {:error, :invalid_iex_target}
  end

  defp validate_target(_), do: {:error, :invalid_iex_target}

  defp validate_runtime_identity(identity) when is_map(identity) do
    expected = %{
      "elixir_version" => System.version(),
      "erts_version" => List.to_string(:erlang.system_info(:version)),
      "otp_release" => System.otp_release()
    }

    if exact_keys?(identity, @runtime_keys) and identity == expected,
      do: :ok,
      else: {:error, :invalid_runtime_identity}
  end

  defp validate_runtime_identity(_), do: {:error, :invalid_runtime_identity}

  defp valid_device?("ios", device), do: Regex.match?(@ios_udid, device)
  defp valid_device?("android", device), do: Regex.match?(@device_id, device)
  defp valid_device?(_, _), do: false

  defp arch_matches_os?("ios", "ios-" <> _), do: true
  defp arch_matches_os?("android", "android-" <> _), do: true
  defp arch_matches_os?(_, _), do: false

  defp valid_text?(value, max_bytes),
    do:
      is_binary(value) and byte_size(value) in 1..max_bytes and
        not String.contains?(value, ["\r", "\n", <<0>>])

  defp ensure_output_parent(parent) do
    case File.lstat(parent) do
      {:ok, %{type: :directory}} -> :ok
      _ -> {:error, :unsafe_iex_bundle_parent}
    end
  end

  defp safe_directory(path) do
    case File.lstat(path) do
      {:ok, %{type: :directory}} -> :ok
      {:error, :enoent} -> {:error, :enoent}
      _ -> {:error, :unsafe_iex_bundle}
    end
  end

  defp cleanup_owned_directory(path, identity) when is_tuple(identity) do
    case File.lstat(path) do
      {:ok, %File.Stat{type: :directory} = stat} ->
        if directory_identity(stat) == identity, do: File.rm_rf(path), else: :ok

      _ ->
        :ok
    end
  end

  defp cleanup_owned_directory(_path, _identity), do: :ok

  defp directory_identity(stat), do: {stat.major_device, stat.minor_device, stat.inode}

  defp read_regular(path, limit) do
    with {:ok, %{type: :regular, size: size}} <- File.lstat(path),
         true <- size in 1..limit,
         {:ok, bytes} <- File.read(path),
         true <- byte_size(bytes) == size do
      {:ok, bytes}
    else
      _ -> {:error, :unsafe_iex_bundle_file}
    end
  end

  defp exact_keys?(map, keys), do: is_map(map) and Enum.sort(Map.keys(map)) == Enum.sort(keys)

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

  defp sha256(bytes), do: :crypto.hash(:sha256, bytes) |> Base.encode16(case: :lower)
end
