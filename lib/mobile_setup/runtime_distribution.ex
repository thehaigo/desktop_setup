defmodule MobileSetup.RuntimeDistribution do
  @moduledoc false

  alias MobileSetup.{
    AndroidNifAssets,
    AndroidRuntimeHandoff,
    IosRuntimeProfile,
    IosSplitRuntime,
    RuntimeManifest,
    SetupAssets
  }

  @catalog ".mobile-runtime-catalog.json"
  @profile ".desktop-runtime-profile"
  @default_catalog_path Path.expand(
                          "../../priv/runtime-catalogs/otp-28.5.0.9-elixir-1.19.5.json",
                          __DIR__
                        )
  @external_resource @default_catalog_path
  @default_catalog File.read!(@default_catalog_path)
  @max_catalog 65_536
  @max_manifest 2 * 1024 * 1024
  @max_asset 256 * 1024 * 1024
  @profiles ~w(none sqlite turso)
  @abis ~w(arm64-v8a armeabi-v7a x86_64)
  @asset_path ~r{\A[A-Za-z0-9_][A-Za-z0-9_.-]*(?:/[A-Za-z0-9_][A-Za-z0-9_.-]*)*\z}
  @hash ~r/\A[0-9a-f]{64}\z/

  def configured?(project_root, opts) do
    catalog_path(project_root, opts) != nil or opts[:runtime_source] != nil
  end

  def prepare(os, project_root, native_root, opts) when os in [:ios, :android] do
    with {:ok, catalog} <- configured_catalog(project_root, opts),
         {:ok, profile, marker} <- app_profile(os, project_root),
         {:ok, %{"base_url" => url, "profiles" => profiles}} <-
           selected_catalog(catalog, native_root, profile),
         {:ok, pin} <- catalog_pin(profiles, os, profile),
         source <- opts[:runtime_source] && Path.expand(opts[:runtime_source], project_root),
         {:ok, manifest_cache} <- SetupAssets.fetch_pinned(project_root, url, pin, source),
         {:ok, bytes} <- File.read(manifest_cache),
         {:ok, manifest} <- RuntimeManifest.parse(bytes),
         :ok <- validate_profile(manifest, os, profile),
         :ok <- verify_toolchain(manifest["fields"], native_root) do
      SetupAssets.with_input_directory(project_root, fn dir ->
        manifest_path = Path.join(dir, "#{os}-runtime.manifest")

        files = [
          %{path: Path.basename(manifest_path), cache_path: manifest_cache} |> Map.merge(pin)
        ]

        with {:ok, assets} <- fetch_artifacts(project_root, url, manifest["artifacts"], source),
             :ok <- SetupAssets.materialize(dir, files ++ assets) do
          stage(os, project_root, native_root, profile, marker, manifest_path, manifest)
        end
      end)
    else
      nil ->
        if opts[:runtime_source],
          do: {:error, :runtime_source_requires_catalog},
          else: :not_configured

      {:error, _} = error ->
        error
    end
  end

  defp catalog_path(project_root, opts) do
    default = Path.join(project_root, @catalog)

    opts[:runtime_catalog] || System.get_env("MOBILE_RUNTIME_CATALOG") ||
      if(File.lstat(default) != {:error, :enoent}, do: default)
  end

  defp configured_catalog(project_root, opts) do
    case catalog_path(project_root, opts) do
      nil -> {:ok, :bundled}
      path -> read_catalog(Path.expand(path, project_root))
    end
  end

  defp selected_catalog(:bundled, native_root, profile) do
    if profile in ["none", "sqlite"] and
         native_tool_versions(native_root) == {:ok, "28.5.0.9", "1.19.5"} do
      parse_catalog(@default_catalog)
    end
  end

  defp selected_catalog(catalog, _native_root, _profile), do: {:ok, catalog}

  defp read_catalog(path) do
    with {:ok, %{type: :regular, size: size}} when size <= @max_catalog <- File.lstat(path),
         {:ok, bytes} when byte_size(bytes) <= @max_catalog <- File.read(path) do
      parse_catalog(bytes)
    else
      _ -> {:error, :invalid_runtime_catalog}
    end
  end

  defp parse_catalog(bytes) do
    with {:ok, %{"format" => 1, "base_url" => url, "profiles" => profiles} = catalog} <-
           decode_catalog(bytes),
         true <- map_size(catalog) == 3 and SetupAssets.valid_https_url?(url),
         true <- valid_catalog_profiles?(profiles) do
      {:ok, catalog}
    else
      _ -> {:error, :invalid_runtime_catalog}
    end
  end

  defp decode_catalog(bytes) do
    decoders = %{
      object_start: fn _ -> %{} end,
      object_push: fn key, value, acc ->
        if Map.has_key?(acc, key), do: throw(:duplicate_catalog_field)
        Map.put(acc, key, value)
      end,
      object_finish: fn acc, outer -> {acc, outer} end
    }

    {value, nil, rest} = :json.decode(bytes, nil, decoders)
    if String.trim(rest) == "", do: {:ok, value}, else: :error
  rescue
    ErlangError -> :error
  catch
    :duplicate_catalog_field -> :error
  end

  defp valid_catalog_profiles?(profiles) when is_map(profiles) and map_size(profiles) > 0 do
    Enum.all?(profiles, fn {os, entries} ->
      os in ~w(ios android) and is_map(entries) and map_size(entries) > 0 and
        Enum.all?(entries, fn {profile, pin} ->
          profile in @profiles and match?({:ok, _}, parse_pin(pin, @max_manifest))
        end)
    end)
  end

  defp valid_catalog_profiles?(_), do: false

  defp catalog_pin(profiles, os, profile) do
    case get_in(profiles, [Atom.to_string(os), profile]) do
      nil -> {:error, {:runtime_profile_unavailable, os, profile}}
      pin -> parse_pin(pin, @max_manifest)
    end
  end

  defp parse_pin(%{"sha256" => hash, "size" => size} = pin, max)
       when map_size(pin) == 2 and is_binary(hash) and is_integer(size) and size > 0 and
              size <= max do
    if Regex.match?(@hash, hash), do: {:ok, %{sha256: hash, size: size}}, else: :error
  end

  defp parse_pin(_, _), do: :error

  defp fetch_artifacts(root, url, artifacts, source) do
    Enum.reduce_while(artifacts, {:ok, []}, fn %{
                                                 "path" => path,
                                                 "sha256" => sha256,
                                                 "size_bytes" => bytes
                                               },
                                               {:ok, result} ->
      pin = %{sha256: sha256, size: String.to_integer(bytes)}

      case SetupAssets.fetch_pinned(root, url, pin, source) do
        {:ok, cache} ->
          {:cont, {:ok, [Map.merge(pin, %{cache_path: cache, path: path}) | result]}}

        {:error, reason} ->
          {:halt, {:error, {:runtime_asset, path, reason}}}
      end
    end)
  end

  @doc false
  def validate_profile(%{"fields" => fields, "artifacts" => artifacts}, os, profile)
      when os in [:ios, :android] and profile in @profiles do
    stored_profile = fields["context.nif.profile"]
    paths = Enum.map(artifacts, & &1["path"])

    cond do
      fields["platform"] != Atom.to_string(os) or stored_profile != nif_name(os, profile) ->
        {:error, :runtime_catalog_profile_mismatch}

      length(paths) not in 1..24 or Enum.uniq(paths) != paths or
          not Enum.all?(paths, &Regex.match?(@asset_path, &1)) ->
        {:error, :invalid_runtime_artifacts}

      Enum.any?(artifacts, &(String.to_integer(&1["size_bytes"]) not in 1..@max_asset)) ->
        {:error, :runtime_artifact_size_out_of_range}

      not supported_crypto?(fields["context.openssl.version"]) ->
        {:error, :unsupported_runtime_openssl}

      os == :ios and fields["context.runtime_layout"] != "split" ->
        {:error, :split_ios_runtime_required}

      os == :android and profile == "sqlite" and
          fields["context.android.exqlite.linkage"] != "dynamic" ->
        {:error, :split_android_exqlite_required}

      true ->
        :ok
    end
  end

  defp supported_crypto?(version) when is_binary(version) do
    case Version.parse(version) do
      {:ok, %Version{major: 3, minor: 5, patch: patch, pre: [], build: nil}} when patch >= 10 ->
        true

      _ ->
        false
    end
  end

  defp supported_crypto?(_), do: false

  defp verify_toolchain(fields, native_root) do
    with {:ok, otp, elixir} <- native_tool_versions(native_root),
         true <- fields["context.otp.requested_tag"] == "OTP-" <> otp,
         true <- fields["context.elixir_version"] == elixir do
      :ok
    else
      _ -> {:error, :runtime_does_not_match_native_tool_versions}
    end
  end

  defp native_tool_versions(native_root) do
    with {:ok, contents} <- File.read(Path.join(native_root, ".tool-versions")),
         [_, otp] <- Regex.run(~r/^erlang ([0-9.]+)$/m, contents),
         [_, elixir] <- Regex.run(~r/^elixir ([0-9.]+)-otp-[0-9]+$/m, contents) do
      {:ok, otp, elixir}
    else
      _ -> :error
    end
  end

  defp app_profile(os, root) do
    case AndroidNifAssets.read_profile(root) do
      {:ok, :none} ->
        {:ok, "none", nil}

      {:ok, :exqlite} ->
        {:ok, "sqlite", nil}

      {:ok, :turso_ex} ->
        {:ok, "turso", nil}

      {:ok, :template_default} ->
        with {:ok, detected} <- IosRuntimeProfile.detect(:prod, os) do
          profile = if detected == "exqlite", do: "sqlite", else: detected
          marker = if os == :android, do: marker_bytes(profile)
          {:ok, profile, marker}
        end

      {:error, _} = error ->
        error
    end
  end

  defp marker_bytes(profile),
    do: "format=1\ndatabase=#{profile}\nnifs=#{nif_name(:android, profile)}\n"

  defp nif_name(_, "sqlite"), do: "exqlite"
  defp nif_name(:android, "turso"), do: "turso_ex"
  defp nif_name(_, profile), do: profile

  defp stage(:ios, _root, native, profile, _marker, path, _manifest) do
    with {:ok, _} <-
           IosSplitRuntime.stage(path, native, nif_name(:ios, profile), configure_xcodegen: true),
         do: :ok
  end

  defp stage(:android, root, _native, _profile, marker, path, manifest) do
    abis = for abi <- @abis, Enum.any?(manifest["artifacts"], &(&1["abi"] == abi)), do: abi

    with_marker(root, marker, fn ->
      with {:ok, _} <- AndroidRuntimeHandoff.stage(root, path, Path.dirname(path), abis), do: :ok
    end)
  end

  defp with_marker(_root, nil, callback), do: callback.()

  defp with_marker(root, marker, callback) do
    path = Path.join(root, @profile)

    with :ok <- File.write(path, marker, [:exclusive]) do
      case callback.() do
        :ok ->
          :ok

        error ->
          if File.read(path) == {:ok, marker}, do: File.rm(path)
          error
      end
    end
  end
end
