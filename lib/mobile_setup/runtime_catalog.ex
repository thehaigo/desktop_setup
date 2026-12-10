defmodule MobileSetup.RuntimeCatalog do
  @moduledoc false

  alias MobileSetup.{RuntimeDistribution, RuntimeManifest, SetupAssets}

  @limit 2 * 1024 * 1024
  @layout [
    ios_none: {:ios, "none"},
    ios_sqlite: {:ios, "sqlite"},
    ios_turso: {:ios, "turso"},
    android_none: {:android, "none"},
    android_sqlite: {:android, "sqlite"},
    android_turso: {:android, "turso"}
  ]

  def export(base_url, output, inputs) when is_binary(output) and is_list(inputs) do
    with true <- SetupAssets.valid_https_url?(base_url),
         true <- inputs != [] and Enum.uniq_by(inputs, &elem(&1, 0)) == inputs,
         {:ok, entries} <- load_inputs(inputs),
         :ok <- verify_shared_cores(entries),
         :ok <- File.mkdir(output) do
      case write_catalog(base_url, output, entries) do
        :ok ->
          :ok

        error ->
          File.rm_rf(output)
          error
      end
    else
      false -> {:error, :invalid_base_url_or_inputs}
      {:error, :eexist} -> {:error, :catalog_output_already_exists}
      {:error, _} = error -> error
    end
  rescue
    exception in File.Error -> {:error, Exception.message(exception)}
  end

  defp load_inputs(inputs) do
    Enum.reduce_while(inputs, {:ok, []}, fn {key, path}, {:ok, entries} ->
      {os, profile} = Keyword.fetch!(@layout, key)

      with {:ok, %{type: :regular, size: size}} when size <= @limit <- File.lstat(path),
           {:ok, bytes} when byte_size(bytes) <= @limit <- File.read(path),
           {:ok, manifest} <- RuntimeManifest.parse(bytes),
           manifest <- distribution_manifest(manifest),
           :ok <- RuntimeDistribution.validate_profile(manifest, os, profile),
           :ok <- RuntimeManifest.validate_source_artifacts(manifest, Path.dirname(path)) do
        {:cont, {:ok, [{os, profile, manifest, Path.dirname(path)} | entries]}}
      else
        {:error, reason} -> {:halt, {:error, {key, reason}}}
        _ -> {:halt, {:error, {key, :invalid_runtime_manifest}}}
      end
    end)
  end

  defp distribution_manifest(%{"fields" => %{"platform" => "android"}} = manifest) do
    manifest
    |> Map.update!("artifacts", &Enum.reject(&1, fn f -> f["role"] == "runtime_archive" end))
    |> Map.update!("fields", fn fields ->
      Map.filter(fields, fn {key, _value} ->
        key in ~w(manifest_format schema_version platform) or
          key in ~w(
            context.android.exqlite.linkage context.elixir_version context.otp_release
            context.otp_checkout_commit context.otp.requested_tag context.openssl.version
            context.openssl.source_sha256 context.nif.profile
          ) or
          Regex.match?(~r/\Acontext\.target\.\d+\.(abi|api|build_id|erts_version|id)\z/, key) or
          Regex.match?(
            ~r/\Acontext\.nif\.\d+(?:\.(?:arm|arm64|x86_64))?\.(name|provider|tag|checkout_commit)\z/,
            key
          ) or
          (fields["context.nif.profile"] == "turso_ex" and
             Regex.match?(
               ~r/\Acontext\.(?:target\.\d+\.(?:static_library|turso_namespace)\.|nif\.\d+\.(?:asset_archive\.|asset_package\z))/,
               key
             ))
      end)
    end)
  end

  defp distribution_manifest(manifest), do: manifest

  defp verify_shared_cores(entries) do
    Enum.reduce_while([:ios, :android], :ok, fn os, :ok ->
      manifests =
        for {^os, profile, manifest, _} <- entries, profile in ["none", "sqlite"], do: manifest

      case manifests do
        [a, b] ->
          if core(a, os) != [] and core(a, os) == core(b, os),
            do: {:cont, :ok},
            else: {:halt, {:error, {:runtime_cores_are_not_identical, os}}}

        _ ->
          {:cont, :ok}
      end
    end)
  end

  defp core(manifest, os) do
    manifest["artifacts"]
    |> Enum.filter(fn artifact ->
      case os do
        :ios -> String.starts_with?(artifact["path"], "liberlang_core.xcframework/")
        :android -> artifact["role"] in ["liberlang_static", "erts_runtime_archive"]
      end
    end)
    |> Enum.map(&{&1["path"], &1["sha256"]})
    |> Enum.sort()
  end

  defp write_catalog(base_url, output, entries) do
    profiles =
      Enum.reduce(entries, %{}, fn {os, profile, manifest, source}, result ->
        for artifact <- manifest["artifacts"] do
          digest = artifact["sha256"]
          target = blob_path(output, digest)
          unless File.exists?(target), do: File.cp!(Path.join(source, artifact["path"]), target)

          if digest_file(target) != digest,
            do: raise(File.Error, reason: :eio, action: "verify", path: target)
        end

        bytes = manifest_bytes(manifest)
        digest = hash(bytes)
        File.write!(blob_path(output, digest), bytes)

        info = %{"sha256" => digest, "size" => byte_size(bytes)}
        Map.update(result, os, %{profile => info}, &Map.put(&1, profile, info))
      end)

    bytes = :json.encode(%{"format" => 1, "base_url" => base_url, "profiles" => profiles})
    File.write(Path.join(output, ".mobile-runtime-catalog.json"), [bytes, "\n"])
  rescue
    exception in File.Error -> {:error, Exception.message(exception)}
  end

  defp manifest_bytes(%{"fields" => fields, "artifacts" => artifacts}) do
    rows =
      for {entry, index} <- Enum.with_index(artifacts), {key, value} <- entry do
        {"artifact.#{index}.#{key}", value}
      end

    (Enum.to_list(fields) ++ rows)
    |> Enum.sort()
    |> Enum.map_join(fn {key, value} -> "#{key}=#{value}\n" end)
  end

  defp blob_path(root, digest), do: Path.join(root, "sha256-" <> digest)

  defp digest_file(path) do
    path
    |> File.stream!(64 * 1024, [])
    |> Enum.reduce(:crypto.hash_init(:sha256), &:crypto.hash_update(&2, &1))
    |> :crypto.hash_final()
    |> Base.encode16(case: :lower)
  end

  defp hash(bytes), do: Base.encode16(:crypto.hash(:sha256, bytes), case: :lower)
end
