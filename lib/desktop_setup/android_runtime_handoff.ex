defmodule DesktopSetup.AndroidRuntimeHandoff do
  @moduledoc """
  Stage a manifest-verified Android runtime as an immutable, app-owned handoff.

  Runtime assets are written beneath `native/android/.desktop-runtime/stages`.
  Existing stages and the checked-in Android template assets are never replaced.
  """

  @format "elixir-desktop-runtime-handoff"
  @profile_marker ".desktop-runtime-profile"
  @turso_android_asset_package "turso_ex_android_arm64"
  @turso_android_asset_archive "deps/turso_ex_android_arm64/priv/native/android/aarch64-linux-android/libturso_ex.a"
  @turso_namespace_algorithm "turso-zstd-symbol-namespace-v1"

  @supported_abis %{
    "arm64-v8a" => %{elf_class: 2, elf_machine: 183, elf_type: 3, target: "arm64", api: "26"},
    "armeabi-v7a" => %{elf_class: 1, elf_machine: 40, elf_type: 3, target: "arm", api: "26"},
    "x86_64" => %{elf_class: 2, elf_machine: 62, elf_type: 3, target: "x86_64", api: "26"}
  }
  @required_erts_bins ~w(erlexec erl_child_setup inet_gethost heart epmd)

  def stage(project_root, manifest_path, source_root, abis)
      when is_binary(project_root) and is_binary(manifest_path) and is_binary(source_root) and
             is_list(abis) and abis != [] do
    with :ok <- validate_abis(abis),
         :ok <- validate_regular_path(manifest_path),
         :ok <- validate_directory_path(source_root),
         {:ok, manifest_contents} <- File.read(manifest_path),
         {:ok, manifest} <- DesktopSetup.RuntimeManifest.parse(manifest_contents),
         :ok <- validate_manifest(manifest, source_root, project_root, abis),
         {:ok, prepared} <- prepare_artifacts(manifest, source_root, project_root, abis),
         {:ok, receipt} <- make_receipt(manifest, manifest_contents, project_root, prepared),
         :ok <- commit_stage(project_root, receipt, manifest_contents, prepared) do
      {:ok, receipt["stage_id"]}
    else
      {:error, _} = error -> error
      _ -> {:error, :invalid_runtime_handoff}
    end
  end

  def stage(_, _, _, _), do: {:error, :invalid_runtime_handoff}

  def preflight(project_root, release_archive \\ nil)

  def preflight(project_root, release_archive) when is_binary(project_root) do
    with :ok <- validate_android_project_root(project_root),
         {:ok, selection} <- read_selection(project_root),
         {:ok, receipt} <- read_receipt(project_root, selection),
         :ok <- validate_abis(Enum.map(receipt_abis(receipt) || [], &elem(&1, 1))),
         :ok <- verify_staged_artifacts(project_root, selection, receipt),
         :ok <- verify_profile(project_root, receipt),
         :ok <- verify_release_archive(release_archive, receipt) do
      {:ok,
       %{
         stage_id: selection,
         abis: receipt_abis(receipt),
         nif_profile: receipt["nif_profile"],
         otp_release: receipt["otp_release"],
         erts_version: receipt["erts_version"],
         elixir_version: receipt["elixir_version"],
         build_ids: receipt_build_ids(receipt)
       }}
    end
  end

  def preflight(_, _), do: {:error, :invalid_project_root}

  def verify_nif_archive(path, abi, expected_sha256 \\ nil)
      when is_binary(path) and is_binary(abi) do
    with {:ok, spec} <- fetch_abi(abi),
         :ok <- verify_archive_hash(path, expected_sha256),
         {:ok, entries} <- archive_entries(path),
         :ok <- validate_zip_names(entries),
         [{"sqlite3_nif.so", bytes}] <- entries,
         :ok <- verify_elf(bytes, spec) do
      :ok
    else
      {:error, _} = error -> error
      _ -> {:error, :invalid_nif_archive}
    end
  end

  defp validate_abis(abis) do
    cond do
      length(abis) != length(Enum.uniq(abis)) -> {:error, :duplicate_abi}
      Enum.any?(abis, &(not Map.has_key?(@supported_abis, &1))) -> {:error, :unsupported_abi}
      true -> :ok
    end
  end

  defp validate_manifest(
         %{"fields" => fields, "artifacts" => artifacts} = manifest,
         source_root,
         project_root,
         abis
       ) do
    marker = Path.join(project_root, @profile_marker)

    with "android" <- fields["platform"],
         :ok <- DesktopSetup.RuntimeManifest.validate_source_artifacts(manifest, source_root),
         {:ok, profile} <- read_app_profile(marker),
         true <- fields["context.nif.profile"] == profile.nif_profile,
         true <- profile.nif_profile != "turso_ex" or abis == ["arm64-v8a"],
         true <- is_binary(fields["context.otp_release"]),
         true <- is_binary(fields["context.elixir_version"]),
         true <- target_records_match?(fields, abis),
         true <- artifact_set_match?(artifacts, abis, profile.nif_profile),
         :ok <-
           validate_artifact_archives(
             fields,
             artifacts,
             source_root,
             project_root,
             abis,
             profile.nif_profile
           ) do
      :ok
    else
      {:error, _} = error -> error
      _ -> {:error, :runtime_manifest_profile_or_target_mismatch}
    end
  end

  defp validate_manifest(_, _, _, _), do: {:error, :invalid_runtime_manifest}

  defp read_app_profile(path) do
    with {:ok, %{type: :regular}} <- File.lstat(path),
         {:ok, contents} <- File.read(path),
         {:ok, fields} <- parse_key_values(contents),
         "1" <- fields["format"],
         true <- map_size(fields) == 3 do
      case {fields["database"], fields["nifs"]} do
        {"none", "none"} ->
          {:ok, %{nif_profile: "none", marker_sha256: sha256(contents)}}

        {"sqlite", "exqlite"} ->
          {:ok, %{nif_profile: "exqlite", marker_sha256: sha256(contents)}}

        {"turso", "turso_ex"} ->
          {:ok, %{nif_profile: "turso_ex", marker_sha256: sha256(contents)}}

        _ ->
          {:error, :invalid_runtime_profile}
      end
    else
      _ -> {:error, :invalid_runtime_profile}
    end
  end

  defp target_records_match?(fields, abis) do
    records =
      0..map_size(fields)
      |> Enum.reduce_while([], fn index, acc ->
        key = "context.target.#{index}.abi"

        case fields[key] do
          nil when index > 0 -> {:halt, acc}
          nil -> {:cont, acc}
          abi -> {:cont, [%{abi: abi, index: index} | acc]}
        end
      end)

    selected_erts_versions =
      Enum.map(abis, fn abi ->
        case Enum.find(records, &(&1.abi == abi)) do
          %{index: index} -> fields["context.target.#{index}.erts_version"]
          nil -> nil
        end
      end)

    length(Enum.uniq(selected_erts_versions)) == 1 and
      Enum.all?(abis, fn abi ->
        case Enum.find(records, &(&1.abi == abi)) do
          %{index: index} ->
            spec = @supported_abis[abi]

            fields["context.target.#{index}.id"] == spec.target and
              fields["context.target.#{index}.api"] == spec.api and
              is_binary(fields["context.target.#{index}.erts_version"]) and
              valid_build_id?(fields["context.target.#{index}.build_id"])

          nil ->
            false
        end
      end)
  end

  defp artifact_set_match?(artifacts, abis, nif_profile) do
    Enum.all?(abis, fn abi ->
      spec = @supported_abis[abi]
      target = spec.target

      expected_roles =
        if nif_profile in ["none", "turso_ex"],
          do: ~w(liberlang_static erts_runtime_archive),
          else: ~w(liberlang_static erts_runtime_archive nif_archive)

      actual_roles =
        artifacts
        |> Enum.filter(&(&1["abi"] == abi and &1["target"] == target))
        |> Enum.map(& &1["role"])
        |> Enum.sort()

      Enum.sort(expected_roles) == actual_roles and
        Enum.all?(expected_roles, &has_artifact?(artifacts, &1, abi, target))
    end)
  end

  defp has_artifact?(artifacts, role, abi, target) do
    Enum.count(artifacts, fn artifact ->
      artifact["role"] == role and artifact["abi"] == abi and artifact["target"] == target
    end) == 1
  end

  defp validate_artifact_archives(fields, artifacts, source_root, project_root, abis, nif_profile) do
    Enum.reduce_while(abis, :ok, fn abi, :ok ->
      target = @supported_abis[abi].target
      target_index = target_index(fields, abi)
      runtime = find_artifact!(artifacts, "erts_runtime_archive", abi, target)
      native = find_artifact!(artifacts, "liberlang_static", abi, target)
      nif = if nif_profile == "exqlite", do: find_artifact!(artifacts, "nif_archive", abi, target)

      with :ok <-
             verify_runtime_archive(
               Path.join(source_root, runtime["path"]),
               abi,
               runtime,
               fields["context.target.#{target_index}.erts_version"]
             ),
           :ok <-
             if(nif_profile == "turso_ex",
               do: verify_turso_static_archive(fields, source_root, project_root, target_index),
               else: :ok
             ),
           :ok <-
             if(nif,
               do:
                 verify_nif_archive(
                   Path.join(source_root, nif["path"]),
                   abi,
                   nif["sha256"]
                 ),
               else: :ok
             ),
           true <- runtime["api"] == @supported_abis[abi].api,
           true <- native["api"] == @supported_abis[abi].api do
        {:cont, :ok}
      else
        {:error, reason} -> {:halt, {:error, reason}}
      end
    end)
  rescue
    _ -> {:error, :invalid_runtime_artifact_set}
  end

  defp verify_turso_static_archive(fields, source_root, project_root, target_index) do
    asset = nif_asset_archive_fields(fields, "turso_ex")
    output = selected_turso_static_input(fields, target_index)
    namespace = turso_namespace_fields(fields, target_index)

    with %{
           provider: "hex_package",
           package: @turso_android_asset_package,
           path: @turso_android_asset_archive,
           sha256: input_sha256,
           size_bytes: input_size
         } <- asset,
         %{path: output_path, sha256: output_sha256, size_bytes: output_size} <- output,
         true <- safe_relative_path?(@turso_android_asset_archive),
         false <- symlink_component?(project_root, @turso_android_asset_archive),
         {:ok, %{type: :regular, size: actual_input_size}} <-
           File.lstat(Path.expand(@turso_android_asset_archive, project_root)),
         true <- Integer.to_string(actual_input_size) == input_size,
         {:ok, input_bytes} <- File.read(Path.expand(@turso_android_asset_archive, project_root)),
         true <- sha256(input_bytes) == input_sha256,
         :ok <- verify_static_nif_archive(input_bytes, @supported_abis["arm64-v8a"]),
         :ok <- verify_static_nif_init_symbol(input_bytes),
         true <- safe_relative_path?(output_path),
         false <- symlink_component?(source_root, output_path),
         {:ok, %{type: :regular, size: actual_output_size}} <-
           File.lstat(Path.expand(output_path, source_root)),
         true <- Integer.to_string(actual_output_size) == output_size,
         {:ok, output_bytes} <- File.read(Path.expand(output_path, source_root)),
         true <- sha256(output_bytes) == output_sha256,
         :ok <- verify_static_nif_archive(output_bytes, @supported_abis["arm64-v8a"]),
         :ok <- verify_static_nif_init_symbol(output_bytes),
         :ok <-
           verify_turso_namespace_metadata(namespace, input_sha256, output_sha256, output_size) do
      :ok
    else
      {:error, _} = error -> error
      _ -> {:error, :turso_static_archive_missing_or_invalid}
    end
  end

  defp turso_namespace_fields(fields, target_index) do
    prefix = "context.target.#{target_index}.turso_namespace."

    keys = ~w(
      algorithm input_sha256 output_sha256 output_size_bytes namespace_symbol_count namespace_object_count
      tool_ar_path tool_ar_sha256 tool_nm_path tool_nm_sha256 tool_objcopy_path tool_objcopy_sha256
    )

    Map.new(keys, fn key -> {key, fields[prefix <> key]} end)
  end

  defp verify_turso_namespace_metadata(namespace, input_sha256, output_sha256, output_size) do
    tool_valid? =
      Enum.all?(["ar", "nm", "objcopy"], fn name ->
        path = namespace["tool_#{name}_path"]
        digest = namespace["tool_#{name}_sha256"]

        is_binary(path) and Path.type(path) == :absolute and String.trim(path) != "" and
          is_binary(digest) and Regex.match?(~r/\A[0-9a-f]{64}\z/, digest)
      end)

    counts_valid? =
      Enum.all?(["namespace_symbol_count", "namespace_object_count"], fn key ->
        case Integer.parse(namespace[key] || "") do
          {count, ""} -> count > 0
          _ -> false
        end
      end)

    cond do
      namespace["algorithm"] != @turso_namespace_algorithm ->
        {:error, :invalid_turso_namespace_transform}

      namespace["input_sha256"] != input_sha256 or
        namespace["output_sha256"] != output_sha256 or
        namespace["output_sha256"] == input_sha256 or
          namespace["output_size_bytes"] != output_size ->
        {:error, :invalid_turso_namespace_transform}

      not tool_valid? or not counts_valid? ->
        {:error, :invalid_turso_namespace_transform}

      true ->
        :ok
    end
  end

  defp verify_static_nif_init_symbol(bytes) when is_binary(bytes) do
    if :binary.match(bytes, "turso_ex_nif_init") == :nomatch do
      {:error, :static_nif_initializer_missing}
    else
      :ok
    end
  end

  defp nif_asset_archive_fields(fields, nif_name) do
    indexes =
      Enum.flat_map(fields, fn {key, value} ->
        if value == nif_name do
          case Regex.run(~r/\Acontext\.nif\.(\d+)\.name\z/, key, capture: :all_but_first) do
            [index] -> [index]
            _ -> []
          end
        else
          []
        end
      end)

    case indexes do
      [index] ->
        %{
          provider: fields["context.nif.#{index}.provider"],
          package: fields["context.nif.#{index}.asset_package"],
          path: fields["context.nif.#{index}.asset_archive.path"],
          sha256: fields["context.nif.#{index}.asset_archive.sha256"],
          size_bytes: fields["context.nif.#{index}.asset_archive.size_bytes"]
        }

      _ ->
        nil
    end
  end

  defp selected_turso_static_input(fields, target_index) do
    prefix = "context.target.#{target_index}.static_library"

    with {count, ""} <- Integer.parse(fields["#{prefix}.count"] || ""),
         true <- count > 0 do
      matches =
        Enum.flat_map(0..(count - 1), fn index ->
          path = fields["#{prefix}.#{index}.path"]
          digest = fields["#{prefix}.#{index}.sha256"]
          size = fields["#{prefix}.#{index}.size_bytes"]

          if is_binary(path) and
               String.ends_with?(
                 path,
                 "turso_ex_precompiled/priv/native/android/aarch64-linux-android/turso_ex.a"
               ) and is_binary(digest) and Regex.match?(~r/\A[0-9a-f]{64}\z/, digest) and
               is_binary(size) and Regex.match?(~r/\A[0-9]+\z/, size) do
            [%{path: path, sha256: digest, size_bytes: size}]
          else
            []
          end
        end)

      case matches do
        [one] -> one
        _ -> nil
      end
    else
      _ -> nil
    end
  end

  defp verify_static_nif_archive("!<arch>\n" <> contents, spec) do
    with {:ok, members} <- parse_static_archive_members(contents, []),
         elf_members when elf_members != [] <-
           Enum.filter(members, &match?(<<127, 69, 76, 70, _::binary>>, &1)),
         true <- Enum.all?(elf_members, &verify_static_elf(&1, spec)) do
      :ok
    else
      {:error, _} = error -> error
      [] -> {:error, :invalid_static_nif_archive}
      false -> {:error, :static_nif_archive_abi_mismatch}
      _ -> {:error, :invalid_static_nif_archive}
    end
  end

  defp verify_static_nif_archive(_, _), do: {:error, :invalid_static_nif_archive}

  defp parse_static_archive_members(<<>>, members), do: {:ok, Enum.reverse(members)}

  defp parse_static_archive_members(
         <<name::binary-size(16), _metadata::binary-size(32), size_field::binary-size(10), "`\n",
           contents::binary>>,
         members
       ) do
    with {size, ""} <- Integer.parse(String.trim(size_field)),
         true <- size >= 0 and size <= byte_size(contents),
         <<member::binary-size(^size), padding::binary>> <- contents,
         padding_size <- rem(size, 2),
         true <- byte_size(padding) >= padding_size,
         <<_padding::binary-size(^padding_size), rest::binary>> <- padding,
         {:ok, payload} <- static_archive_payload(String.trim(name), member),
         {:ok, parsed} <- parse_static_archive_members(rest, [payload | members]) do
      {:ok, parsed}
    else
      _ -> {:error, :invalid_static_nif_archive}
    end
  end

  defp parse_static_archive_members(_, _members), do: {:error, :invalid_static_nif_archive}

  defp static_archive_payload("#1/" <> size_field, member) do
    with {size, ""} <- Integer.parse(size_field),
         true <- size >= 0 and size <= byte_size(member) do
      {:ok, binary_part(member, size, byte_size(member) - size)}
    else
      _ -> {:error, :invalid_static_nif_archive}
    end
  end

  defp static_archive_payload(_name, member), do: {:ok, member}

  defp verify_static_elf(
         <<127, 69, 76, 70, class, encoding, ident_version, _osabi, _abiversion,
           _padding::binary-size(7), 1::little-16, machine::little-16, elf_version::little-32,
           _::binary>> = bytes,
         spec
       ) do
    expected_size = if class == 1, do: 52, else: if(class == 2, do: 64, else: nil)

    not is_nil(expected_size) and byte_size(bytes) >= expected_size and encoding == 1 and
      ident_version == 1 and elf_version == 1 and class == spec.elf_class and
      machine == spec.elf_machine
  end

  defp verify_static_elf(_, _), do: false

  defp verify_runtime_archive(path, abi, artifact, expected_erts) do
    with {:ok, spec} <- fetch_abi(abi),
         :ok <- verify_archive_hash(path, artifact["sha256"]),
         {:ok, entries} <- archive_entries(path),
         :ok <- validate_zip_names(entries),
         {:ok, version} <- erts_version_from_entries(entries),
         true <- version == expected_erts,
         true <- artifact["target"] == spec.target,
         true <- Enum.all?(entries, &runtime_entry_architecture?(&1, spec)),
         true <- required_erts_bins?(entries, version),
         true <- required_otp_nifs?(entries),
         true <- Enum.all?(@required_erts_bins, &required_bin_is_elf?(entries, version, &1, spec)) do
      :ok
    else
      {:error, _} = error -> error
      _ -> {:error, :runtime_archive_abi_or_erts_mismatch}
    end
  end

  defp runtime_entry_architecture?({_name, <<127, 69, 76, 70, _::binary>> = bytes}, spec),
    do: verify_elf(bytes, spec) == :ok

  defp runtime_entry_architecture?({_name, _bytes}, _spec), do: true

  defp required_erts_bins?(entries, version) do
    names = MapSet.new(Enum.map(entries, &elem(&1, 0)))
    Enum.all?(@required_erts_bins, &MapSet.member?(names, "erts-#{version}/bin/#{&1}"))
  end

  defp required_otp_nifs?(entries) do
    names = Enum.map(entries, &elem(&1, 0))

    Enum.any?(names, &Regex.match?(~r{\Alib/crypto-[^/]+/priv/lib/crypto\.so\z}, &1)) and
      Enum.any?(names, &Regex.match?(~r{\Alib/asn1-[^/]+/priv/lib/asn1rt_nif\.so\z}, &1))
  end

  defp required_bin_is_elf?(entries, version, name, spec) do
    case Enum.find(entries, &(elem(&1, 0) == "erts-#{version}/bin/#{name}")) do
      {_path, <<127, 69, 76, 70, _::binary>> = bytes} -> verify_elf(bytes, spec) == :ok
      _ -> false
    end
  end

  defp erts_version_from_entries(entries) do
    versions =
      entries
      |> Enum.map(&elem(&1, 0))
      |> Enum.flat_map(fn name ->
        case Regex.run(~r/\Aerts-([0-9]+\.[0-9]+(?:\.[0-9]+)?)(?:\/|\z)/, name,
               capture: :all_but_first
             ) do
          [version] -> [version]
          _ -> []
        end
      end)
      |> Enum.uniq()

    case versions do
      [version] -> {:ok, version}
      _ -> {:error, :invalid_erts_root}
    end
  end

  defp prepare_artifacts(manifest, source_root, project_root, abis) do
    fields = manifest["fields"]
    artifacts = manifest["artifacts"]

    Enum.reduce_while(abis, {:ok, []}, fn abi, {:ok, acc} ->
      target = @supported_abis[abi].target
      target_index = target_index(fields, abi)
      build_id = fields["context.target.#{target_index}.build_id"]
      expected_build_id = build_id_for(manifest, abi)

      unless build_id == expected_build_id do
        throw({:error, :runtime_build_id_mismatch})
      end

      specs =
        [
          {"liberlang_static", abi, target, "erlang-libs/#{abi}/liberlang.a"},
          {"erts_runtime_archive", abi, target, "assets/desktop-runtime-#{abi}.zip"}
        ] ++
          if(fields["context.nif.profile"] == "exqlite",
            do: [{"nif_archive", abi, target, "assets/desktop-nif-#{abi}-exqlite.zip"}],
            else: []
          )

      results =
        Enum.map(specs, fn {role, artifact_abi, artifact_target, staged_path} ->
          artifact = find_artifact!(artifacts, role, artifact_abi, artifact_target)

          %{
            role: role,
            abi: abi,
            staged_path: staged_path,
            source_path: Path.join(source_root, artifact["path"]),
            source_relative_path: artifact["path"],
            sha256: artifact["sha256"],
            size_bytes: artifact["size_bytes"]
          }
        end)

      {:cont, {:ok, acc ++ [%{abi: abi, build_id: build_id, artifacts: results}]}}
    end)
    |> case do
      {:ok, prepared} ->
        _ = project_root
        {:ok, prepared}

      error ->
        error
    end
  rescue
    _ -> {:error, :invalid_runtime_artifact_set}
  catch
    {:error, reason} -> {:error, reason}
  end

  defp make_receipt(manifest, manifest_contents, project_root, prepared) do
    {:ok, profile} = read_app_profile(Path.join(project_root, @profile_marker))
    fields = manifest["fields"]

    receipt = %{
      "format" => @format,
      "schema_version" => "1",
      "manifest_sha256" => sha256(manifest_contents),
      "profile_marker_sha256" => profile.marker_sha256,
      "nif_profile" => fields["context.nif.profile"],
      "otp_release" => fields["context.otp_release"],
      "elixir_version" => fields["context.elixir_version"],
      "erts_version" =>
        fields["context.target.#{target_index(fields, hd(prepared).abi)}.erts_version"],
      "abi_count" => Integer.to_string(length(prepared))
    }

    receipt = Map.put(receipt, "stage_id", stage_id_for_receipt(receipt, prepared))

    receipt =
      prepared
      |> Enum.with_index()
      |> Enum.reduce(receipt, fn {target, index}, acc ->
        target_index = target_index(fields, target.abi)

        acc
        |> Map.put("abi.#{index}", target.abi)
        |> Map.put("abi.#{index}.build_id", target.build_id)
        |> Map.put(
          "abi.#{index}.erts_version",
          fields["context.target.#{target_index}.erts_version"]
        )
        |> Map.put("abi.#{index}.api", fields["context.target.#{target_index}.api"])
        |> Map.merge(artifact_receipt_fields(target.artifacts, index))
      end)

    {:ok, receipt}
  end

  defp artifact_receipt_fields(artifacts, index) do
    Enum.with_index(artifacts)
    |> Enum.reduce(%{}, fn {artifact, artifact_index}, acc ->
      prefix = "abi.#{index}.artifact.#{artifact_index}"

      acc
      |> Map.put("#{prefix}.role", artifact.role)
      |> Map.put("#{prefix}.path", artifact.staged_path)
      |> Map.put("#{prefix}.sha256", artifact.sha256)
      |> Map.put("#{prefix}.size_bytes", artifact.size_bytes)
    end)
    |> Map.put("abi.#{index}.artifact_count", Integer.to_string(length(artifacts)))
  end

  defp commit_stage(project_root, receipt, manifest_contents, prepared) do
    base = Path.join([project_root, "native", "android", ".desktop-runtime"])
    stages = Path.join(base, "stages")
    stage_id = receipt["stage_id"]
    destination = Path.join(stages, stage_id)

    with :ok <- validate_android_project_root(project_root),
         :ok <- ensure_owned_directory(base),
         :ok <- ensure_owned_directory(stages) do
      case ensure_destination_available(destination, receipt) do
        :ok ->
          with :ok <- stage_new_directory(destination, receipt, manifest_contents, prepared),
               :ok <- write_selection(base, stage_id),
               do: :ok

        :already_staged ->
          write_selection(base, stage_id)

        {:error, _} = error ->
          error
      end
    end
  end

  defp ensure_owned_directory(path) do
    case File.lstat(path) do
      {:ok, %{type: :directory}} ->
        :ok

      {:ok, _} ->
        {:error, :runtime_stage_path_unsafe}

      {:error, :enoent} ->
        case File.mkdir(path) do
          :ok -> :ok
          {:error, reason} -> {:error, {:runtime_stage_directory, reason}}
        end

      {:error, reason} ->
        {:error, {:runtime_stage_directory, reason}}
    end
  end

  defp ensure_destination_available(destination, receipt) do
    case File.lstat(destination) do
      {:error, :enoent} ->
        :ok

      {:ok, %{type: :directory}} ->
        case File.read(Path.join(destination, "receipt.properties")) do
          {:ok, contents} ->
            with {:ok, existing} <- parse_key_values(contents),
                 true <- existing == receipt,
                 :ok <- verify_stage_files(destination, existing),
                 :ok <- verify_staged_manifest(destination, existing),
                 :ok <- verify_staged_payloads(destination, existing) do
              :already_staged
            else
              _ -> {:error, :existing_runtime_stage_modified}
            end

          _ ->
            {:error, :existing_runtime_stage_unowned}
        end

      {:ok, _} ->
        {:error, :runtime_stage_path_unsafe}

      {:error, reason} ->
        {:error, {:runtime_stage_path, reason}}
    end
  end

  defp stage_new_directory(destination, receipt, manifest_contents, prepared) do
    parent = Path.dirname(destination)
    temp = Path.join(parent, ".staging.#{System.unique_integer([:positive, :monotonic])}")

    try do
      with :ok <- File.mkdir(temp),
           :ok <- copy_prepared_artifacts(temp, prepared),
           :ok <- write_text(Path.join(temp, "runtime.manifest"), manifest_contents),
           :ok <- write_text(Path.join(temp, "receipt.properties"), serialize_fields(receipt)),
           :ok <- verify_stage_files(temp, receipt) do
        case File.rename(temp, destination) do
          :ok -> :ok
          {:error, reason} -> {:error, {:runtime_stage_commit, reason}}
        end
      end
    after
      if File.dir?(temp), do: File.rm_rf(temp)
    end
  end

  defp copy_prepared_artifacts(stage_root, prepared) do
    Enum.reduce_while(prepared, :ok, fn target, :ok ->
      Enum.reduce_while(target.artifacts, :ok, fn artifact, :ok ->
        destination = Path.join(stage_root, artifact.staged_path)

        with :ok <- File.mkdir_p(Path.dirname(destination)),
             :ok <- File.cp(artifact.source_path, destination),
             {:ok, %{type: :regular, size: size}} <- File.lstat(destination),
             ^size <- String.to_integer(artifact.size_bytes),
             true <- sha256_file(destination) == artifact.sha256 do
          {:cont, :ok}
        else
          _ -> {:halt, {:error, {:runtime_stage_copy_failed, artifact.staged_path}}}
        end
      end)
      |> case do
        :ok -> {:cont, :ok}
        error -> {:halt, error}
      end
    end)
  end

  defp verify_stage_files(stage_root, receipt) do
    receipt
    |> receipt_artifact_paths()
    |> Enum.reduce_while(:ok, fn {relative, digest, size}, :ok ->
      with true <- safe_relative_path?(relative),
           false <- symlink_component?(stage_root, relative),
           path <- Path.join(stage_root, relative),
           {:ok, %{type: :regular, size: actual_size}} <- File.lstat(path),
           ^actual_size <- String.to_integer(size),
           true <- sha256_file(path) == digest do
        {:cont, :ok}
      else
        _ -> {:halt, {:error, {:staged_artifact_mismatch, relative}}}
      end
    end)
  end

  defp write_selection(base, stage_id) do
    path = Path.join(base, "selection.properties")

    with :ok <- validate_existing_selection(path),
         temp <- path <> ".tmp.#{System.unique_integer([:positive])}",
         :ok <- File.write(temp, "stage_id=#{stage_id}\n", [:binary, :exclusive]),
         :ok <- File.rename(temp, path) do
      :ok
    else
      {:error, _} = error -> error
    end
  end

  defp validate_existing_selection(path) do
    case File.lstat(path) do
      {:error, :enoent} ->
        :ok

      {:ok, %{type: :regular}} ->
        project_root = Path.expand("../../..", Path.dirname(path))

        case verify_selected_stage(project_root) do
          :ok -> :ok
          {:error, reason} -> {:error, {:existing_runtime_selection_invalid, reason}}
        end

      {:ok, _} ->
        {:error, :runtime_selection_path_unsafe}

      {:error, reason} ->
        {:error, {:runtime_selection, reason}}
    end
  end

  defp read_selection(project_root) do
    path =
      Path.join([project_root, "native", "android", ".desktop-runtime", "selection.properties"])

    with {:ok, %{type: :regular}} <- File.lstat(path),
         {:ok, contents} <- File.read(path),
         {:ok, fields} <- parse_key_values(contents),
         id when is_binary(id) <- fields["stage_id"],
         true <- map_size(fields) == 1 and valid_build_id?(id) do
      {:ok, id}
    else
      _ -> {:error, :runtime_selection_missing_or_invalid}
    end
  end

  defp read_receipt(project_root, stage_id) do
    path =
      Path.join([
        project_root,
        "native",
        "android",
        ".desktop-runtime",
        "stages",
        stage_id,
        "receipt.properties"
      ])

    with {:ok, %{type: :regular}} <- File.lstat(path),
         {:ok, contents} <- File.read(path),
         {:ok, receipt} <- parse_key_values(contents),
         true <- receipt["format"] == @format and receipt["schema_version"] == "1",
         true <- receipt["stage_id"] == stage_id do
      {:ok, receipt}
    else
      _ -> {:error, :runtime_receipt_missing_or_invalid}
    end
  end

  defp verify_staged_artifacts(project_root, stage_id, receipt) do
    stage_root =
      Path.join([project_root, "native", "android", ".desktop-runtime", "stages", stage_id])

    relative_stage = "native/android/.desktop-runtime/stages/#{stage_id}"

    with false <- symlink_component?(project_root, relative_stage),
         {:ok, %{type: :directory}} <- File.lstat(stage_root),
         true <- is_list(receipt_abis(receipt)) and receipt_abis(receipt) != [],
         true <- receipt["stage_id"] == stage_id and valid_build_id?(stage_id),
         true <- stage_id_for_receipt(receipt) == stage_id,
         :ok <- verify_staged_manifest(stage_root, receipt),
         :ok <- verify_stage_files(stage_root, receipt),
         :ok <- verify_staged_payloads(stage_root, receipt) do
      :ok
    else
      {:error, _} = error -> error
      _ -> {:error, :runtime_stage_invalid}
    end
  end

  defp validate_android_project_root(project_root) do
    Enum.reduce_while(["native", "native/android"], :ok, fn relative, :ok ->
      path = Path.join(project_root, relative)

      case File.lstat(path) do
        {:ok, %{type: :directory}} ->
          if symlink_component?(project_root, relative),
            do: {:halt, {:error, :runtime_project_path_unsafe}},
            else: {:cont, :ok}

        _ ->
          {:halt, {:error, :runtime_android_project_missing_or_unsafe}}
      end
    end)
  end

  defp validate_regular_path(path) do
    case File.lstat(path) do
      {:ok, %{type: :regular}} -> :ok
      {:ok, _} -> {:error, :unsafe_runtime_manifest_path}
      {:error, reason} -> {:error, {:runtime_manifest_path, reason}}
    end
  end

  defp validate_directory_path(path) do
    case File.lstat(path) do
      {:ok, %{type: :directory}} -> :ok
      {:ok, _} -> {:error, :unsafe_runtime_source_root}
      {:error, reason} -> {:error, {:runtime_source_root, reason}}
    end
  end

  defp verify_selected_stage(project_root) do
    with {:ok, stage_id} <- read_selection(project_root),
         {:ok, receipt} <- read_receipt(project_root, stage_id),
         :ok <- verify_staged_artifacts(project_root, stage_id, receipt) do
      :ok
    end
  end

  defp verify_staged_manifest(stage_root, receipt) do
    path = Path.join(stage_root, "runtime.manifest")

    with {:ok, %{type: :regular}} <- File.lstat(path),
         {:ok, contents} <- File.read(path),
         true <- sha256(contents) == receipt["manifest_sha256"],
         {:ok, manifest} <- DesktopSetup.RuntimeManifest.parse(contents),
         true <- manifest["fields"]["context.nif.profile"] == receipt["nif_profile"],
         true <- manifest["fields"]["context.otp_release"] == receipt["otp_release"],
         true <- manifest["fields"]["context.elixir_version"] == receipt["elixir_version"],
         true <- staged_abi_erts_versions_match?(manifest["fields"], receipt),
         true <- staged_manifest_artifacts_match?(manifest, receipt) do
      :ok
    else
      _ -> {:error, :runtime_manifest_receipt_mismatch}
    end
  end

  defp staged_abi_erts_versions_match?(fields, receipt) do
    versions =
      Enum.map(receipt_abis(receipt) || [], fn {index, abi} ->
        target_index = target_index(fields, abi)
        manifest_version = fields["context.target.#{target_index}.erts_version"]
        receipt_version = receipt["abi.#{index}.erts_version"]

        if is_binary(manifest_version) and manifest_version == receipt_version and
             receipt_version == receipt["erts_version"],
           do: receipt_version,
           else: nil
      end)

    versions != [] and not Enum.any?(versions, &is_nil/1) and length(Enum.uniq(versions)) == 1
  end

  defp staged_manifest_artifacts_match?(manifest, receipt) do
    Enum.all?(receipt_abis(receipt), fn {index, abi} ->
      target = @supported_abis[abi].target
      target_index = target_index(manifest["fields"], abi)
      build_id = manifest["fields"]["context.target.#{target_index}.build_id"]

      expected_roles =
        if receipt["nif_profile"] == "exqlite",
          do: ~w(liberlang_static erts_runtime_archive nif_archive),
          else: ~w(liberlang_static erts_runtime_archive)

      receipt_artifacts = receipt_artifact_paths_for_abi(receipt, index)

      build_id == receipt["abi.#{index}.build_id"] and
        build_id == build_id_for(manifest, abi) and
        Enum.sort(Enum.map(receipt_artifacts, &elem(&1, 0))) == Enum.sort(expected_roles) and
        length(receipt_artifacts) == length(expected_roles) and
        Enum.all?(receipt_artifacts, fn
          {role, path, digest, size} ->
            expected_role_path =
              case role do
                "liberlang_static" -> "erlang-libs/#{abi}/liberlang.a"
                "erts_runtime_archive" -> "assets/desktop-runtime-#{abi}.zip"
                "nif_archive" -> "assets/desktop-nif-#{abi}-exqlite.zip"
                _ -> nil
              end

            artifact =
              Enum.find(manifest["artifacts"], fn candidate ->
                candidate["role"] == role and candidate["abi"] == abi and
                  candidate["target"] == target
              end)

            expected_role_path == path and is_map(artifact) and artifact["sha256"] == digest and
              artifact["size_bytes"] == size
        end)
    end)
  end

  defp verify_staged_payloads(stage_root, receipt) do
    Enum.reduce_while(receipt_abis(receipt), :ok, fn {index, abi}, :ok ->
      runtime_path = Path.join(stage_root, "assets/desktop-runtime-#{abi}.zip")
      nif_path = Path.join(stage_root, "assets/desktop-nif-#{abi}-exqlite.zip")
      spec = @supported_abis[abi]
      expected_erts = receipt["abi.#{index}.erts_version"]

      with {:ok, runtime_entries} <- archive_entries(runtime_path),
           :ok <- validate_zip_names(runtime_entries),
           {:ok, expected_erts} <- verify_runtime_erts_version(runtime_entries, expected_erts),
           true <- Enum.all?(runtime_entries, &runtime_entry_architecture?(&1, spec)),
           true <- required_erts_bins?(runtime_entries, expected_erts),
           true <- required_otp_nifs?(runtime_entries),
           :ok <-
             if(receipt["nif_profile"] == "exqlite",
               do: verify_nif_archive(nif_path, abi, receipt_hash(receipt, index, "nif_archive")),
               else: :ok
             ) do
        {:cont, :ok}
      else
        _ -> {:halt, {:error, :staged_runtime_identity_mismatch}}
      end
    end)
  end

  defp verify_runtime_erts_version(entries, expected) do
    with {:ok, actual} <- erts_version_from_entries(entries),
         true <- actual == expected do
      {:ok, actual}
    else
      _ -> {:error, :staged_erts_mismatch}
    end
  end

  defp verify_profile(project_root, receipt) do
    with {:ok, profile} <- read_app_profile(Path.join(project_root, @profile_marker)),
         true <- profile.marker_sha256 == receipt["profile_marker_sha256"],
         true <- profile.nif_profile == receipt["nif_profile"] do
      :ok
    else
      _ -> {:error, :runtime_profile_mismatch}
    end
  end

  defp verify_release_archive(nil, _receipt), do: :ok

  defp verify_release_archive(path, receipt) when is_binary(path) do
    with {:ok, %{type: :regular}} <- File.lstat(path),
         {:ok, entries} <- archive_entries(path),
         :ok <- validate_zip_names(entries),
         {:ok, start_erl} <- fetch_zip_entry(entries, "releases/start_erl.data"),
         [erts_version | _] <- String.split(String.trim(start_erl)),
         {:ok, identity_contents} <-
           fetch_zip_entry(entries, "desktop-runtime-identity.properties"),
         {:ok, identity} <- parse_key_values(identity_contents),
         true <- erts_version == receipt["erts_version"],
         true <- identity["format"] == "1",
         true <- identity["otp_release"] == receipt["otp_release"],
         true <- identity["erts_version"] == receipt["erts_version"],
         true <- identity["elixir_version"] == receipt["elixir_version"],
         true <- map_size(identity) == 4,
         true <- release_elixir_version?(entries, receipt["elixir_version"]) do
      :ok
    else
      _ -> {:error, :release_runtime_mismatch}
    end
  end

  defp release_elixir_version?(entries, version) do
    Enum.any?(entries, fn {name, _} ->
      String.starts_with?(name, "lib/elixir-#{version}/")
    end)
  end

  defp receipt_abis(receipt) do
    case Integer.parse(receipt["abi_count"] || "") do
      {count, ""} when count > 0 ->
        Enum.map(0..(count - 1), fn index -> {index, receipt["abi.#{index}"]} end)

      _ ->
        nil
    end
  end

  defp receipt_build_ids(receipt) do
    Enum.map(receipt_abis(receipt) || [], fn {index, abi} ->
      {abi, receipt["abi.#{index}.build_id"]}
    end)
    |> Map.new()
  end

  defp receipt_artifact_paths(receipt) do
    Enum.flat_map(receipt_abis(receipt) || [], fn {index, _abi} ->
      with {count, ""} <- Integer.parse(receipt["abi.#{index}.artifact_count"] || ""),
           true <- count > 0 do
        Enum.map(0..(count - 1), fn artifact_index ->
          prefix = "abi.#{index}.artifact.#{artifact_index}"

          {receipt[prefix <> ".path"], receipt[prefix <> ".sha256"],
           receipt[prefix <> ".size_bytes"]}
        end)
      else
        _ -> []
      end
    end)
  end

  defp receipt_hash(receipt, index, role) do
    receipt
    |> receipt_artifact_paths_for_abi(index)
    |> Enum.find_value(fn {artifact_role, _path, digest, _size} ->
      if artifact_role == role, do: digest
    end)
  end

  defp stage_id_for_receipt(receipt, prepared \\ nil) do
    build_ids =
      if prepared do
        Enum.map(prepared, &"#{&1.abi}=#{&1.build_id}")
      else
        Enum.map(receipt_abis(receipt) || [], fn {index, abi} ->
          "#{abi}=#{receipt["abi.#{index}.build_id"]}"
        end)
      end

    [receipt["profile_marker_sha256"] | Enum.sort(build_ids)]
    |> Enum.reject(&is_nil/1)
    |> Enum.join("\n")
    |> sha256()
  end

  defp build_id_for(manifest, abi) do
    fields = manifest["fields"]
    target_index = target_index(fields, abi)
    target = @supported_abis[abi].target
    artifacts = manifest["artifacts"]
    static = find_artifact!(artifacts, "liberlang_static", abi, target)
    runtime = find_artifact!(artifacts, "erts_runtime_archive", abi, target)

    nif =
      if fields["context.nif.profile"] == "exqlite",
        do: find_artifact!(artifacts, "nif_archive", abi, target)

    static_nif_sha =
      if fields["context.nif.profile"] == "turso_ex" do
        case nif_asset_archive_fields(fields, "turso_ex") do
          %{sha256: digest} when is_binary(digest) -> digest
          _ -> "-"
        end
      else
        "-"
      end

    ([
       "android-runtime-build-v2",
       target,
       abi,
       @supported_abis[abi].api,
       fields["context.otp_release"],
       fields["context.target.#{target_index}.erts_version"],
       fields["context.elixir_version"],
       fields["context.nif.profile"],
       fields["context.otp_checkout_commit"],
       static["sha256"],
       runtime["sha256"],
       if(nif, do: nif["sha256"], else: "-"),
       static_nif_sha
     ] ++ turso_namespace_build_identity(fields, target_index))
    |> Enum.join("\n")
    |> sha256()
  end

  defp turso_namespace_build_identity(fields, target_index) do
    if fields["context.nif.profile"] == "turso_ex" do
      namespace = turso_namespace_fields(fields, target_index)

      [
        namespace["algorithm"],
        namespace["input_sha256"],
        namespace["output_sha256"],
        namespace["output_size_bytes"],
        namespace["namespace_symbol_count"],
        namespace["namespace_object_count"],
        namespace["tool_ar_path"],
        namespace["tool_ar_sha256"],
        namespace["tool_nm_path"],
        namespace["tool_nm_sha256"],
        namespace["tool_objcopy_path"],
        namespace["tool_objcopy_sha256"]
      ]
    else
      List.duplicate("-", 12)
    end
  end

  defp receipt_artifact_paths_for_abi(receipt, index) do
    with {count, ""} <- Integer.parse(receipt["abi.#{index}.artifact_count"] || ""),
         true <- count > 0 do
      Enum.map(0..(count - 1), fn artifact_index ->
        prefix = "abi.#{index}.artifact.#{artifact_index}"

        {receipt[prefix <> ".role"], receipt[prefix <> ".path"], receipt[prefix <> ".sha256"],
         receipt[prefix <> ".size_bytes"]}
      end)
    else
      _ -> []
    end
  end

  defp find_artifact!(artifacts, role, abi, target) do
    Enum.find(artifacts, fn artifact ->
      artifact["role"] == role and artifact["abi"] == abi and artifact["target"] == target
    end) || raise ArgumentError, "missing #{role} for #{abi}"
  end

  defp target_index(fields, abi) do
    fields
    |> Enum.find_value(fn
      {"context.target." <> rest, value} ->
        case String.split(rest, ".") do
          [index, "abi"] when value == abi -> String.to_integer(index)
          _ -> nil
        end

      _ ->
        nil
    end)
  end

  defp fetch_abi(abi) do
    case Map.fetch(@supported_abis, abi) do
      {:ok, spec} -> {:ok, spec}
      :error -> {:error, :unsupported_abi}
    end
  end

  defp archive_entries(path) do
    with {:ok, table} <- :zip.table(String.to_charlist(path)),
         names <- table |> Enum.map(&zip_entry_name/1) |> Enum.reject(&is_nil/1),
         :ok <- validate_zip_names(Enum.map(names, &{&1, <<>>})),
         {:ok, entries} <- :zip.extract(String.to_charlist(path), [:memory]) do
      {:ok, Enum.map(entries, fn {name, bytes} -> {List.to_string(name), bytes} end)}
    else
      {:error, _} = error -> error
      _ -> {:error, :invalid_zip}
    end
  rescue
    _ -> {:error, :invalid_zip}
  end

  defp zip_entry_name({:zip_file, name, _info, _comment, _offset, _size}),
    do: List.to_string(name)

  defp zip_entry_name(_), do: nil

  defp validate_zip_names(entries) do
    names = Enum.map(entries, &elem(&1, 0))

    cond do
      length(names) != length(Enum.uniq(names)) -> {:error, :duplicate_zip_entry}
      Enum.any?(names, &(not safe_zip_name?(&1))) -> {:error, :unsafe_zip_entry}
      true -> :ok
    end
  end

  defp safe_zip_name?(name) do
    parts = String.split(name, "/", trim: false)

    name != "" and not String.starts_with?(name, "/") and
      not String.contains?(name, ["\\", ":", <<0>>]) and
      not Enum.any?(parts, &(&1 in ["..", "."])) and
      not String.contains?(name, "//")
  end

  defp safe_relative_path?(path) when is_binary(path) do
    path != "" and Path.type(path) == :relative and
      not String.contains?(path, ["\\", ":", <<0>>]) and
      not Enum.any?(String.split(path, "/"), &(&1 in ["..", ".", ""]))
  end

  defp safe_relative_path?(_), do: false

  defp verify_elf(
         <<127, 69, 76, 70, class, encoding, ident_version, _osabi, _abiversion,
           _pad::binary-size(7), type::little-16, machine::little-16, elf_version::little-32,
           _::binary>> = bytes,
         spec
       ) do
    expected_header_size = if class == 1, do: 52, else: if(class == 2, do: 64, else: nil)

    cond do
      encoding != 1 ->
        {:error, :elf_endianness_mismatch}

      ident_version != 1 or elf_version != 1 ->
        {:error, :invalid_elf}

      is_nil(expected_header_size) or byte_size(bytes) < expected_header_size ->
        {:error, :invalid_elf}

      class != spec.elf_class or machine != spec.elf_machine ->
        {:error, :elf_abi_mismatch}

      type != spec.elf_type ->
        {:error, :elf_type_mismatch}

      true ->
        :ok
    end
  end

  defp verify_elf(_, _spec), do: {:error, :invalid_elf}

  defp verify_archive_hash(_path, nil), do: :ok

  defp verify_archive_hash(path, expected),
    do: if(sha256_file(path) == expected, do: :ok, else: {:error, :artifact_hash_mismatch})

  defp fetch_zip_entry(entries, name) do
    case Enum.filter(entries, &(elem(&1, 0) == name)) do
      [{^name, contents}] -> {:ok, contents}
      _ -> {:error, :release_metadata_missing}
    end
  end

  defp parse_key_values(contents) do
    contents
    |> String.split("\n", trim: true)
    |> Enum.reduce_while({:ok, %{}}, fn line, {:ok, acc} ->
      case String.split(String.trim_trailing(line, "\r"), "=", parts: 2) do
        [key, value] when key != "" and value != "" ->
          if Map.has_key?(acc, key) or String.contains?(value, ["\r", <<0>>]) do
            {:halt, {:error, :invalid_key_value}}
          else
            {:cont, {:ok, Map.put(acc, key, value)}}
          end

        _ ->
          {:halt, {:error, :invalid_key_value}}
      end
    end)
  end

  defp serialize_fields(fields) do
    fields
    |> Enum.sort_by(&elem(&1, 0))
    |> Enum.map_join("\n", fn {key, value} -> "#{key}=#{value}" end)
    |> Kernel.<>("\n")
  end

  defp write_text(path, content), do: File.write(path, content, [:binary, :exclusive])

  defp sha256_file(path), do: path |> File.read!() |> sha256()
  defp sha256(binary), do: :crypto.hash(:sha256, binary) |> Base.encode16(case: :lower)
  defp valid_build_id?(value), do: is_binary(value) and Regex.match?(~r/\A[0-9a-f]{64}\z/, value)

  defp symlink_component?(root, relative) do
    relative
    |> String.split("/")
    |> Enum.reduce_while(root, fn part, current ->
      case File.lstat(Path.join(current, part)) do
        {:ok, %{type: :symlink}} -> {:halt, true}
        {:ok, _} -> {:cont, Path.join(current, part)}
        {:error, _} -> {:halt, false}
      end
    end)
    |> Kernel.==(true)
  end
end
