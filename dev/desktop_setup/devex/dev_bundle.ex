defmodule DesktopSetup.Devex.DevBundle do
  @moduledoc """
  Creates and verifies a development-only bundle of explicitly allowlisted BEAM modules.

  Bundles live outside release and native resource directories. This module does
  not load code or communicate with a target.
  """

  @format "elixir-desktop-dev-bundle"
  @schema_version 1
  @max_module_bytes 4 * 1024 * 1024
  @max_encoded_module_bytes 4 * div(@max_module_bytes + 2, 3)
  @max_bundle_bytes 16 * 1024 * 1024
  @app_id ~r/\A[A-Za-z0-9-]+(?:\.[A-Za-z0-9-]+)+\z/
  @module_name ~r/\A[A-Z][A-Za-z0-9_]*(?:\.[A-Z][A-Za-z0-9_]*)*\z/
  @manifest_keys ~w(format schema_version bundle_id identity modules total_payload_bytes)
  @identity_keys ~w(environment app_id os target_arch app app_version source_revision mix_exs_sha256 mix_lock_sha256 elixir_version otp_release erts_version)
  @module_keys ~w(name path sha256 size_bytes)

  def max_module_bytes, do: @max_module_bytes
  def max_encoded_module_bytes, do: @max_encoded_module_bytes
  def max_bundle_bytes, do: @max_bundle_bytes

  def prepare(attrs) when is_map(attrs) do
    with :ok <- validate_identity(attrs),
         {:ok, modules} <- validate_modules(attrs) do
      identity = %{
        "environment" => "dev",
        "app_id" => attrs.app_id,
        "os" => to_string(attrs.os),
        "target_arch" => attrs.target_arch,
        "app" => attrs.app |> to_string(),
        "app_version" => attrs.app_version,
        "source_revision" => attrs.source_revision,
        "mix_exs_sha256" => attrs.mix_exs_sha256,
        "mix_lock_sha256" => attrs.mix_lock_sha256 || "missing",
        "elixir_version" => attrs.elixir_version,
        "otp_release" => attrs.otp_release,
        "erts_version" => attrs.erts_version
      }

      module_manifest =
        Enum.map(modules, fn module ->
          %{
            "name" => module.name,
            "path" => module_path(module.name),
            "sha256" => module.sha256,
            "size_bytes" => module.size_bytes
          }
        end)

      bundle_id = bundle_id(identity, module_manifest)

      {:ok,
       %{
         manifest: %{
           "format" => @format,
           "schema_version" => @schema_version,
           "bundle_id" => bundle_id,
           "identity" => identity,
           "modules" => module_manifest,
           "total_payload_bytes" => Enum.sum(Enum.map(modules, & &1.size_bytes))
         },
         payloads: Map.new(modules, &{module_path(&1.name), &1.beam})
       }}
    end
  rescue
    _ -> {:error, :invalid_bundle_input}
  end

  def prepare(_), do: {:error, :invalid_bundle_input}

  def write(output_path, attrs) when is_binary(output_path) do
    with {:ok, prepared} <- prepare(attrs),
         :ok <- verify_existing_or_absent(output_path, prepared.manifest["bundle_id"]) do
      if File.dir?(output_path) do
        {:ok, %{path: Path.expand(output_path), manifest: prepared.manifest, reused: true}}
      else
        write_new(output_path, prepared)
      end
    end
  end

  def write(_, _), do: {:error, :invalid_output_path}

  def verify(path) when is_binary(path) do
    path = Path.expand(path)

    with :ok <- safe_bundle_root(path),
         {:ok, manifest_contents} <- read_regular(path, "manifest.json", 1_048_576),
         manifest when is_map(manifest) <- :json.decode(manifest_contents),
         :ok <- validate_manifest(manifest),
         {:ok, payloads} <- verify_payloads(path, manifest) do
      {:ok, %{path: path, manifest: manifest, payloads: payloads}}
    else
      {:error, _} = error -> error
      _ -> {:error, :invalid_manifest}
    end
  rescue
    _ -> {:error, :invalid_bundle}
  end

  def verify(_), do: {:error, :invalid_bundle}

  def module_from_beam(beam) when is_binary(beam) do
    with <<"FOR1", declared_size::unsigned-big-32, "BEAM", chunks::binary>> <- beam,
         true <- declared_size == byte_size(beam) - 8,
         {:ok, %{module_name: module_name}} <- parse_beam_chunks(chunks) do
      {:ok, normalize_module(module_name)}
    else
      _ -> {:error, :invalid_beam}
    end
  rescue
    _ -> {:error, :invalid_beam}
  catch
    _, _ -> {:error, :invalid_beam}
  end

  def module_from_beam(_), do: {:error, :invalid_beam}

  def normalize_module(module) when is_atom(module) do
    module
    |> Atom.to_string()
    |> normalize_module()
  end

  def normalize_module("Elixir." <> name), do: name
  def normalize_module(name) when is_binary(name), do: name

  def module_path(name) when is_binary(name), do: "modules/" <> name <> ".beam"

  defp validate_identity(attrs) do
    required = [
      :app_id,
      :target_arch,
      :app_version,
      :source_revision,
      :mix_exs_sha256,
      :elixir_version,
      :otp_release,
      :erts_version
    ]

    cond do
      attrs[:environment] != :dev ->
        {:error, :dev_environment_required}

      not is_binary(attrs[:app_id]) or not Regex.match?(@app_id, attrs.app_id) ->
        {:error, :invalid_app_id}

      attrs[:os] not in [:ios, :android, "ios", "android"] ->
        {:error, :invalid_target_os}

      not valid_target_arch?(attrs[:os], attrs[:target_arch]) ->
        {:error, :invalid_target_arch}

      not is_atom(attrs[:app]) ->
        {:error, :invalid_app}

      Enum.any?(required, &(not is_binary(Map.get(attrs, &1)))) ->
        {:error, :incomplete_identity}

      Enum.any?(required, &(String.length(Map.fetch!(attrs, &1)) > 256)) ->
        {:error, :identity_field_too_long}

      not valid_digest?(attrs.mix_exs_sha256) or not valid_optional_digest?(attrs.mix_lock_sha256) ->
        {:error, :invalid_project_digest}

      true ->
        :ok
    end
  rescue
    _ -> {:error, :incomplete_identity}
  end

  defp validate_modules(attrs) do
    modules = attrs[:modules]
    allowlist = attrs[:allowlist]

    cond do
      not is_list(modules) or modules == [] ->
        {:error, :no_modules}

      not is_list(allowlist) ->
        {:error, :missing_allowlist}

      length(modules) > 64 ->
        {:error, :too_many_modules}

      true ->
        Enum.reduce_while(modules, {:ok, []}, fn item, {:ok, acc} ->
          case validate_module(item, allowlist) do
            {:ok, module} -> {:cont, {:ok, [module | acc]}}
            {:error, reason} -> {:halt, {:error, reason}}
          end
        end)
        |> case do
          {:ok, validated} ->
            validated = Enum.sort_by(validated, & &1.name)
            total = Enum.sum(Enum.map(validated, & &1.size_bytes))

            cond do
              length(Enum.uniq_by(validated, & &1.name)) != length(validated) ->
                {:error, :duplicate_module}

              total > @max_bundle_bytes ->
                {:error, :bundle_too_large}

              true ->
                {:ok, validated}
            end

          error ->
            error
        end
    end
  end

  defp validate_module(%{name: name, beam: beam}, allowlist)
       when is_binary(name) and is_binary(beam) do
    size = byte_size(beam)

    with true <- Regex.match?(@module_name, name),
         true <- name in allowlist,
         true <- size > 0 and size <= @max_module_bytes,
         {:ok, ^name} <- module_from_beam(beam) do
      {:ok, %{name: name, beam: beam, size_bytes: size, sha256: sha256(beam)}}
    else
      false when size > @max_module_bytes -> {:error, :module_too_large}
      false -> {:error, :module_not_allowlisted_or_invalid}
      {:error, reason} -> {:error, reason}
      _ -> {:error, :module_identity_mismatch}
    end
  end

  defp validate_module(_, _), do: {:error, :invalid_module_entry}

  defp validate_manifest(manifest) do
    identity = manifest["identity"]
    modules = manifest["modules"]

    cond do
      Map.keys(manifest) |> Enum.sort() != Enum.sort(@manifest_keys) ->
        {:error, :invalid_manifest_fields}

      manifest["format"] != @format ->
        {:error, :unsupported_bundle_format}

      manifest["schema_version"] != @schema_version ->
        {:error, :unsupported_bundle_version}

      not is_binary(manifest["bundle_id"]) or not valid_digest?(manifest["bundle_id"]) ->
        {:error, :invalid_bundle_id}

      not is_map(identity) or Map.keys(identity) |> Enum.sort() != Enum.sort(@identity_keys) ->
        {:error, :invalid_identity_fields}

      identity["environment"] != "dev" ->
        {:error, :not_a_dev_bundle}

      identity["os"] not in ["ios", "android"] ->
        {:error, :invalid_target_os}

      not valid_target_arch?(identity["os"], identity["target_arch"]) ->
        {:error, :invalid_target_arch}

      not valid_manifest_identity?(identity) ->
        {:error, :invalid_identity}

      not is_list(modules) or modules == [] or length(modules) > 64 ->
        {:error, :invalid_module_list}

      Enum.any?(modules, &(not valid_manifest_module?(&1))) ->
        {:error, :invalid_module_entry}

      Enum.sum(Enum.map(modules, & &1["size_bytes"])) != manifest["total_payload_bytes"] ->
        {:error, :invalid_total_size}

      manifest["total_payload_bytes"] > @max_bundle_bytes ->
        {:error, :bundle_too_large}

      bundle_id(identity, modules) != manifest["bundle_id"] ->
        {:error, :bundle_id_mismatch}

      true ->
        :ok
    end
  end

  defp valid_manifest_module?(module) when is_map(module) do
    name = module["name"]

    Map.keys(module) |> Enum.sort() == Enum.sort(@module_keys) and
      is_binary(name) and Regex.match?(@module_name, name) and
      module["path"] == module_path(name) and valid_digest?(module["sha256"]) and
      is_integer(module["size_bytes"]) and module["size_bytes"] > 0 and
      module["size_bytes"] <= @max_module_bytes
  end

  defp valid_manifest_module?(_), do: false

  defp valid_manifest_identity?(identity) do
    is_binary(identity["app_id"]) and Regex.match?(@app_id, identity["app_id"]) and
      is_binary(identity["app"]) and byte_size(identity["app"]) <= 256 and
      is_binary(identity["app_version"]) and byte_size(identity["app_version"]) <= 256 and
      is_binary(identity["source_revision"]) and byte_size(identity["source_revision"]) <= 256 and
      valid_digest?(identity["mix_exs_sha256"]) and
      (identity["mix_lock_sha256"] == "missing" or valid_digest?(identity["mix_lock_sha256"])) and
      Enum.all?(~w(elixir_version otp_release erts_version), fn key ->
        is_binary(identity[key]) and byte_size(identity[key]) <= 256
      end)
  end

  defp verify_payloads(root, manifest) do
    Enum.reduce_while(manifest["modules"], {:ok, %{}}, fn module, {:ok, payloads} ->
      expected_name = module["name"]
      expected_digest = module["sha256"]
      expected_size = module["size_bytes"]

      case read_regular(root, module["path"], @max_module_bytes) do
        {:ok, beam} when byte_size(beam) == expected_size ->
          case {sha256(beam), module_from_beam(beam)} do
            {^expected_digest, {:ok, ^expected_name}} ->
              {:cont, {:ok, Map.put(payloads, expected_name, beam)}}

            _ ->
              {:halt, {:error, :module_payload_mismatch}}
          end

        {:ok, _} ->
          {:halt, {:error, :module_payload_mismatch}}

        error ->
          {:halt, error}
      end
    end)
  end

  defp write_new(output_path, prepared) do
    output_path = Path.expand(output_path)
    parent = Path.dirname(output_path)

    with :ok <- File.mkdir_p(parent),
         {:ok, stage} <- create_stage(output_path, 0) do
      write_stage(stage, output_path, parent, prepared)
    end
  end

  defp create_stage(_output_path, attempts) when attempts >= 100,
    do: {:error, :staging_path_exhausted}

  defp create_stage(output_path, attempts) do
    stage = output_path <> ".staging-#{System.unique_integer([:positive])}"

    case File.mkdir(stage) do
      :ok ->
        {:ok, stage}

      {:error, :eexist} ->
        create_stage(output_path, attempts + 1)

      {:error, reason} ->
        {:error, reason}
    end
  end

  defp write_stage(stage, output_path, parent, prepared) do
    with :ok <- File.mkdir_p(parent),
         :ok <- File.mkdir_p(Path.join(stage, "modules")),
         :ok <- write_payloads(stage, prepared.payloads),
         :ok <- write_manifest(stage, prepared.manifest),
         :ok <- File.rename(stage, output_path) do
      {:ok, %{path: output_path, manifest: prepared.manifest, reused: false}}
    else
      {:error, reason} ->
        File.rm_rf(stage)
        {:error, {:write_failed, reason}}
    end
  rescue
    error ->
      File.rm_rf(stage)
      {:error, {:write_failed, Exception.message(error)}}
  end

  defp write_payloads(stage, payloads) do
    Enum.reduce_while(payloads, :ok, fn {relative_path, beam}, :ok ->
      path = Path.join(stage, relative_path)

      case File.write(path, beam, [:binary, :exclusive]) do
        :ok -> {:cont, :ok}
        error -> {:halt, error}
      end
    end)
  end

  defp write_manifest(stage, manifest) do
    contents = manifest |> :json.encode() |> IO.iodata_to_binary()
    File.write(Path.join(stage, "manifest.json"), contents, [:binary, :exclusive])
  end

  defp verify_existing_or_absent(path, expected_id) do
    case File.lstat(path) do
      {:error, :enoent} ->
        :ok

      {:ok, %{type: :directory}} ->
        case verify(path) do
          {:ok, %{manifest: %{"bundle_id" => ^expected_id}}} -> :ok
          _ -> {:error, :output_exists_with_different_content}
        end

      {:ok, _} ->
        {:error, :unsafe_output_path}

      {:error, reason} ->
        {:error, {:output_path_error, reason}}
    end
  end

  defp safe_bundle_root(path) do
    case File.lstat(path) do
      {:ok, %{type: :directory}} ->
        :ok

      {:ok, _} ->
        {:error, :unsafe_bundle_path}

      {:error, reason} ->
        {:error, reason}
    end
  end

  defp read_regular(root, relative_path, max_bytes) do
    with {:ok, path, before} <- lstat_bundle_member(root, relative_path, max_bytes),
         {:ok, io} <- File.open(path, [:read, :binary, :raw]) do
      try do
        with {:ok, opened} <- fd_file_identity(io),
             true <- same_file?(before, opened),
             {:ok, contents} <- read_bounded(io, max_bytes, [], 0),
             {:ok, after_read} <- fd_file_identity(io),
             true <- same_file?(before, after_read),
             true <- byte_size(contents) == before.size do
          {:ok, contents}
        else
          false -> {:error, :unsafe_bundle_path}
          {:error, _} = error -> error
          _ -> {:error, :unsafe_bundle_path}
        end
      after
        File.close(io)
      end
    else
      {:error, _} = error -> error
      _ -> {:error, :unsafe_bundle_path}
    end
  rescue
    _ -> {:error, :unsafe_bundle_path}
  end

  defp lstat_bundle_member(root, relative_path, max_bytes) do
    root = Path.expand(root)
    parts = Path.split(relative_path)

    with {:ok, %{type: :directory}} <- File.lstat(root),
         true <- relative_bundle_path?(relative_path, parts),
         {:ok, path, stat} <- walk_bundle_components(root, parts, max_bytes) do
      {:ok, path, stat}
    else
      false -> {:error, :unsafe_bundle_path}
      {:ok, _} -> {:error, :unsafe_bundle_path}
      {:error, _} = error -> error
      _ -> {:error, :unsafe_bundle_path}
    end
  end

  defp relative_bundle_path?(path, parts) do
    path != "" and Path.type(path) != :absolute and parts != [] and
      Enum.all?(parts, &(&1 not in ["", ".", ".."]))
  end

  defp walk_bundle_components(root, [component | rest], max_bytes) do
    path = Path.join(root, component)

    case {rest, path_file_identity(path)} do
      {[_ | _], {:ok, %{type: :directory}}} ->
        walk_bundle_components(path, rest, max_bytes)

      {[_ | _], {:ok, _}} ->
        {:error, :unsafe_bundle_path}

      {[], {:ok, %{type: :regular, size: size} = stat}} when size <= max_bytes ->
        {:ok, path, stat}

      {[], {:ok, %{type: :regular}}} ->
        {:error, :file_too_large}

      {[], {:ok, _}} ->
        {:error, :unsafe_bundle_path}

      {_, {:error, reason}} ->
        {:error, reason}
    end
  end

  defp fd_file_identity(io) do
    case :file.read_file_info(io) do
      {:ok, info} ->
        {:ok, file_identity(info)}

      {:error, reason} ->
        {:error, reason}
    end
  end

  defp path_file_identity(path) do
    case :file.read_link_info(path) do
      {:ok, info} -> {:ok, file_identity(info)}
      {:error, reason} -> {:error, reason}
    end
  end

  defp file_identity(
         {:file_info, size, type, _access, _atime, mtime, ctime, _mode, _links, major_device,
          minor_device, inode, _uid, _gid}
       ) do
    %{
      size: size,
      type: type,
      mtime: mtime,
      ctime: ctime,
      major_device: major_device,
      minor_device: minor_device,
      inode: inode
    }
  end

  defp same_file?(path_stat, fd_stat) do
    path_stat.type == :regular and fd_stat.type == :regular and
      path_stat.size == fd_stat.size and path_stat.inode == fd_stat.inode and
      path_stat.major_device == fd_stat.major_device and
      path_stat.minor_device == fd_stat.minor_device and path_stat.mtime == fd_stat.mtime and
      path_stat.ctime == fd_stat.ctime
  end

  defp read_bounded(io, max_bytes, chunks, total) do
    case :file.read(io, min(64 * 1024, max_bytes - total + 1)) do
      {:ok, chunk} when total + byte_size(chunk) <= max_bytes ->
        read_bounded(io, max_bytes, [chunk | chunks], total + byte_size(chunk))

      {:ok, _chunk} ->
        {:error, :file_too_large}

      :eof ->
        {:ok, chunks |> Enum.reverse() |> IO.iodata_to_binary()}

      {:error, reason} ->
        {:error, reason}
    end
  end

  defp parse_beam_chunks(chunks) do
    parse_beam_chunks(chunks, %{module_name: nil, atom_chunk?: false, code_chunk?: false})
  end

  defp parse_beam_chunks(<<>>, %{module_name: name, atom_chunk?: true, code_chunk?: true})
       when is_binary(name),
       do: {:ok, %{module_name: name}}

  defp parse_beam_chunks(<<>>, _state), do: {:error, :invalid_beam}

  defp parse_beam_chunks(<<chunk_id::binary-size(4), size::unsigned-big-32, rest::binary>>, state) do
    padding_size = rem(4 - rem(size, 4), 4)

    if byte_size(rest) < size + padding_size do
      {:error, :invalid_beam}
    else
      <<chunk::binary-size(^size), _padding::binary-size(^padding_size), tail::binary>> = rest
      consume_beam_chunk(chunk_id, chunk, tail, state)
    end
  end

  defp parse_beam_chunks(_, _state), do: {:error, :invalid_beam}

  defp consume_beam_chunk(id, chunk, tail, %{atom_chunk?: false} = state)
       when id in ["AtU8", "Atom"] do
    encoding = if id == "AtU8", do: :utf8, else: :latin1

    with {:ok, module_name} <- parse_atom_table(chunk, encoding) do
      parse_beam_chunks(tail, %{state | module_name: module_name, atom_chunk?: true})
    end
  end

  defp consume_beam_chunk(id, _chunk, _tail, %{atom_chunk?: true}) when id in ["AtU8", "Atom"],
    do: {:error, :invalid_beam}

  defp consume_beam_chunk(
         "Code",
         <<_::binary-size(1), _::binary>>,
         tail,
         %{code_chunk?: false} = state
       ),
       do: parse_beam_chunks(tail, %{state | code_chunk?: true})

  defp consume_beam_chunk("Code", _chunk, _tail, _state), do: {:error, :invalid_beam}

  defp consume_beam_chunk(_id, _chunk, tail, state), do: parse_beam_chunks(tail, state)

  defp parse_atom_table(<<raw_count::signed-big-32, atoms::binary>>, encoding) do
    count = abs(raw_count)

    valid_count_sign? =
      (encoding == :utf8 and raw_count != 0) or (encoding == :latin1 and raw_count > 0)

    length_encoding = if encoding == :utf8 and raw_count < 0, do: :long, else: :u8

    if valid_count_sign? and count > 0 and count <= 4096,
      do: parse_atom_entries(atoms, count, encoding, length_encoding, nil),
      else: {:error, :invalid_beam}
  end

  defp parse_atom_table(_, _encoding), do: {:error, :invalid_beam}

  defp parse_atom_entries(<<>>, 0, _encoding, _length_encoding, first), do: {:ok, first}

  defp parse_atom_entries(
         <<size::unsigned-8, name::binary-size(size), tail::binary>>,
         count,
         encoding,
         :u8,
         first
       )
       when size > 0 do
    valid_name? = encoding == :latin1 or String.valid?(name)

    with true <- valid_name?,
         true <- existing_atom?(name, encoding) do
      first = if is_nil(first), do: name, else: first
      parse_atom_entries(tail, count - 1, encoding, :u8, first)
    else
      _ -> {:error, :invalid_beam}
    end
  end

  defp parse_atom_entries(<<first, rest::binary>>, count, encoding, :long, first_name) do
    with {:ok, size, rest} <- decode_atom_length(<<first>>, rest),
         true <- size > 0 and size <= 1020 and byte_size(rest) >= size do
      <<name::binary-size(^size), tail::binary>> = rest
      valid_name? = encoding == :latin1 or String.valid?(name)

      with true <- valid_name?,
           true <- existing_atom?(name, encoding) do
        first_name = if is_nil(first_name), do: name, else: first_name
        parse_atom_entries(tail, count - 1, encoding, :long, first_name)
      else
        _ -> {:error, :invalid_beam}
      end
    else
      _ -> {:error, :invalid_beam}
    end
  end

  defp parse_atom_entries(_, _count, _encoding, _length_encoding, _first),
    do: {:error, :invalid_beam}

  defp existing_atom?(name, encoding) do
    _atom = :erlang.binary_to_existing_atom(name, encoding)
    true
  rescue
    ArgumentError -> false
  end

  defp decode_atom_length(<<size::4, 0::1, 0::3>>, rest), do: {:ok, size, rest}

  defp decode_atom_length(<<high::3, 0::1, 1::1, 0::3>>, <<low, rest::binary>>),
    do: {:ok, high * 256 + low, rest}

  defp decode_atom_length(_, _), do: {:error, :invalid_beam}

  defp bundle_id(identity, modules) do
    canonical =
      {identity |> Enum.sort(), Enum.map(modules, &Enum.sort(Map.to_list(&1)))}

    canonical
    |> :erlang.term_to_binary([:deterministic])
    |> sha256()
  end

  defp sha256(data), do: :crypto.hash(:sha256, data) |> Base.encode16(case: :lower)
  defp valid_digest?(value), do: is_binary(value) and Regex.match?(~r/\A[0-9a-f]{64}\z/, value)
  defp valid_optional_digest?(nil), do: true
  defp valid_optional_digest?(value), do: valid_digest?(value)

  defp valid_target_arch?(os, arch) when os in [:ios, "ios"],
    do: arch in ["ios-simulator-arm64", "ios-simulator-x86_64", "ios-device-arm64"]

  defp valid_target_arch?(os, arch) when os in [:android, "android"],
    do: arch in ["android-arm64-v8a", "android-armeabi-v7a", "android-x86_64"]

  defp valid_target_arch?(_, _), do: false
end
