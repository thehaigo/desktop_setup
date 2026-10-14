defmodule DesktopSetup.Devex.DevBundleTest do
  use ExUnit.Case, async: true

  alias DesktopSetup.Devex.DevBundle
  alias DesktopSetup.Test.DevControlFixtures, as: Fixtures

  test "compiles a fixture module into a dev-only verified bundle" do
    module = Fixtures.compile_module(:compiled_fixture)
    output = temp_path()

    assert {:ok, written} = DevBundle.write(output, Fixtures.attrs([module]))
    assert written.manifest["identity"]["environment"] == "dev"
    assert written.manifest["identity"]["target_arch"] == "ios-simulator-arm64"
    assert written.manifest["modules"] |> Enum.map(& &1["name"]) == [module.name]
    assert written.manifest["total_payload_bytes"] == byte_size(module.beam)

    assert {:ok, verified} = DevBundle.verify(output)
    assert verified.manifest["bundle_id"] == written.manifest["bundle_id"]
    assert verified.payloads[module.name] == module.beam

    on_exit(fn -> File.rm_rf(Path.dirname(output)) end)
  end

  test "builds deterministically and does not overwrite different existing content" do
    module = Fixtures.compile_module()
    attrs = Fixtures.attrs([module])
    first = temp_path()
    second = temp_path()

    assert {:ok, first_result} = DevBundle.write(first, attrs)
    assert {:ok, second_result} = DevBundle.write(second, attrs)
    assert first_result.manifest["bundle_id"] == second_result.manifest["bundle_id"]

    assert {:ok, reused} = DevBundle.write(first, attrs)
    assert reused.reused

    different = Fixtures.attrs([module], app_version: "0.2.0")
    assert {:error, :output_exists_with_different_content} = DevBundle.write(first, different)

    on_exit(fn ->
      File.rm_rf(Path.dirname(first))
      File.rm_rf(Path.dirname(second))
    end)
  end

  test "refuses production identity, mismatched target architecture, and modules outside the allowlist" do
    module = Fixtures.compile_module()

    assert {:error, :dev_environment_required} =
             DevBundle.prepare(Fixtures.attrs([module], environment: :prod))

    assert {:error, :invalid_target_arch} =
             DevBundle.prepare(Fixtures.attrs([module], target_arch: "android-arm64-v8a"))

    assert {:error, :module_not_allowlisted_or_invalid} =
             DevBundle.prepare(Fixtures.attrs([module], allowlist: []))
  end

  test "extracts the module identity from compiled code and rejects oversized payloads" do
    module_name = "DesktopDevFixture.OnLoad#{System.unique_integer([:positive, :monotonic])}"
    source = "defmodule #{module_name} do\n @on_load :init\n def init, do: :ok\nend"
    [{module_atom, on_load_beam}] = Code.compile_string(source)
    on_load_module = %{name: DevBundle.normalize_module(module_atom), beam: on_load_beam}

    assert {:ok, on_load_module.name} == DevBundle.module_from_beam(on_load_beam)
    assert {:ok, _prepared} = DevBundle.prepare(Fixtures.attrs([on_load_module]))

    module = Fixtures.compile_module()
    oversized = %{module | beam: :binary.copy(<<0>>, DevBundle.max_module_bytes() + 1)}

    assert {:error, :module_too_large} =
             DevBundle.prepare(Fixtures.attrs([oversized]))
  end

  test "rejects changed, missing, symlinked, and secret-bearing bundle members" do
    module = Fixtures.compile_module()
    output = temp_path()
    assert {:ok, _} = DevBundle.write(output, Fixtures.attrs([module]))
    on_exit(fn -> File.rm_rf(Path.dirname(output)) end)

    payload_path = Path.join(output, DevBundle.module_path(module.name))
    original_payload = File.read!(payload_path)
    File.write!(payload_path, original_payload <> "tamper")
    assert {:error, :module_payload_mismatch} = DevBundle.verify(output)
    File.write!(payload_path, original_payload)

    manifest_path = Path.join(output, "manifest.json")
    manifest = manifest_path |> File.read!() |> :json.decode()
    File.write!(manifest_path, :json.encode(Map.put(manifest, "token", "SENTINEL_SECRET")))
    assert {:error, :invalid_manifest_fields} = DevBundle.verify(output)

    File.write!(manifest_path, :json.encode(manifest))
    File.rm!(payload_path)
    assert {:error, :enoent} = DevBundle.verify(output)

    external_payload = temp_path() <> ".beam"
    File.write!(external_payload, original_payload)
    on_exit(fn -> File.rm_rf(Path.dirname(external_payload)) end)
    File.ln_s!(external_payload, payload_path)
    assert {:error, :unsafe_bundle_path} = DevBundle.verify(output)
    File.rm!(external_payload)

    modules_dir = Path.join(output, "modules")
    external_modules = temp_path() <> ".modules"
    on_exit(fn -> File.rm_rf(Path.dirname(external_modules)) end)
    File.rename!(modules_dir, external_modules)
    File.ln_s!(external_modules, modules_dir)
    assert {:error, :unsafe_bundle_path} = DevBundle.verify(output)
    File.rm_rf!(output)
    File.rm_rf!(external_modules)

    root_link = temp_path() <> ".root-link"
    on_exit(fn -> File.rm_rf(Path.dirname(root_link)) end)
    File.ln_s!(Path.dirname(output), root_link)
    assert {:error, :unsafe_bundle_path} = DevBundle.verify(root_link)
  end

  test "rejects unknown atoms such as a new function name without interning them" do
    module = Fixtures.compile_module()

    new_function_name =
      "DesktopSetupUninternedFixture#{System.unique_integer([:positive, :monotonic])}"

    atom_flood_beam = append_atom_without_interning(module.beam, new_function_name)
    assert {:ok, module.name} == DevBundle.module_from_beam(module.beam)

    assert {:error, :invalid_beam} = DevBundle.module_from_beam(atom_flood_beam)

    assert_raise ArgumentError, fn ->
      :erlang.binary_to_existing_atom(new_function_name, :utf8)
    end

    oversized_atom_table = set_atom_count(module.beam, 4097)
    assert {:error, :invalid_beam} = DevBundle.module_from_beam(oversized_atom_table)
  end

  test "rolls back a partial bundle write when a module entry fails validation" do
    module = Fixtures.compile_module()
    output = temp_path()
    on_exit(fn -> File.rm_rf(Path.dirname(output)) end)
    invalid = %{module | name: "../escape"}

    assert {:error, :module_not_allowlisted_or_invalid} =
             DevBundle.write(output, Fixtures.attrs([invalid], allowlist: [invalid.name]))

    refute File.exists?(output)
    assert [] == Path.wildcard(output <> ".staging-*")
  end

  defp temp_path do
    Path.join(DesktopSetup.Test.TempDir.create!("desktop-dev-bundle-test"), "bundle")
  end

  defp append_atom_without_interning(beam, name) do
    rewrite_beam_chunk(beam, "AtU8", fn <<count::signed-big-32, atoms::binary>> ->
      size = byte_size(name)
      <<count - 1::signed-big-32, atoms::binary, encode_atom_length(size)::binary, name::binary>>
    end)
  end

  defp encode_atom_length(size) when size < 16,
    do: <<size::4, 0::1, 0::3>>

  defp encode_atom_length(size) when size < 2048,
    do: <<div(size, 256)::3, 0::1, 1::1, 0::3, rem(size, 256)>>

  defp set_atom_count(beam, count) do
    rewrite_beam_chunk(beam, "AtU8", fn <<_old_count::signed-big-32, atoms::binary>> ->
      <<-count::signed-big-32, atoms::binary>>
    end)
  end

  defp rewrite_beam_chunk(<<"FOR1", _size::unsigned-big-32, "BEAM", chunks::binary>>, id, rewrite) do
    rewritten_chunks = rewrite_beam_chunks(chunks, id, rewrite)
    body = "BEAM" <> rewritten_chunks
    <<"FOR1", byte_size(body)::unsigned-big-32, body::binary>>
  end

  defp rewrite_beam_chunks(<<>>, _id, _rewrite), do: <<>>

  defp rewrite_beam_chunks(
         <<chunk_id::binary-size(4), size::unsigned-big-32, rest::binary>>,
         id,
         rewrite
       ) do
    padding_size = rem(4 - rem(size, 4), 4)
    <<chunk::binary-size(^size), padding::binary-size(^padding_size), tail::binary>> = rest
    replacement = if chunk_id == id, do: rewrite.(chunk), else: chunk
    padding_size = rem(4 - rem(byte_size(replacement), 4), 4)
    padding = binary_part(padding <> <<0, 0, 0>>, 0, padding_size)

    <<chunk_id::binary, byte_size(replacement)::unsigned-big-32, replacement::binary,
      padding::binary, rewrite_beam_chunks(tail, id, rewrite)::binary>>
  end
end
