defmodule MobileSetup.AndroidRuntimeHandoffTest do
  use ExUnit.Case, async: true

  alias MobileSetup.AndroidRuntimeHandoff

  @abi "arm64-v8a"
  @erts "16.2"
  @elixir "1.19.5"

  test "stages one explicit ABI with a package-bound receipt and checks the release identity" do
    fixture = fixture!(:sqlite)
    on_exit(fn -> File.rm_rf!(fixture.root) end)

    assert {:ok, stage_id} = stage(fixture)

    assert {:ok, report} =
             AndroidRuntimeHandoff.preflight(fixture.root, fixture.release_archive)

    assert report.stage_id == stage_id
    assert report.abis == [{0, @abi}]
    assert report.nif_profile == "exqlite"
    assert report.otp_release == "28"
    assert report.erts_version == @erts
    assert report.elixir_version == @elixir
    assert report.build_ids[@abi] == fixture.build_id

    stage_root = stage_dir(fixture.root, stage_id)
    assert File.regular?(Path.join(stage_root, "receipt.properties"))
    assert File.regular?(Path.join(stage_root, "runtime.manifest"))
    refute File.regular?(Path.join(stage_root, "erlang-libs/x86_64/liberlang.a"))
    assert File.read!(fixture.legacy_asset) == "user-owned legacy NIF asset"
  end

  test "stages a four-part patched ERTS and matches the complete release version" do
    fixture = fixture!(:sqlite, nil, "16.4.0.8")
    on_exit(fn -> File.rm_rf!(fixture.root) end)

    assert {:ok, _stage_id} = stage(fixture)

    assert {:ok, %{erts_version: "16.4.0.8"}} =
             AndroidRuntimeHandoff.preflight(fixture.root, fixture.release_archive)

    write_release_archive!(fixture.release_archive, "16.4.0.9", "28", @elixir)

    assert {:error, :release_runtime_mismatch} =
             AndroidRuntimeHandoff.preflight(fixture.root, fixture.release_archive)
  end

  test "stages Turso with an arm64 checksum-backed static NIF embedded in liberlang.a" do
    fixture = fixture!(:turso)
    on_exit(fn -> File.rm_rf!(fixture.root) end)

    assert {:ok, stage_id} = stage(fixture)
    assert {:ok, report} = AndroidRuntimeHandoff.preflight(fixture.root, fixture.release_archive)
    assert report.nif_profile == "turso_ex"
    assert report.abis == [{0, @abi}]

    refute File.regular?(
             Path.join(
               stage_dir(fixture.root, stage_id),
               "assets/desktop-nif-#{@abi}-exqlite.zip"
             )
           )

    assert {:ok, manifest} =
             MobileSetup.RuntimeManifest.parse(
               File.read!(Path.join(stage_dir(fixture.root, stage_id), "runtime.manifest"))
             )

    assert Enum.all?(manifest["artifacts"], &(&1["role"] != "nif_archive"))
  end

  test "requires manifest package provenance to match the embedded Turso archive" do
    fixture = fixture!(:turso)
    on_exit(fn -> File.rm_rf!(fixture.root) end)

    {:ok, manifest} = MobileSetup.RuntimeManifest.parse(File.read!(fixture.manifest_path))

    fields =
      Map.put(
        manifest["fields"],
        "context.nif.0.asset_archive.sha256",
        String.duplicate("0", 64)
      )

    File.write!(fixture.manifest_path, encode_manifest(%{manifest | "fields" => fields}))

    assert {:error, :turso_static_archive_missing_or_invalid} = stage(fixture)
  end

  test "rejects malformed namespace provenance and a changed transformed archive" do
    fixture = fixture!(:turso)
    on_exit(fn -> File.rm_rf!(fixture.root) end)

    {:ok, manifest} = MobileSetup.RuntimeManifest.parse(File.read!(fixture.manifest_path))

    fields =
      Map.put(manifest["fields"], "context.target.0.turso_namespace.algorithm", "unknown-v9")

    File.write!(fixture.manifest_path, encode_manifest(%{manifest | "fields" => fields}))
    assert {:error, :invalid_turso_namespace_transform} = stage(fixture)

    {:ok, manifest} = MobileSetup.RuntimeManifest.parse(File.read!(fixture.manifest_path))

    fields =
      Map.put(
        manifest["fields"],
        "context.target.0.turso_namespace.algorithm",
        "turso-zstd-symbol-namespace-v1"
      )

    File.write!(fixture.manifest_path, encode_manifest(%{manifest | "fields" => fields}))
    File.write!(fixture.turso_output_archive, "tampered transformed archive")
    assert {:error, :turso_static_archive_missing_or_invalid} = stage(fixture)
  end

  test "rejects a changed or wrong-architecture Turso static NIF input" do
    fixture = fixture!(:turso)
    on_exit(fn -> File.rm_rf!(fixture.root) end)

    archive = fixture.turso_archive
    original = File.read!(archive)
    File.write!(archive, "tampered")
    assert {:error, :turso_static_archive_missing_or_invalid} = stage(fixture)

    File.write!(archive, ar_fixture(elf_fixture(2, 62, 1, 1)))
    refresh_turso_static_input!(fixture)
    assert {:error, :static_nif_archive_abi_mismatch} = stage(fixture)

    File.write!(archive, original)
  end

  test "rejects source hash, manifest build identity, changed app profile, and release mismatch" do
    fixture = fixture!(:sqlite)
    on_exit(fn -> File.rm_rf!(fixture.root) end)
    assert {:ok, stage_id} = stage(fixture)

    static = Path.join([stage_dir(fixture.root, stage_id), "erlang-libs", @abi, "liberlang.a"])
    original = File.read!(static)
    File.write!(static, "tampered static runtime")

    assert {:error, {:staged_artifact_mismatch, _}} =
             AndroidRuntimeHandoff.preflight(fixture.root)

    File.write!(static, original)

    File.write!(
      Path.join(fixture.root, ".desktop-runtime-profile"),
      "format=1\ndatabase=none\nnifs=none\n"
    )

    assert {:error, :runtime_profile_mismatch} = AndroidRuntimeHandoff.preflight(fixture.root)

    File.write!(Path.join(fixture.root, ".desktop-runtime-profile"), fixture.profile_contents)

    wrong_release = Path.join(fixture.root, "wrong-app.zip")
    write_release_archive!(wrong_release, "15.2.7", "28", @elixir)

    assert {:error, :release_runtime_mismatch} =
             AndroidRuntimeHandoff.preflight(fixture.root, wrong_release)

    assert {:ok, _} = AndroidRuntimeHandoff.preflight(fixture.root, fixture.release_archive)
  end

  test "rejects a receipt and release that agree with each other but disagree with staged ABI ERTS" do
    fixture = fixture!(:sqlite)
    on_exit(fn -> File.rm_rf!(fixture.root) end)
    assert {:ok, stage_id} = stage(fixture)

    receipt_path = Path.join(stage_dir(fixture.root, stage_id), "receipt.properties")
    receipt = File.read!(receipt_path)
    assert receipt =~ "erts_version=#{@erts}\n"

    File.write!(
      receipt_path,
      String.replace(receipt, "erts_version=#{@erts}\n", "erts_version=15.2.7\n", global: false)
    )

    wrong_release = Path.join(fixture.root, "wrong-erts-app.zip")
    write_release_archive!(wrong_release, "15.2.7", "28", @elixir)

    assert {:error, :runtime_manifest_receipt_mismatch} =
             AndroidRuntimeHandoff.preflight(fixture.root, wrong_release)
  end

  test "rejects mixed ERTS versions across selected ABI targets" do
    fixture = fixture!(:none)
    on_exit(fn -> File.rm_rf!(fixture.root) end)
    add_second_target!(fixture, "x86_64", "x86_64", "15.2.7")

    assert {:error, :runtime_manifest_profile_or_target_mismatch} =
             stage(fixture, [@abi, "x86_64"])
  end

  test "refuses malformed or wrong-architecture NIFs, traversal, duplicate entries, and wrong hashes" do
    fixture = fixture!(:sqlite)
    on_exit(fn -> File.rm_rf!(fixture.root) end)

    nif_path = Path.join(fixture.source_root, "arm64-v8a-nif-exqlite.zip")
    wrong_abi = Path.join(fixture.source_root, "wrong-abi.zip")
    create_zip!(wrong_abi, [{"sqlite3_nif.so", elf_fixture("x86_64")}])

    assert {:error, :elf_abi_mismatch} =
             AndroidRuntimeHandoff.verify_nif_archive(wrong_abi, @abi)

    traversal = Path.join(fixture.source_root, "traversal.zip")
    create_zip!(traversal, [{"../sqlite3_nif.so", elf_fixture(@abi)}])

    assert {:error, :unsafe_zip_entry} =
             AndroidRuntimeHandoff.verify_nif_archive(traversal, @abi)

    duplicate = Path.join(fixture.source_root, "duplicate.zip")

    create_zip!(duplicate, [
      {"sqlite3_nif.so", elf_fixture(@abi)},
      {"sqlite3_nif.so", elf_fixture(@abi)}
    ])

    assert {:error, :duplicate_zip_entry} =
             AndroidRuntimeHandoff.verify_nif_archive(duplicate, @abi)

    assert {:error, :artifact_hash_mismatch} =
             AndroidRuntimeHandoff.verify_nif_archive(nif_path, @abi, String.duplicate("0", 64))
  end

  test "rejects ELF headers with wrong endianness, non-shared object type, or invalid class size" do
    fixture = fixture!(:sqlite)
    on_exit(fn -> File.rm_rf!(fixture.root) end)

    bad_endian = Path.join(fixture.source_root, "bad-endian.zip")
    create_zip!(bad_endian, [{"sqlite3_nif.so", elf_fixture(2, 183, 2, 3)}])

    assert {:error, :elf_endianness_mismatch} =
             AndroidRuntimeHandoff.verify_nif_archive(bad_endian, @abi)

    bad_type = Path.join(fixture.source_root, "bad-type.zip")
    create_zip!(bad_type, [{"sqlite3_nif.so", elf_fixture(2, 183, 1, 1)}])
    assert {:error, :elf_type_mismatch} = AndroidRuntimeHandoff.verify_nif_archive(bad_type, @abi)

    short_header = Path.join(fixture.source_root, "short-header.zip")
    create_zip!(short_header, [{"sqlite3_nif.so", elf_fixture(2, 183, 1, 3, 52)}])
    assert {:error, :invalid_elf} = AndroidRuntimeHandoff.verify_nif_archive(short_header, @abi)
  end

  test "marker migration stages a new profile without rewriting existing native assets or stages" do
    fixture = fixture!(:sqlite)
    on_exit(fn -> File.rm_rf!(fixture.root) end)
    assert {:ok, old_stage_id} = stage(fixture)
    old_stage = stage_dir(fixture.root, old_stage_id)
    old_asset = File.read!(fixture.legacy_asset)

    none = fixture!(:none, fixture.root)
    assert {:ok, new_stage_id} = stage(none)
    refute new_stage_id == old_stage_id
    assert File.dir?(old_stage)
    assert File.read!(fixture.legacy_asset) == old_asset
    assert {:ok, report} = AndroidRuntimeHandoff.preflight(fixture.root)
    assert report.nif_profile == "none"
    assert report.abis == [{0, @abi}]
  end

  test "failed staging preserves an already selected receipt and artifacts" do
    fixture = fixture!(:sqlite)
    on_exit(fn -> File.rm_rf!(fixture.root) end)
    assert {:ok, stage_id} = stage(fixture)
    selection = Path.join(fixture.root, "native/android/.desktop-runtime/selection.properties")
    previous_selection = File.read!(selection)

    File.write!(Path.join(fixture.source_root, "liberlang.a"), "modified input")
    assert {:error, issues} = stage(fixture)
    assert Enum.any?(issues, &(&1.reason == :digest_mismatch))
    assert File.read!(selection) == previous_selection
    assert File.regular?(Path.join(stage_dir(fixture.root, stage_id), "receipt.properties"))
  end

  defp stage(fixture, abis \\ [@abi]) do
    AndroidRuntimeHandoff.stage(
      fixture.root,
      fixture.manifest_path,
      fixture.source_root,
      abis
    )
  end

  defp add_second_target!(fixture, abi, target, erts) do
    {:ok, manifest} = MobileSetup.RuntimeManifest.parse(File.read!(fixture.manifest_path))
    static_path = Path.join(fixture.source_root, "x86_64-liberlang.a")
    runtime_path = Path.join(fixture.source_root, "x86_64-runtime.zip")
    File.write!(static_path, "!<arch>\\nfixture x86_64 static runtime")
    write_runtime_archive!(runtime_path, abi, erts)

    second_artifacts = [
      artifact_for("x86_64-liberlang.a", static_path, "liberlang_static", abi, target),
      artifact_for("x86_64-runtime.zip", runtime_path, "erts_runtime_archive", abi, target)
    ]

    fields =
      manifest["fields"]
      |> Map.put("context.target.1.id", target)
      |> Map.put("context.target.1.abi", abi)
      |> Map.put("context.target.1.api", "26")
      |> Map.put("context.target.1.erts_version", erts)

    with_second = %{
      manifest
      | "fields" => fields,
        "artifacts" => manifest["artifacts"] ++ second_artifacts
    }

    build_id = build_id(with_second, :none, abi, 1)
    with_second = put_in(with_second, ["fields", "context.target.1.build_id"], build_id)
    File.write!(fixture.manifest_path, encode_manifest(with_second))
    :ok
  end

  defp artifact_for(relative_path, path, role, abi, target) do
    bytes = File.read!(path)

    %{
      "path" => relative_path,
      "sha256" => sha256(bytes),
      "size_bytes" => Integer.to_string(byte_size(bytes)),
      "provenance" => "packaged_this_run",
      "role" => role,
      "target" => target,
      "abi" => abi,
      "api" => "26",
      "destination" => "android_sample/.desktop-runtime/#{role}"
    }
  end

  defp fixture!(profile, existing_root \\ nil, erts \\ @erts) do
    root = existing_root || MobileSetup.Test.TempDir.create!("android-runtime-handoff")
    source_root = Path.join(root, "runtime-source-#{profile}")
    android_root = Path.join(root, "native/android")
    assets_root = Path.join(android_root, "app/src/main/assets")
    File.mkdir_p!(source_root)
    File.mkdir_p!(assets_root)

    profile_contents =
      case profile do
        :sqlite -> "format=1\ndatabase=sqlite\nnifs=exqlite\n"
        :turso -> "format=1\ndatabase=turso\nnifs=turso_ex\n"
        :none -> "format=1\ndatabase=none\nnifs=none\n"
      end

    File.write!(Path.join(root, ".desktop-runtime-profile"), profile_contents)
    legacy_asset = Path.join(assets_root, "arm64-v8a-nif-exqlite.zip")

    unless File.exists?(legacy_asset),
      do: File.write!(legacy_asset, "user-owned legacy NIF asset")

    static_path = Path.join(source_root, "liberlang.a")
    runtime_path = Path.join(source_root, "arm64-v8a-runtime.zip")
    nif_path = Path.join(source_root, "arm64-v8a-nif-exqlite.zip")
    File.write!(static_path, "!<arch>\nfixture arm64 static runtime")
    write_runtime_archive!(runtime_path, @abi, erts)

    base_artifacts = [
      artifact("liberlang.a", static_path, "liberlang_static", "built_this_run"),
      artifact("arm64-v8a-runtime.zip", runtime_path, "erts_runtime_archive", "packaged_this_run")
    ]

    artifacts =
      if profile == :sqlite do
        write_nif_archive!(nif_path, @abi)

        base_artifacts ++
          [artifact("arm64-v8a-nif-exqlite.zip", nif_path, "nif_archive", "packaged_this_run")]
      else
        base_artifacts
      end

    {turso_archive, turso_output_archive} =
      if profile == :turso do
        input =
          Path.join(
            root,
            "deps/turso_ex_android_arm64/priv/native/android/aarch64-linux-android/libturso_ex.a"
          )

        output =
          Path.join(
            source_root,
            "aarch64-linux-android/turso_ex_precompiled/priv/native/android/aarch64-linux-android/turso_ex.a"
          )

        File.mkdir_p!(Path.dirname(input))
        File.mkdir_p!(Path.dirname(output))

        File.write!(
          input,
          ar_fixture(elf_fixture(2, 183, 1, 1) <> " ZSTD_demo turso_ex_nif_init")
        )

        File.write!(
          output,
          ar_fixture(elf_fixture(2, 183, 1, 1) <> " turso_zstd_ZSTD_demo turso_ex_nif_init")
        )

        {input, output}
      else
        {nil, nil}
      end

    fields = %{
      "manifest_format" => "elixir-desktop-runtime-manifest",
      "schema_version" => "1",
      "platform" => "android",
      "context.otp_release" => "28",
      "context.elixir_version" => @elixir,
      "context.otp_checkout_commit" => String.duplicate("a", 40),
      "context.nif.profile" =>
        case profile do
          :sqlite -> "exqlite"
          :turso -> "turso_ex"
          :none -> "none"
        end,
      "context.target.0.id" => "arm64",
      "context.target.0.abi" => @abi,
      "context.target.0.api" => "26",
      "context.target.0.erts_version" => erts
    }

    fields =
      if turso_archive do
        digest = sha256(File.read!(turso_archive))
        size = File.stat!(turso_archive).size

        fields
        |> Map.put("context.nif.0.name", "turso_ex")
        |> Map.put("context.nif.0.provider", "hex_package")
        |> Map.put("context.nif.0.asset_package", "turso_ex_android_arm64")
        |> Map.put(
          "context.nif.0.asset_archive.path",
          "deps/turso_ex_android_arm64/priv/native/android/aarch64-linux-android/libturso_ex.a"
        )
        |> Map.put("context.nif.0.asset_archive.sha256", digest)
        |> Map.put("context.nif.0.asset_archive.size_bytes", Integer.to_string(size))
        |> Map.put("context.target.0.static_library.count", "1")
        |> Map.put(
          "context.target.0.static_library.0.path",
          Path.relative_to(turso_output_archive, source_root)
        )
        |> Map.put(
          "context.target.0.static_library.0.sha256",
          sha256(File.read!(turso_output_archive))
        )
        |> Map.put(
          "context.target.0.static_library.0.size_bytes",
          Integer.to_string(File.stat!(turso_output_archive).size)
        )
        |> put_turso_namespace_fixture(
          File.read!(turso_archive),
          File.read!(turso_output_archive)
        )
      else
        fields
      end

    manifest = %{"fields" => fields, "artifacts" => artifacts}
    build_id = build_id(manifest, profile, @abi, 0)
    fields = Map.put(fields, "context.target.0.build_id", build_id)
    manifest = %{manifest | "fields" => fields}
    manifest_path = Path.join(source_root, "android-runtime.manifest")
    File.write!(manifest_path, encode_manifest(manifest))

    release_archive = Path.join(root, "app-#{profile}.zip")
    write_release_archive!(release_archive, erts, "28", @elixir)

    %{
      root: root,
      source_root: source_root,
      manifest_path: manifest_path,
      release_archive: release_archive,
      legacy_asset: legacy_asset,
      profile_contents: profile_contents,
      turso_archive: turso_archive,
      turso_output_archive: turso_output_archive,
      build_id: build_id
    }
  end

  defp put_turso_namespace_fixture(fields, input, output) do
    prefix = "context.target.0.turso_namespace."

    values = %{
      "algorithm" => "turso-zstd-symbol-namespace-v1",
      "input_sha256" => sha256(input),
      "output_sha256" => sha256(output),
      "output_size_bytes" => Integer.to_string(byte_size(output)),
      "namespace_symbol_count" => "552",
      "namespace_object_count" => "40",
      "tool_ar_path" => "/ndk/bin/llvm-ar",
      "tool_ar_sha256" => String.duplicate("a", 64),
      "tool_nm_path" => "/ndk/bin/llvm-nm",
      "tool_nm_sha256" => String.duplicate("b", 64),
      "tool_objcopy_path" => "/ndk/bin/llvm-objcopy",
      "tool_objcopy_sha256" => String.duplicate("c", 64)
    }

    Enum.reduce(values, fields, fn {key, value}, acc -> Map.put(acc, prefix <> key, value) end)
  end

  defp artifact(relative_path, path, role, provenance) do
    bytes = File.read!(path)

    %{
      "path" => relative_path,
      "sha256" => sha256(bytes),
      "size_bytes" => Integer.to_string(byte_size(bytes)),
      "provenance" => provenance,
      "role" => role,
      "target" => "arm64",
      "abi" => @abi,
      "api" => "26",
      "destination" => "android_sample/.desktop-runtime/#{role}"
    }
  end

  defp build_id(manifest, profile, abi, index) do
    fields = manifest["fields"]
    artifacts = manifest["artifacts"]
    target = fields["context.target.#{index}.id"]
    static = Enum.find(artifacts, &(&1["role"] == "liberlang_static" and &1["abi"] == abi))
    runtime = Enum.find(artifacts, &(&1["role"] == "erts_runtime_archive" and &1["abi"] == abi))
    nif = Enum.find(artifacts, &(&1["role"] == "nif_archive" and &1["abi"] == abi))

    ([
       "android-runtime-build-v2",
       target,
       abi,
       "26",
       fields["context.otp_release"],
       fields["context.target.#{index}.erts_version"],
       fields["context.elixir_version"],
       case profile do
         :sqlite -> "exqlite"
         :turso -> "turso_ex"
         :none -> "none"
       end,
       fields["context.otp_checkout_commit"],
       static["sha256"],
       runtime["sha256"],
       if(nif, do: nif["sha256"], else: "-"),
       if(profile == :turso,
         do: fields["context.nif.0.asset_archive.sha256"],
         else: "-"
       )
     ] ++ test_turso_namespace_identity(fields, index))
    |> Enum.join("\n")
    |> sha256()
  end

  defp test_turso_namespace_identity(fields, index) do
    if fields["context.nif.profile"] == "turso_ex" do
      prefix = "context.target.#{index}.turso_namespace."

      ~w(algorithm input_sha256 output_sha256 output_size_bytes namespace_symbol_count namespace_object_count tool_ar_path tool_ar_sha256 tool_nm_path tool_nm_sha256 tool_objcopy_path tool_objcopy_sha256)
      |> Enum.map(&fields[prefix <> &1])
    else
      List.duplicate("-", 12)
    end
  end

  defp encode_manifest(manifest) do
    fields = Enum.to_list(manifest["fields"])

    artifact_fields =
      Enum.with_index(manifest["artifacts"])
      |> Enum.flat_map(fn {artifact, index} ->
        Enum.map(artifact, fn {key, value} -> {"artifact.#{index}.#{key}", value} end)
      end)

    (fields ++ artifact_fields)
    |> Enum.sort_by(&elem(&1, 0))
    |> Enum.map_join("\n", fn {key, value} -> "#{key}=#{value}" end)
    |> Kernel.<>("\n")
  end

  defp write_runtime_archive!(path, abi, version) do
    entries =
      [{"erts-#{version}/", <<>>}, {"erts-#{version}/bin/", <<>>}] ++
        Enum.map(~w(erlexec erl_child_setup inet_gethost heart epmd), fn name ->
          {"erts-#{version}/bin/#{name}", elf_fixture(abi)}
        end) ++
        [
          {"lib/crypto-5.8/priv/lib/crypto.so", elf_fixture(abi)},
          {"lib/asn1-5.4.2/priv/lib/asn1rt_nif.so", elf_fixture(abi)}
        ]

    create_zip!(path, entries)
  end

  defp write_nif_archive!(path, abi),
    do: create_zip!(path, [{"sqlite3_nif.so", elf_fixture(abi)}])

  defp refresh_turso_static_input!(fixture) do
    {:ok, manifest} = MobileSetup.RuntimeManifest.parse(File.read!(fixture.manifest_path))
    bytes = File.read!(fixture.turso_archive)
    fields = manifest["fields"]

    fields =
      fields
      |> Map.put("context.nif.0.asset_archive.sha256", sha256(bytes))
      |> Map.put("context.nif.0.asset_archive.size_bytes", Integer.to_string(byte_size(bytes)))
      |> Map.put("context.target.0.turso_namespace.input_sha256", sha256(bytes))

    manifest = %{manifest | "fields" => fields}

    manifest =
      put_in(
        manifest,
        ["fields", "context.target.0.build_id"],
        build_id(manifest, :turso, @abi, 0)
      )

    File.write!(fixture.manifest_path, encode_manifest(manifest))
  end

  defp ar_fixture(member) do
    header =
      String.pad_trailing("turso.o/", 16) <>
        String.pad_trailing("0", 12) <>
        String.pad_trailing("0", 6) <>
        String.pad_trailing("0", 6) <>
        String.pad_trailing("100644", 8) <>
        String.pad_leading(Integer.to_string(byte_size(member)), 10) <> "`\n"

    padding = if rem(byte_size(member), 2) == 1, do: "\n", else: ""
    "!<arch>\n" <> header <> member <> padding
  end

  defp write_release_archive!(path, erts, otp, elixir) do
    create_zip!(path, [
      {"releases/start_erl.data", "#{erts} 0.1.0"},
      {"desktop-runtime-identity.properties",
       "format=1\notp_release=#{otp}\nelixir_version=#{elixir}\nerts_version=#{erts}\n"},
      {"lib/elixir-#{elixir}/ebin/elixir.app", "fixture"}
    ])
  end

  defp create_zip!(path, entries) do
    encoded = Enum.map(entries, fn {name, bytes} -> {String.to_charlist(name), bytes} end)
    assert {:ok, _} = :zip.create(String.to_charlist(path), encoded)
    path
  end

  defp stage_dir(root, stage_id),
    do: Path.join([root, "native/android/.desktop-runtime/stages", stage_id])

  defp elf_fixture("arm64-v8a"), do: elf_fixture(2, 183)
  defp elf_fixture("armeabi-v7a"), do: elf_fixture(1, 40)
  defp elf_fixture("x86_64"), do: elf_fixture(2, 62)

  defp elf_fixture(class, machine, encoding \\ 1, type \\ 3, total_size \\ 128) do
    remaining = max(total_size - 24, 0)

    <<127, 69, 76, 70, class, encoding, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, type::little-16,
      machine::little-16, 1::little-32, 0::size(remaining * 8)>>
  end

  defp sha256(bytes), do: :crypto.hash(:sha256, bytes) |> Base.encode16(case: :lower)
end
