defmodule MobileSetup.RuntimeDistributionTest do
  use ExUnit.Case, async: true

  alias MobileSetup.{IosScaffold, IosSplitRuntime, RuntimeCatalog, RuntimeDistribution}

  @base "https://runtime.example.invalid/otp-28.5.0.9"

  @tag :tmp_dir
  test "no DB uses only core and registry; SQLite is a separate verified input", %{tmp_dir: root} do
    catalog = catalog(root)
    db_free = host(root, "none")
    sqlite = host(root, "sqlite")

    assert :ok = prepare(db_free, catalog)
    assert :ok = IosSplitRuntime.validate_scaffold(ios(db_free), "none")
    refute File.read!(Path.join(ios(db_free), "project.yml")) =~ "libexqlite"
    refute Path.wildcard(Path.join(ios(db_free), "**/libexqlite.xcframework")) != []

    assert :ok = prepare(sqlite, catalog)
    assert :ok = IosSplitRuntime.validate_scaffold(ios(sqlite), "exqlite")
    assert File.read!(Path.join(ios(sqlite), "project.yml")) =~ "libexqlite"

    [sqlite_core] = Path.wildcard(Path.join(ios(sqlite), "**/liberlang_core.a")) |> Enum.take(1)
    [none_core] = Path.wildcard(Path.join(ios(db_free), "**/liberlang_core.a")) |> Enum.take(1)
    assert File.read!(sqlite_core) == File.read!(none_core)

    local = Path.join(root, "absent")
    assert :ok = prepare(sqlite, catalog, local)
    assert :ok = IosSplitRuntime.validate_scaffold(ios(sqlite), "exqlite")
  end

  @tag :tmp_dir
  test "tampered or missing assets leave the native spec and legacy copies unchanged", %{
    tmp_dir: root
  } do
    catalog = catalog(root)
    project = host(root, "sqlite")
    spec = Path.join(ios(project), "project.yml")
    original = File.read!(spec)
    sqlite_hash = hash("libexqlite:binary:ios-arm64")
    sqlite_file = Path.join(catalog, "sha256-" <> sqlite_hash)
    legacy = Path.join(ios(project), "liberlang.xcframework")
    File.mkdir!(legacy)
    File.write!(Path.join(legacy, "legacy"), "unrelated")

    File.write!(sqlite_file, "tampered")

    assert {:error, {:runtime_asset, _, :asset_size_or_checksum_mismatch}} =
             prepare(project, catalog)

    refute File.exists?(Path.join(ios(project), "desktop-split-runtime"))
    assert File.read!(spec) == original
    assert File.read!(Path.join(legacy, "legacy")) == "unrelated"

    File.rm!(sqlite_file)

    assert {:error, {:runtime_asset, _, :asset_size_or_checksum_mismatch}} =
             prepare(project, catalog)
  end

  @tag :tmp_dir
  test "unknown profile, toolchain mismatch, and malformed catalog never stage a runtime", %{
    tmp_dir: root
  } do
    catalog = catalog(root)
    turso = host(root, "turso")
    assert {:error, {:runtime_profile_unavailable, :ios, "turso"}} = prepare(turso, catalog)

    project = host(root, "none")

    File.write!(
      Path.join(ios(project), ".tool-versions"),
      "erlang 28.3.1\nelixir 1.19.5-otp-28\n"
    )

    assert {:error, :runtime_does_not_match_native_tool_versions} = prepare(project, catalog)

    File.write!(Path.join(catalog, ".mobile-runtime-catalog.json"), ~s({"format":1,"format":1}))
    assert {:error, :invalid_runtime_catalog} = prepare(project, catalog)
    refute File.exists?(Path.join(ios(project), "desktop-split-runtime"))
  end

  @tag :tmp_dir
  test "export rejects two different OTP cores and does not create release output", %{
    tmp_dir: root
  } do
    none = manifest(root, "none")
    sqlite = manifest(root, "sqlite", "different core")
    out = Path.join(root, "release")

    assert {:error, {:runtime_cores_are_not_identical, :ios}} =
             RuntimeCatalog.export(@base, out, ios_none: none, ios_sqlite: sqlite)

    refute File.exists?(out)
  end

  @tag :tmp_dir
  test "the bundled Release catalog is selected for matching toolchains only", %{tmp_dir: root} do
    source = Path.join(root, "local-assets")
    File.mkdir!(source)

    for {os, profile} <- [{:ios, "none"}, {:android, "sqlite"}] do
      project = host(root, profile)
      native = Path.join([project, "native", Atom.to_string(os)])
      File.mkdir_p!(native)
      File.write!(Path.join(native, ".tool-versions"), "erlang 28.5.0.9\nelixir 1.19.5-otp-28\n")

      # An empty offline source proves that setup chose the bundled Release pins,
      # without making a network request during the test.
      assert {:error, :asset_size_or_checksum_mismatch} =
               RuntimeDistribution.prepare(os, project, native, runtime_source: source)

      File.write!(Path.join(native, ".tool-versions"), "erlang 29.0\nelixir 1.20.0-otp-29\n")
      assert :not_configured = RuntimeDistribution.prepare(os, project, native, [])
    end

    project = host(root, "turso")
    assert :not_configured = RuntimeDistribution.prepare(:ios, project, ios(project), [])
  end

  test "old Android statically linked Exqlite is not accepted by the catalog" do
    manifest = %{
      "fields" => %{
        "platform" => "android",
        "context.openssl.version" => "3.5.10",
        "context.nif.profile" => "exqlite"
      },
      "artifacts" => [%{"path" => "liberlang.a", "size_bytes" => "7"}]
    }

    assert {:error, :split_android_exqlite_required} =
             RuntimeDistribution.validate_profile(manifest, :android, "sqlite")

    dynamic = put_in(manifest["fields"]["context.android.exqlite.linkage"], "dynamic")
    assert :ok = RuntimeDistribution.validate_profile(dynamic, :android, "sqlite")
  end

  defp catalog(root) do
    out = Path.join(root, "release")

    assert :ok =
             RuntimeCatalog.export(@base, out,
               ios_none: manifest(root, "none"),
               ios_sqlite: manifest(root, "sqlite")
             )

    out
  end

  defp host(root, profile) do
    project = Path.join(root, "app-" <> profile)
    native = ios(project)
    File.mkdir_p!(native)
    nif = %{"none" => "none", "sqlite" => "exqlite", "turso" => "turso_ex"}[profile]

    File.write!(
      Path.join(project, ".desktop-runtime-profile"),
      "format=1\ndatabase=#{profile}\nnifs=#{nif}\n"
    )

    File.write!(Path.join(native, ".tool-versions"), "erlang 28.5.0.9\nelixir 1.19.5-otp-28\n")

    File.write!(
      Path.join(native, "project.yml"),
      "    dependencies:\n      - framework: liberlang.xcframework\n        embed: false\n"
    )

    for name <- ~w(base_spec.yml project_watchos.yml skip_spec.yml),
        do: File.write!(Path.join(native, name), "")

    IosScaffold.write_marker!(native)
    project
  end

  defp ios(root), do: Path.join(root, "native/ios")

  defp prepare(project, catalog, source \\ nil) do
    RuntimeDistribution.prepare(:ios, project, ios(project),
      runtime_catalog: Path.join(catalog, ".mobile-runtime-catalog.json"),
      runtime_source: source || catalog
    )
  end

  defp manifest(root, profile, core \\ "common") do
    folder = Path.join(root, profile)

    frameworks =
      ~w(liberlang_core liberlang_nif_registry) ++
        if(profile == "sqlite", do: ["libexqlite"], else: [])

    entries =
      for fw <- frameworks,
          {path, content} <- [
            {"Info.plist", fw <> ":plist"},
            {"ios-arm64/#{fw}.a", fw <> ":binary:ios-arm64"},
            {"ios-arm64-simulator/#{fw}.a", fw <> ":binary:ios-arm64-simulator"}
          ] do
        relative = "#{fw}.xcframework/#{path}"
        file = Path.join(folder, relative)
        bytes = if fw == "liberlang_core", do: content <> core, else: content
        File.mkdir_p!(Path.dirname(file))
        File.write!(file, bytes)

        %{
          "path" => relative,
          "destination" => "xcodegen/" <> relative,
          "role" => "xcframework_file",
          "provenance" => "packaged_this_run",
          "sha256" => hash(bytes),
          "size_bytes" => byte_size(bytes)
        }
      end

    fields = %{
      "manifest_format" => "elixir-desktop-runtime-manifest",
      "schema_version" => "1",
      "platform" => "ios",
      "context.runtime_layout" => "split",
      "context.otp.requested_tag" => "OTP-28.5.0.9",
      "context.elixir_version" => "1.19.5",
      "context.openssl.version" => "3.5.10",
      "context.nif.profile" => if(profile == "sqlite", do: "exqlite", else: "none")
    }

    artifacts =
      for {item, index} <- Enum.with_index(entries),
          {key, value} <- item,
          do: {"artifact.#{index}.#{key}", value}

    bytes =
      Enum.map_join(Enum.to_list(fields) ++ artifacts, fn {key, value} -> "#{key}=#{value}\n" end)

    path = Path.join(folder, "ios-runtime.manifest")
    File.write!(path, bytes)
    path
  end

  defp hash(bytes), do: :crypto.hash(:sha256, bytes) |> Base.encode16(case: :lower)
end
