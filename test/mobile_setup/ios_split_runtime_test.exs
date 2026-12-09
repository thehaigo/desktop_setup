defmodule MobileSetup.IosSplitRuntimeTest do
  use ExUnit.Case, async: true

  alias MobileSetup.{IosScaffold, IosSplitRuntime, TursoScaffold}

  @legacy "      - framework: liberlang.xcframework\n        embed: false\n"

  @tag :tmp_dir
  test "stages separate profiles with matching core and no legacy writes", %{tmp_dir: root} do
    destination = mkdir(root, "native")
    none = package(root, "none")
    turso = package(root, "turso_ex")
    sqlite = package(root, "exqlite")
    old = Path.join(destination, "liberlang.xcframework")
    File.mkdir!(old)
    File.write!(Path.join(old, "keep"), "legacy")

    assert {:ok, first} = IosSplitRuntime.stage(none, destination, "none")
    assert {:ok, ^first} = IosSplitRuntime.stage(none, destination, "none")
    assert {:ok, second} = IosSplitRuntime.stage(turso, destination, "turso_ex")
    assert length(first.references) == 2
    refute Enum.any?(first.references, &String.contains?(&1, "libturso_ex"))
    assert second.profile == "turso"
    assert {:ok, ^second} = IosSplitRuntime.stage(turso, destination, "turso")
    assert length(second.references) == 3
    assert {:ok, third} = IosSplitRuntime.stage(sqlite, destination, "exqlite")
    assert length(third.references) == 3
    assert Enum.any?(third.references, &String.ends_with?(&1, "/libexqlite.xcframework"))
    refute Enum.any?(third.references, &String.contains?(&1, "libturso_ex"))

    assert {:error, :invalid_split_manifest_or_profile} =
             IosSplitRuntime.stage(sqlite, destination, "turso")

    assert File.read!(Path.join(old, "keep")) == "legacy"

    core = "liberlang_core.xcframework/ios-arm64/liberlang_core.a"
    assert File.read!(Path.join(first.root, core)) == File.read!(Path.join(second.root, core))
  end

  @tag :tmp_dir
  test "validates before copying and refuses profile, digest, and unsafe scaffold mismatches", %{
    tmp_dir: root
  } do
    destination = mkdir(root, "native")
    none = package(root, "none")
    project_file = Path.join(destination, "project.yml")
    File.write!(project_file, @legacy)

    assert {:error, :invalid_split_manifest_or_profile} =
             IosSplitRuntime.stage(none, destination, "turso_ex")

    assert {:error, :unmanaged_or_modified_xcodegen_scaffold} =
             IosSplitRuntime.stage(none, destination, "none", configure_xcodegen: true)

    assert File.ls!(destination) == ["project.yml"]

    registry = "liberlang_nif_registry.xcframework/ios-arm64-simulator/liberlang_nif_registry.a"
    File.write!(Path.join(Path.dirname(none), registry), "corrupt")

    assert {:error, [_ | _]} = IosSplitRuntime.stage(none, destination, "none")
    assert File.ls!(destination) == ["project.yml"]
  end

  @tag :tmp_dir
  test "owned XcodeGen scaffold switches link inputs without retaining a previous reference", %{
    tmp_dir: root
  } do
    destination = mkdir(root, "native")
    none = package(root, "none")
    turso = package(root, "turso_ex")
    spec = Path.join(destination, "project.yml")
    File.write!(spec, "    dependencies:\n" <> @legacy)

    for file <- ~w(base_spec.yml project_watchos.yml skip_spec.yml) do
      File.write!(Path.join(destination, file), "")
    end

    IosScaffold.write_marker!(destination)

    assert {:ok, first} =
             IosSplitRuntime.stage(none, destination, "none", configure_xcodegen: true)

    assert :ok = IosSplitRuntime.validate_scaffold(destination, "none")
    assert :ok = IosSplitRuntime.validate_scaffold(destination)
    assert {:error, _} = TursoScaffold.validate_ios_runtime(destination)

    assert {:ok, second} =
             IosSplitRuntime.stage(turso, destination, "turso_ex", configure_xcodegen: true)

    body = File.read!(spec)
    assert Enum.all?(second.references, &String.contains?(body, &1))
    refute String.contains?(body, @legacy)
    refute String.contains?(body, first.manifest_sha256)
    assert :ok = IosScaffold.validate(destination)
    assert :ok = TursoScaffold.validate_ios_runtime(destination)
    assert :ok = IosSplitRuntime.validate_scaffold(destination)

    assert {:ok, ^second} =
             IosSplitRuntime.stage(turso, destination, "turso_ex", configure_xcodegen: true)

    sqlite = package(root, "exqlite")

    assert {:ok, third} =
             IosSplitRuntime.stage(sqlite, destination, "exqlite", configure_xcodegen: true)

    assert :ok = IosSplitRuntime.validate_scaffold(destination)
    assert :ok = IosSplitRuntime.validate_scaffold(destination, "exqlite")
    assert {:error, _} = IosSplitRuntime.validate_scaffold(destination, "turso")
    assert Enum.all?(third.references, &String.contains?(File.read!(spec), &1))
    refute String.contains?(File.read!(spec), "libturso_ex")

    File.write!(spec, String.replace(File.read!(spec), "libexqlite", "libturso_ex"))

    assert {:error, :invalid_split_runtime_scaffold} =
             IosSplitRuntime.validate_scaffold(destination)
  end

  @tag :tmp_dir
  test "standalone selector outputs portable relative references as JSON", %{tmp_dir: root} do
    destination = mkdir(root, "iphone")
    manifest = package(root, "none")

    output =
      ExUnit.CaptureIO.capture_io(fn ->
        Mix.Tasks.Mobile.Setup.Ios.Runtime.run([
          "--manifest",
          manifest,
          "--destination",
          destination,
          "--profile",
          "none",
          "--json"
        ])
      end)

    assert %{"profile" => "none", "root" => stage, "references" => references} =
             :json.decode(output)

    assert String.starts_with?(stage, destination <> "/")
    assert length(references) == 2
    assert Enum.all?(references, &File.dir?(Path.join(destination, &1)))
  end

  @tag :tmp_dir
  test "accepts OpenSSL security updates in the supported series but rejects older or untested versions",
       %{
         tmp_dir: root
       } do
    destination = mkdir(root, "native")
    manifest = package(root, "none")
    base = File.read!(manifest)

    for version <- ~w(3.5.10 3.5.11) do
      File.write!(
        manifest,
        String.replace(
          base,
          "context.openssl.version=3.5.10",
          "context.openssl.version=#{version}"
        )
      )

      assert {:ok, _} = IosSplitRuntime.stage(manifest, destination, "none")
    end

    for version <- ~w(3.5.8 3.5.9 3.0.18 3.6.0 3.5.10-rc.1 invalid) do
      File.write!(
        manifest,
        String.replace(
          base,
          "context.openssl.version=3.5.10",
          "context.openssl.version=#{version}"
        )
      )

      assert {:error, :invalid_split_manifest_or_profile} =
               IosSplitRuntime.stage(manifest, destination, "none")
    end
  end

  defp mkdir(root, name) do
    path = Path.join(root, name)
    File.mkdir!(path)
    path
  end

  defp package(root, profile) do
    package = mkdir(root, profile)

    optional =
      case profile do
        "none" -> []
        "exqlite" -> ["libexqlite"]
        _ -> ["libturso_ex"]
      end

    names = ~w(liberlang_core liberlang_nif_registry) ++ optional

    paths =
      for name <- names,
          part <- ["Info.plist", "ios-arm64/#{name}.a", "ios-arm64-simulator/#{name}.a"],
          do: "#{name}.xcframework/#{part}"

    entries =
      paths
      |> Enum.with_index()
      |> Enum.flat_map(fn {path, index} ->
        file = Path.join(package, path)

        contents =
          if String.starts_with?(path, "liberlang_core."), do: path, else: profile <> path

        File.mkdir_p!(Path.dirname(file))
        File.write!(file, contents)
        digest = Base.encode16(:crypto.hash(:sha256, contents), case: :lower)

        Enum.map(
          [
            path: path,
            role: "xcframework_file",
            destination: "xcodegen/" <> path,
            provenance: "packaged_this_run",
            sha256: digest,
            size_bytes: byte_size(contents)
          ],
          fn {key, value} -> "artifact.#{index}.#{key}=#{value}" end
        )
      end)

    manifest = Path.join(package, "ios-runtime.manifest")

    File.write!(
      manifest,
      Enum.join(
        [
          "manifest_format=elixir-desktop-runtime-manifest",
          "schema_version=1",
          "platform=ios",
          "context.runtime_layout=split",
          "context.openssl.version=3.5.10",
          "context.nif.profile=#{profile}"
          | entries
        ],
        "\n"
      )
    )

    manifest
  end
end
