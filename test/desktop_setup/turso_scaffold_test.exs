defmodule DesktopSetup.TursoScaffoldTest do
  use ExUnit.Case, async: true

  alias DesktopSetup.TursoScaffold

  test "adds local Turso and platform archive dependencies without unpublished version pins" do
    root = DesktopSetup.Test.TempDir.create!("turso-scaffold")
    on_exit(fn -> File.rm_rf!(root) end)

    project_root = Path.join(root, "sample app")
    turso_root = Path.join(root, "turso ex")
    File.mkdir_p!(project_root)
    write_turso_checkout!(turso_root)

    mix_contents = """
    defp deps do
      [
        {:ecto_sql, "~> 3.13"},
        {:ecto_sqlite3, "~> 0.17"},
        {:postgrex, "~> 0.19"}
      ]
    end
    """

    assert {:ok, updated} =
             TursoScaffold.ensure_dependencies(mix_contents, project_root, turso_root)

    assert updated =~ "{:turso_ex, path: \"../turso ex\"}"

    assert updated =~
             "{:turso_ex_ios_device, path: \"../turso ex/native-assets/ios-device\", runtime: false}"

    assert updated =~
             "{:turso_ex_ios_simulator, path: \"../turso ex/native-assets/ios-simulator\", runtime: false}"

    assert updated =~
             "{:turso_ex_android_arm64, path: \"../turso ex/native-assets/android-arm64-v8a\", runtime: false}"

    refute updated =~ "{:ecto_sqlite3,"
    refute updated =~ "{:postgrex,"
    refute updated =~ "turso_ex, \"~>"
    assert {:ok, _ast} = Code.string_to_quoted(updated)

    assert {:ok, ^updated} =
             TursoScaffold.ensure_dependencies(updated, project_root, turso_root)
  end

  test "requires explicit package paths to agree with an already declared local Turso source" do
    root = DesktopSetup.Test.TempDir.create!("turso-dependency-conflict")
    on_exit(fn -> File.rm_rf!(root) end)
    project_root = Path.join(root, "sample_app")
    turso_root = Path.join(root, "turso_ex")
    other_root = Path.join(root, "other_turso")
    File.mkdir_p!(project_root)
    write_turso_checkout!(turso_root)

    mix_contents = """
    defp deps do
      [
        {:turso_ex, path: "../other_turso"}
      ]
    end
    """

    assert {:error, message} =
             TursoScaffold.ensure_dependencies(mix_contents, project_root, turso_root)

    assert message =~ "already points to another source"
    assert File.dir?(other_root) == false
  end

  test "rewrites an Ecto Repo adapter and adds idempotent migration support" do
    repo = """
    defmodule SampleApp.Repo do
      use Ecto.Repo,
        otp_app: :sample_app,
        log: :debug,
        priv: "custom_repo",
        adapter: Ecto.Adapters.SQLite3
    end
    """

    assert {:ok, configured} = TursoScaffold.configure_repo(repo, "sample_app", "SampleApp")
    assert configured =~ "adapter: TursoEx.Ecto"
    assert configured =~ "log: :debug"
    assert configured =~ "priv: \"custom_repo\""
    assert configured =~ "def migration do"
    assert configured =~ "Ecto.Migrator.run(__MODULE__, migrations_path, :up, all: true)"
    assert {:ok, _ast} = Code.string_to_quoted(configured)

    assert {:ok, ^configured} =
             TursoScaffold.configure_repo(configured, "sample_app", "SampleApp")
  end

  test "rejects an unsupported existing Repo adapter without rewriting it" do
    repo = """
    defmodule SampleApp.Repo do
      use Ecto.Repo,
        otp_app: :sample_app,
        adapter: SampleApp.CustomAdapter,
        log: :debug
    end
    """

    assert {:error, message} = TursoScaffold.configure_repo(repo, "sample_app", "SampleApp")
    assert message =~ "Could not find an Ecto SQLite or PostgreSQL Repo adapter"
    assert repo =~ "adapter: SampleApp.CustomAdapter"
    refute repo =~ "TursoEx.Ecto"
    refute repo =~ "def migration do"
  end

  test "validates the Turso iOS runtime profile and checksums" do
    root = DesktopSetup.Test.TempDir.create!("turso-ios-runtime")
    on_exit(fn -> File.rm_rf!(root) end)
    framework = Path.join(root, "liberlang.xcframework")

    files = %{
      "liberlang.xcframework/Info.plist" => "plist",
      "liberlang.xcframework/ios-arm64/liberlang.a" => "device",
      "liberlang.xcframework/ios-arm64-simulator/liberlang.a" => "simulator",
      "ios-runtime.manifest" => runtime_manifest()
    }

    Enum.each(files, fn {relative, contents} ->
      path = Path.join(root, relative)
      File.mkdir_p!(Path.dirname(path))
      File.write!(path, contents)
    end)

    checksums =
      Enum.map_join(files, "", fn {relative, contents} ->
        sha256 = :crypto.hash(:sha256, contents) |> Base.encode16(case: :lower)
        "#{sha256}  #{relative}\n"
      end)

    File.write!(Path.join(root, "SHA256SUMS"), checksums)

    assert :ok = TursoScaffold.validate_ios_runtime(root)

    File.write!(Path.join(framework, "Info.plist"), "changed")
    assert {:error, _} = TursoScaffold.validate_ios_runtime(root)
  end

  test "validates checksums for both prebuilt iOS TursoEx archives" do
    root = DesktopSetup.Test.TempDir.create!("turso-asset-checksum")
    on_exit(fn -> File.rm_rf!(root) end)
    write_turso_checkout!(root)

    assert {:ok, ^root} = TursoScaffold.validate_source_path(root)

    archive =
      Path.join(
        root,
        "native-assets/ios-device/priv/native/ios/aarch64-apple-ios/libturso_ex.a"
      )

    File.write!(archive, "tampered archive")

    assert {:error, message} = TursoScaffold.validate_source_path(root)
    assert message =~ "invalid turso_ex_ios_device archive checksum"
  end

  test "requires and verifies the arm64 Android static archive asset package" do
    root = DesktopSetup.Test.TempDir.create!("turso-android-asset-checksum")
    on_exit(fn -> File.rm_rf!(root) end)
    write_turso_checkout!(root)

    assert {:ok, ^root} = TursoScaffold.validate_source_path(root)

    archive =
      Path.join(
        root,
        "native-assets/android-arm64-v8a/priv/native/android/aarch64-linux-android/libturso_ex.a"
      )

    File.write!(archive, "tampered archive")

    assert {:error, message} = TursoScaffold.validate_source_path(root)
    assert message =~ "invalid turso_ex_android_arm64 archive checksum"
  end

  test "detects the Turso profile marker exactly" do
    root = DesktopSetup.Test.TempDir.create!("turso-profile")
    on_exit(fn -> File.rm_rf!(root) end)
    profile = Path.join(root, ".desktop-runtime-profile")

    refute TursoScaffold.turso_profile?(root)
    File.write!(profile, "format=1\ndatabase=turso\nnifs=turso_ex\n")
    assert TursoScaffold.turso_profile?(root)

    File.write!(profile, "format=1\ndatabase=sqlite\nnifs=exqlite\n")
    refute TursoScaffold.turso_profile?(root)
  end

  defp write_turso_checkout!(root) do
    write_package!(root, :turso_ex)

    write_package!(
      Path.join(root, "native-assets/ios-device"),
      :turso_ex_ios_device,
      "priv/native/ios/aarch64-apple-ios/libturso_ex.a"
    )

    write_package!(
      Path.join(root, "native-assets/ios-simulator"),
      :turso_ex_ios_simulator,
      "priv/native/ios/aarch64-apple-ios-sim/libturso_ex.a"
    )

    write_package!(
      Path.join(root, "native-assets/android-arm64-v8a"),
      :turso_ex_android_arm64,
      "priv/native/android/aarch64-linux-android/libturso_ex.a"
    )
  end

  defp write_package!(root, app, archive \\ nil) do
    File.mkdir_p!(root)

    File.write!(Path.join(root, "mix.exs"), """
    defmodule LocalPackage.MixProject do
      use Mix.Project
      def project, do: [app: #{inspect(app)}]
    end
    """)

    if archive do
      archive_path = Path.join(root, archive)
      File.mkdir_p!(Path.dirname(archive_path))
      archive_contents = "local archive"
      File.write!(archive_path, archive_contents)

      checksum = :crypto.hash(:sha256, archive_contents) |> Base.encode16(case: :lower)
      File.write!(Path.join(root, "priv/native/SHA256SUMS"), "#{checksum}  #{archive}\n")
    end
  end

  defp runtime_manifest do
    """
    artifact.0.target=ios-arm64
    artifact.1.target=iossimulator-arm64
    context.app.database_requirement=turso
    context.nif.profile=turso_ex
    context.target.0.static_library.12.path=_build/device/turso_ex.a
    context.target.1.static_library.12.path=_build/simulator/turso_ex.a
    """
  end
end
