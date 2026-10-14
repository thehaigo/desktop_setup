defmodule DesktopSetup.Devex.NativeArtifactTest do
  use ExUnit.Case, async: false

  alias DesktopSetup.Devex.NativeArtifact

  @moduletag skip: System.find_executable("plutil") == nil

  test "requires an executable bundle binary and records execute bits in identity" do
    root = DesktopSetup.Test.TempDir.create!("desktop-native-artifact-mode")
    on_exit(fn -> File.rm_rf(root) end)

    app = simulator_app!(root)
    executable = Path.join(app, "FixtureApp")
    File.chmod!(executable, 0o644)

    assert {:error, :invalid_artifact} = NativeArtifact.capture_ios(app)

    File.chmod!(executable, 0o755)
    assert {:ok, executable_identity} = NativeArtifact.capture_ios(app)
    assert executable_identity.executable_mode == 0o111

    File.chmod!(executable, 0o744)
    assert {:ok, changed_identity} = NativeArtifact.capture_ios(app)
    assert changed_identity.executable_mode == 0o100
    refute changed_identity == executable_identity
    refute changed_identity.tree_sha256 == executable_identity.tree_sha256
  end

  test "read-only staging preserves the signed bundle's executable mode identity" do
    root = DesktopSetup.Test.TempDir.create!("desktop-native-artifact-stage")
    on_exit(fn -> File.rm_rf(root) end)

    app = simulator_app!(root)
    assert {:ok, identity} = NativeArtifact.capture_ios(app)
    assert {:ok, stage} = NativeArtifact.stage_ios(app, identity)

    on_exit(fn -> assert :ok = NativeArtifact.remove_stage(stage) end)

    assert {:ok, %{mode: root_mode}} = File.stat(stage.root)
    assert Bitwise.band(root_mode, 0o777) == 0o700
    executable = Path.join(stage.path, identity.executable)
    assert {:ok, stat} = File.stat(executable)
    assert Bitwise.band(stat.mode, 0o111) == identity.executable_mode
    assert Bitwise.band(stat.mode, 0o222) == 0
    assert {:ok, ^identity} = NativeArtifact.capture_ios(stage.path)
  end

  test "product-compatible staging preserves source modes in a private copied tree" do
    root = DesktopSetup.Test.TempDir.create!("desktop-native-artifact-product-modes")
    on_exit(fn -> File.rm_rf(root) end)

    app = simulator_app!(root)
    nested = Path.join(app, "Frameworks")
    File.mkdir!(nested)
    File.chmod!(app, 0o751)
    File.chmod!(nested, 0o750)
    File.chmod!(Path.join(app, "FixtureApp"), 0o751)
    File.chmod!(Path.join(app, "Info.plist"), 0o640)

    assert {:ok, identity} = NativeArtifact.capture_ios(app)
    assert {:ok, original_modes} = NativeArtifact.capture_product_modes(app)

    assert {:ok, stage} =
             NativeArtifact.stage_ios(app, identity, :product_compatible, original_modes)

    assert {:ok, %{mode: root_mode}} = File.stat(stage.root)
    assert Bitwise.band(root_mode, 0o777) == 0o700
    assert {:ok, staged_modes} = NativeArtifact.capture_product_modes(stage.path)
    assert staged_modes == original_modes
    assert NativeArtifact.matches_product_modes?(app, original_modes)
    assert NativeArtifact.matches?(stage.path, identity)
    assert {:ok, %{mode: app_mode}} = File.stat(stage.path)
    assert Bitwise.band(app_mode, 0o777) == 0o751
    assert {:ok, %{mode: plist_mode}} = File.stat(Path.join(stage.path, "Info.plist"))
    assert Bitwise.band(plist_mode, 0o777) == 0o640
    assert {:ok, ^identity} = NativeArtifact.capture_ios(app)

    assert :ok = NativeArtifact.remove_stage(stage)
    refute File.exists?(stage.root)
  end

  test "leaves a newly created stage root untouched when its identity cannot be read" do
    root = DesktopSetup.Test.TempDir.create!("desktop-native-artifact-identity-failure")
    app = simulator_app!(root)
    assert {:ok, identity} = NativeArtifact.capture_ios(app)

    stage_root_ops = %{
      identity: fn _stage_root -> {:error, :stage_cleanup_unverified} end,
      remove: fn _stage ->
        flunk("a stage root without a verified identity must be left alone")
      end
    }

    assert {:error, {:stage_error, :stage_unavailable, :unverified, stage_root}} =
             NativeArtifact.stage_ios(app, identity, stage_root_ops)

    on_exit(fn ->
      File.rm_rf(stage_root)
      File.rm_rf(root)
    end)

    assert File.dir?(stage_root)
    assert File.ls!(stage_root) == []
  end

  test "reports a failed cleanup after the initial stage-root chmod fails" do
    root = DesktopSetup.Test.TempDir.create!("desktop-native-artifact-chmod-failure")
    app = simulator_app!(root)
    assert {:ok, identity} = NativeArtifact.capture_ios(app)

    stage_root_ops = %{
      chmod: fn _stage_root, _mode -> {:error, :eacces} end,
      remove: fn _stage -> {:error, :stage_cleanup_failed} end
    }

    assert {:error, {:stage_error, :stage_unavailable, :failed, stage_root}} =
             NativeArtifact.stage_ios(app, identity, stage_root_ops)

    on_exit(fn ->
      File.rm_rf(stage_root)
      File.rm_rf(root)
    end)

    assert File.dir?(stage_root)
    assert File.ls!(stage_root) == []
  end

  test "cleanup refuses a replaced staging root symlink without changing its target" do
    root = DesktopSetup.Test.TempDir.create!("desktop-native-artifact-cleanup")
    app = simulator_app!(root)
    outside = Path.join(root, "outside")
    File.mkdir!(outside)
    sentinel = Path.join(outside, "keep.txt")
    File.write!(sentinel, "outside data")
    File.chmod!(outside, 0o711)
    File.chmod!(sentinel, 0o640)

    assert {:ok, identity} = NativeArtifact.capture_ios(app)
    assert {:ok, stage} = NativeArtifact.stage_ios(app, identity)
    moved_owned_root = stage.root <> ".owned-original"

    on_exit(fn ->
      _ = File.rm(stage.root)
      _ = NativeArtifact.remove_stage(%{stage | root: moved_owned_root})
      _ = NativeArtifact.remove_stage(stage)
      File.rm_rf(root)
    end)

    assert :ok = File.rename(stage.root, moved_owned_root)
    assert :ok = File.ln_s(outside, stage.root)

    assert {:error, :stage_cleanup_unverified} = NativeArtifact.remove_stage(stage)
    assert {:ok, %{type: :symlink}} = File.lstat(stage.root)
    assert File.read!(sentinel) == "outside data"
    assert {:ok, outside_stat} = File.stat(outside)
    assert {:ok, sentinel_stat} = File.stat(sentinel)
    assert Bitwise.band(outside_stat.mode, 0o777) == 0o711
    assert Bitwise.band(sentinel_stat.mode, 0o777) == 0o640
    assert File.dir?(moved_owned_root)
  end

  test "cleanup without a saved root identity is left unconfirmed" do
    root = DesktopSetup.Test.TempDir.create!("desktop-native-artifact-unowned")
    on_exit(fn -> File.rm_rf(root) end)

    external = Path.join(root, "external")
    File.mkdir!(external)
    sentinel = Path.join(external, "keep.txt")
    File.write!(sentinel, "unchanged")

    assert {:error, :stage_cleanup_unverified} = NativeArtifact.remove_stage(%{root: external})
    assert File.read!(sentinel) == "unchanged"
  end

  defp simulator_app!(root) do
    app = Path.join(root, "Fixture.app")
    File.mkdir_p!(app)

    File.write!(
      Path.join(app, "Info.plist"),
      "<?xml version=\"1.0\" encoding=\"UTF-8\"?>" <>
        "<plist version=\"1.0\"><dict>" <>
        "<key>CFBundleIdentifier</key><string>org.example.fixture</string>" <>
        "<key>CFBundleExecutable</key><string>FixtureApp</string>" <>
        "</dict></plist>"
    )

    File.write!(Path.join(app, "FixtureApp"), "fixture executable")
    File.chmod!(Path.join(app, "FixtureApp"), 0o755)
    File.write!(Path.join(app, "FixtureApp.debug.dylib"), "fixture debug dylib")
    File.write!(Path.join(app, "app.zip"), "fixture release archive")

    app
  end
end
