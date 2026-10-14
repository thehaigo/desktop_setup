defmodule DesktopSetup.AndroidNifAssetsTest do
  use ExUnit.Case, async: true

  alias DesktopSetup.AndroidNifAssets

  @abis ["arm64-v8a", "armeabi-v7a", "x86_64"]

  setup do
    root = DesktopSetup.Test.TempDir.create!("android-nif-assets")
    android_root = Path.join(root, "native/android")
    assets_root = Path.join(android_root, "app/src/main/assets")
    File.mkdir_p!(assets_root)

    File.write!(Path.join(assets_root, "app.zip"), "release")
    File.write!(Path.join(assets_root, "arm64-v8a-runtime.zip"), "runtime")

    Enum.each(@abis, fn abi ->
      path = Path.join(assets_root, "#{abi}-nif-exqlite.zip")

      assert {:ok, _} =
               :zip.create(String.to_charlist(path), [
                 {~c"sqlite3_nif.so", elf_fixture(abi)}
               ])
    end)

    archive_root = Path.join(android_root, "erlang-libs/arm64-v8a")
    File.mkdir_p!(archive_root)
    archive_path = Path.join(archive_root, "liberlang.a")
    File.write!(archive_path, "runtime archive")

    on_exit(fn -> File.rm_rf!(root) end)

    %{
      root: root,
      android_root: android_root,
      assets_root: assets_root,
      archive_path: archive_path
    }
  end

  test "keeps template defaults when no runtime profile exists", %{
    root: root,
    android_root: android_root
  } do
    assert {:ok, :template_default} = AndroidNifAssets.read_profile(root)
    assert :ok = AndroidNifAssets.apply_profile(:template_default, android_root)
    assert all_nif_assets?(android_root)
  end

  test "none removes only Exqlite NIF assets", %{
    root: root,
    android_root: android_root,
    assets_root: assets_root,
    archive_path: archive_path
  } do
    write_profile!(root, "none", "none")

    assert {:ok, :none} = AndroidNifAssets.read_profile(root)
    assert :ok = AndroidNifAssets.apply_profile(:none, android_root)
    refute all_nif_assets?(android_root)
    refute File.exists?(Path.join(assets_root, "arm64-v8a-nif-exqlite.zip"))
    assert File.read!(Path.join(assets_root, "app.zip")) == "release"
    assert File.read!(Path.join(assets_root, "arm64-v8a-runtime.zip")) == "runtime"
    assert File.read!(archive_path) == "runtime archive"
  end

  test "SQLite retains valid Exqlite NIF assets for every packaged ABI", %{
    root: root,
    android_root: android_root,
    assets_root: assets_root
  } do
    write_profile!(root, "sqlite", "exqlite")

    assert {:ok, :exqlite} = AndroidNifAssets.read_profile(root)
    assert :ok = AndroidNifAssets.apply_profile(:exqlite, android_root)

    for abi <- @abis do
      path = Path.join(assets_root, "#{abi}-nif-exqlite.zip")
      assert {:ok, entries} = :zip.table(String.to_charlist(path))
      assert entries != []
      assert :ok = DesktopSetup.AndroidRuntimeHandoff.verify_nif_archive(path, abi)
    end
  end

  test "rejects a contradictory or duplicate profile without changing template assets", %{
    root: root,
    android_root: android_root
  } do
    write_profile!(root, "none", "exqlite")
    assert {:error, _} = AndroidNifAssets.read_profile(root)

    write_profile_contents!(root, "format=1\ndatabase=none\nnifs=none\nnifs=none\n")
    assert {:error, _} = AndroidNifAssets.read_profile(root)
    assert all_nif_assets?(android_root)
  end

  test "SQLite profile fails if a required NIF zip is absent or invalid", %{
    root: root,
    android_root: android_root,
    assets_root: assets_root
  } do
    write_profile!(root, "sqlite", "exqlite")
    File.rm!(Path.join(assets_root, "x86_64-nif-exqlite.zip"))

    assert {:ok, :exqlite} = AndroidNifAssets.read_profile(root)
    assert {:error, message} = AndroidNifAssets.apply_profile(:exqlite, android_root)
    assert message =~ "x86_64-nif-exqlite.zip"
  end

  test "SQLite profile rejects a NIF for the wrong ELF ABI", %{
    root: root,
    android_root: android_root,
    assets_root: assets_root
  } do
    write_profile!(root, "sqlite", "exqlite")
    path = Path.join(assets_root, "arm64-v8a-nif-exqlite.zip")

    assert {:ok, _} =
             :zip.create(String.to_charlist(path), [
               {~c"sqlite3_nif.so", elf_fixture("x86_64")}
             ])

    assert {:error, message} = AndroidNifAssets.apply_profile(:exqlite, android_root)
    assert message =~ "elf_abi_mismatch"
  end

  test "Turso selects the static runtime profile and removes Exqlite dynamic NIF assets", %{
    root: root,
    android_root: android_root,
    assets_root: assets_root
  } do
    write_profile!(root, "turso", "turso_ex")

    assert {:ok, :turso_ex} = AndroidNifAssets.read_profile(root)
    assert :ok = AndroidNifAssets.apply_profile(:turso_ex, android_root)
    refute all_nif_assets?(android_root)
    refute File.exists?(Path.join(assets_root, "arm64-v8a-nif-exqlite.zip"))
    assert File.read!(Path.join(assets_root, "arm64-v8a-runtime.zip")) == "runtime"
    assert File.read!(Path.join(assets_root, "app.zip")) == "release"
  end

  defp write_profile!(root, database, nifs) do
    write_profile_contents!(root, "format=1\ndatabase=#{database}\nnifs=#{nifs}\n")
  end

  defp write_profile_contents!(root, contents) do
    File.write!(Path.join(root, ".desktop-runtime-profile"), contents)
  end

  defp all_nif_assets?(android_root) do
    assets_root = Path.join(android_root, "app/src/main/assets")
    Enum.all?(@abis, &File.regular?(Path.join(assets_root, "#{&1}-nif-exqlite.zip")))
  end

  defp elf_fixture(abi) do
    {class, machine} =
      case abi do
        "arm64-v8a" -> {2, 183}
        "armeabi-v7a" -> {1, 40}
        "x86_64" -> {2, 62}
      end

    <<127, 69, 76, 70, class, 1, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 3::little-16, machine::little-16,
      1::little-32, 0::size(40 * 8)>>
  end
end
