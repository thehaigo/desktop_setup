defmodule DesktopSetup.IosReleaseAssetsTest do
  use ExUnit.Case, async: true

  alias DesktopSetup.IosReleaseAssets

  setup do
    root = DesktopSetup.Test.TempDir.create!("ios-release-assets")
    on_exit(fn -> File.rm_rf!(root) end)
    {:ok, root: root}
  end

  test "iOS removes only the host Turso NIF from release app priv", %{root: root} do
    turso_nif = release_path(root, "turso_ex-0.1.0/priv/native/libturso_ex.so")
    static_nif = release_path(root, "turso_ex-0.1.0/priv/native/libturso_ex.a")
    other_nif = release_path(root, "crypto-5.5.0/priv/native/libcrypto.so")
    source_nif = Path.join(root, "priv/native/libturso_ex.so")

    for path <- [turso_nif, static_nif, other_nif, source_nif] do
      File.mkdir_p!(Path.dirname(path))
      File.write!(path, "fixture")
    end

    assert {:ok, ["lib/turso_ex-0.1.0/priv/native/libturso_ex.so"]} =
             IosReleaseAssets.prune_host_turso_nif(root, "ios")

    refute File.exists?(turso_nif)
    assert File.exists?(static_nif)
    assert File.exists?(other_nif)
    assert File.exists?(source_nif)
  end

  test "non-iOS targets leave the release and source NIFs alone", %{root: root} do
    turso_nif = release_path(root, "turso_ex-0.1.0/priv/native/libturso_ex.so")
    File.mkdir_p!(Path.dirname(turso_nif))
    File.write!(turso_nif, "fixture")

    assert {:ok, []} = IosReleaseAssets.prune_host_turso_nif(root, "macos")
    assert File.exists?(turso_nif)
  end

  test "iOS apps without Turso keep other native assets and succeed", %{root: root} do
    other_nif = release_path(root, "some_dependency-1.0.0/priv/native/libother_ex.so")
    static_archive = release_path(root, "some_dependency-1.0.0/priv/native/libother_ex.a")
    File.mkdir_p!(Path.dirname(other_nif))
    File.write!(other_nif, "host NIF")
    File.write!(static_archive, "static archive")

    assert {:ok, []} = IosReleaseAssets.prune_host_turso_nif(root, "ios")
    assert File.read!(other_nif) == "host NIF"
    assert File.read!(static_archive) == "static archive"
  end

  test "iOS runner prunes after release creation and before packaging" do
    runner = Path.expand("../../priv/xcodegen/run_mix", __DIR__)
    script = File.read!(runner)
    release = :binary.match(script, "mix release --path ") |> elem(0)
    prune = :binary.match(script, "mix desktop.ios.release_assets --release-dir ") |> elem(0)
    archive = :binary.match(script, "zip -9r ") |> elem(0)

    assert release < prune
    assert prune < archive
  end

  test "iOS runner fails closed when the release-assets task is missing", %{root: root} do
    ios_dir = Path.join(root, "native/ios")
    app_dir = Path.join(ios_dir, "TemplateApp")
    archive = Path.join(app_dir, "app.zip")
    fake_bin = Path.join(root, "fake-bin")
    mix_log = Path.join(root, "mix-calls.log")
    zip_marker = Path.join(root, "zip-was-called")
    runner = Path.join(ios_dir, "run_mix")

    File.mkdir_p!(app_dir)
    File.mkdir_p!(fake_bin)
    File.write!(Path.join(root, "mix.exs"), "defmodule Fixture.MixProject do\nend\n")
    File.write!(archive, "previous valid app archive")
    File.cp!(Path.expand("../../priv/xcodegen/run_mix", __DIR__), runner)
    File.chmod!(runner, 0o755)

    write_executable!(
      Path.join(fake_bin, "mise"),
      "#!/bin/sh\nexit 0\n"
    )

    write_executable!(
      Path.join(fake_bin, "brew"),
      "#!/bin/sh\nexit 0\n"
    )

    write_executable!(
      Path.join(fake_bin, "mix"),
      """
      #!/usr/bin/env bash
      set -euo pipefail
      printf '%s|%s|%s\\n' "${MIX_ENV:-}" "${MIX_TARGET:-}" "$*" >> "$FAKE_MIX_LOG"
      if [ "$1" = "release" ]; then
        release_dir="$3"
        mkdir -p "$release_dir/lib/turso_ex-0.1.0/priv/native"
        printf 'host NIF' > "$release_dir/lib/turso_ex-0.1.0/priv/native/libturso_ex.so"
      elif [ "$1" = "desktop.ios.release_assets" ]; then
        echo 'The task desktop.ios.release_assets could not be found' >&2
        exit 1
      fi
      """
    )

    write_executable!(
      Path.join(fake_bin, "zip"),
      "#!/bin/sh\ntouch \"$ZIP_MARKER\"\nexit 90\n"
    )

    {output, status} =
      System.cmd("bash", [runner],
        cd: ios_dir,
        env: [
          {"PATH", Enum.join([fake_bin, "/usr/bin", "/bin", "/usr/sbin", "/sbin"], ":")},
          {"HOME", root},
          {"FAKE_MIX_LOG", mix_log},
          {"ZIP_MARKER", zip_marker}
        ],
        stderr_to_stdout: true
      )

    assert status != 0
    assert output =~ "The task desktop.ios.release_assets could not be found"
    assert File.read!(archive) == "previous valid app archive"
    refute File.exists?(zip_marker)

    calls = File.read!(mix_log) |> String.split("\n", trim: true)
    release_index = Enum.find_index(calls, &String.contains?(&1, "|release --path "))
    task_index = Enum.find_index(calls, &String.contains?(&1, "desktop.ios.release_assets"))

    assert is_integer(release_index)
    assert is_integer(task_index)
    assert release_index < task_index
    assert Enum.at(calls, task_index) =~ "dev|ios|desktop.ios.release_assets"
    assert Path.wildcard(Path.join(root, "_build/desktop-release-stage.*")) == []
  end

  test "preflights external and release-internal application symlinks before deleting anything",
       %{root: root} do
    for kind <- [:external, :internal] do
      release = Path.join(root, "#{kind}-release")
      release_lib = Path.join(release, "lib")
      regular_nif = release_path(release, "a_regular_app/priv/native/libturso_ex.so")
      app_link = Path.join(release_lib, "turso_ex-0.1.0")

      linked_target =
        if kind == :external do
          Path.join(root, "#{kind}-target")
        else
          Path.join(release_lib, "z_real_turso_app")
        end

      linked_nif = Path.join([linked_target, "priv", "native", "libturso_ex.so"])
      File.mkdir_p!(Path.dirname(regular_nif))
      File.write!(regular_nif, "regular app")
      File.mkdir_p!(Path.dirname(linked_nif))
      File.write!(linked_nif, "linked app")
      File.ln_s!(linked_target, app_link)

      assert {:error, {:symlink_component, :application, ^app_link}} =
               IosReleaseAssets.prune_host_turso_nif(release, "ios")

      assert File.read!(regular_nif) == "regular app"
      assert File.read!(linked_nif) == "linked app"
      assert {:ok, %File.Stat{type: :symlink}} = File.lstat(app_link)
    end
  end

  test "rejects symlinked priv/native ancestors and preserves their targets", %{root: root} do
    for {component, target_kind} <- [{"priv", :external}, {"native", :internal}] do
      release = Path.join(root, "#{component}-release")
      app_dir = release_path(release, "turso_ex-0.1.0")
      regular_nif = release_path(release, "a_regular_app/priv/native/libturso_ex.so")

      target_dir =
        if target_kind == :external do
          Path.join(root, "#{component}-outside")
        else
          Path.join(app_dir, "native-real")
        end

      link_path =
        if component == "native" do
          Path.join(app_dir, "priv/native")
        else
          Path.join(app_dir, "priv")
        end

      linked_nif =
        if component == "native" do
          Path.join(target_dir, "libturso_ex.so")
        else
          Path.join([target_dir, "native", "libturso_ex.so"])
        end

      File.mkdir_p!(Path.dirname(regular_nif))
      File.write!(regular_nif, "regular app")

      File.mkdir_p!(Path.dirname(linked_nif))

      File.write!(linked_nif, "linked target")

      File.mkdir_p!(Path.dirname(link_path))
      File.ln_s!(target_dir, link_path)

      assert {:error, {:symlink_component, expected_component, ^link_path}} =
               IosReleaseAssets.prune_host_turso_nif(release, "ios")

      assert expected_component == if(component == "priv", do: :priv, else: :native)
      assert File.read!(regular_nif) == "regular app"
      assert File.read!(linked_nif) == "linked target"
      assert {:ok, %File.Stat{type: :symlink}} = File.lstat(link_path)
    end
  end

  test "rejects a symlinked release root and lib directory", %{root: root} do
    real_release = Path.join(root, "real-release")
    root_link = Path.join(root, "release-link")
    real_nif = release_path(real_release, "turso_ex-0.1.0/priv/native/libturso_ex.so")
    File.mkdir_p!(Path.dirname(real_nif))
    File.write!(real_nif, "nif")
    File.ln_s!(real_release, root_link)

    assert {:error, {:symlink_component, :release_root, ^root_link}} =
             IosReleaseAssets.prune_host_turso_nif(root_link, "ios")

    assert File.read!(real_nif) == "nif"

    release_with_linked_lib = Path.join(root, "release-with-linked-lib")
    external_lib = Path.join(root, "external-lib")
    external_nif = release_path(external_lib, "turso_ex-0.1.0/priv/native/libturso_ex.so")
    File.mkdir_p!(release_with_linked_lib)
    File.mkdir_p!(Path.dirname(external_nif))
    File.write!(external_nif, "external lib")
    File.ln_s!(external_lib, Path.join(release_with_linked_lib, "lib"))

    assert {:error, {:symlink_component, :release_lib, _}} =
             IosReleaseAssets.prune_host_turso_nif(release_with_linked_lib, "ios")

    assert File.read!(external_nif) == "external lib"
  end

  test "rejects a symlinked Turso NIF file without unlinking it or its target", %{root: root} do
    release = Path.join(root, "file-link-release")
    nif_link = release_path(release, "turso_ex-0.1.0/priv/native/libturso_ex.so")
    external_nif = Path.join(root, "external-libturso_ex.so")
    File.mkdir_p!(Path.dirname(nif_link))
    File.write!(external_nif, "outside NIF")
    File.ln_s!(external_nif, nif_link)

    assert {:error, {:symlink_component, :turso_nif, ^nif_link}} =
             IosReleaseAssets.prune_host_turso_nif(release, "ios")

    assert File.read!(nif_link) == "outside NIF"
    assert File.read!(external_nif) == "outside NIF"
    assert {:ok, %File.Stat{type: :symlink}} = File.lstat(nif_link)
  end

  defp release_path(root, relative), do: Path.join([root, "lib", relative])

  defp write_executable!(path, contents) do
    File.write!(path, contents)
    File.chmod!(path, 0o755)
  end
end
