defmodule DesktopSetup.Devex.StatusTargetAdapterTest do
  use ExUnit.Case, async: false

  alias DesktopSetup.Devex.{
    RuntimeStatus,
    StatusBootstrapStore,
    StatusDiagnostic,
    StatusDevBundle,
    StatusTargetAdapter
  }

  @ios_target %{
    "os" => "ios",
    "device" => "C815636D-EC97-4443-8184-A35C80BAAF30",
    "app_id" => "com.example.desktopdevfixture"
  }
  @android_target %{
    "os" => "android",
    "device" => "fixture-serial",
    "app_id" => "com.example.desktopdevfixture"
  }
  @capability "AAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAA"

  test "stages under the iOS bundle Library HOME used by the native launcher" do
    scratch = DesktopSetup.Test.TempDir.create!("status-ios-fresh-container")
    container = Path.join(scratch, "container")
    bundle_path = Path.join(scratch, "bundle")
    File.mkdir_p!(container)

    assert {:ok, _bundle} =
             StatusDevBundle.build(bundle_path, bundle_attrs(@ios_target, "ios-simulator-arm64"))

    command = fn executable, args, _timeout ->
      case {executable, args} do
        {"xcrun", ["simctl", "get_app_container", device, app_id, "data"]} ->
          assert device == @ios_target["device"]
          assert app_id == @ios_target["app_id"]
          {:ok, 0, container}

        _ ->
          {:ok, 0, "launched"}
      end
    end

    callbacks = StatusTargetAdapter.callbacks(@ios_target, command: command)

    status_root =
      Path.join([container, "Library", @ios_target["app_id"], "desktop_dev", "status"])

    assert :ok = callbacks.stage.(bundle_path, bootstrap(@ios_target), @ios_target)
    assert File.regular?(Path.join(status_root, "manifest.json"))
    assert File.regular?(StatusBootstrapStore.bootstrap_path(status_root))
    assert {:ok, diagnostic} = StatusBootstrapStore.read_diagnostic(status_root)
    assert diagnostic["stage"] == "target_bootstrap"
    assert diagnostic["reason"] == "entrypoint_not_observed"
    assert diagnostic["source"] == "host"
    assert :ok = callbacks.cleanup.(@ios_target)
    refute File.exists?(Path.join(container, "Library"))
    assert File.ls!(container) == []

    File.rm_rf!(scratch)
  end

  test "iOS stages the verified bundle into the exact simulator app-private root and cleans only it" do
    scratch = DesktopSetup.Test.TempDir.create!("status-ios-adapter")
    container = Path.join(scratch, "container")
    bundle_path = Path.join(scratch, "bundle")
    desktop_dev = Path.join([container, "Library", @ios_target["app_id"], "desktop_dev"])
    sibling = Path.join(desktop_dev, "keep.txt")
    File.mkdir_p!(desktop_dev)
    File.write!(sibling, "preserve")

    assert {:ok, _bundle} =
             StatusDevBundle.build(bundle_path, bundle_attrs(@ios_target, "ios-simulator-arm64"))

    command = fn executable, args, _timeout ->
      case {executable, args} do
        {"xcrun", ["simctl", "get_app_container", device, app_id, "data"]} ->
          assert device == @ios_target["device"]
          assert app_id == @ios_target["app_id"]
          {:ok, 0, container}

        _ ->
          {:ok, 0, "launched"}
      end
    end

    callbacks = StatusTargetAdapter.callbacks(@ios_target, command: command)
    status_root = Path.join(desktop_dev, "status")

    assert :ok = callbacks.stage.(bundle_path, bootstrap(@ios_target), @ios_target)
    assert File.regular?(Path.join(status_root, "manifest.json"))
    assert File.regular?(StatusBootstrapStore.bootstrap_path(status_root))

    assert length(File.ls!(Path.join(status_root, "ebin"))) ==
             length(StatusDevBundle.support_modules())

    assert {:ok, diagnostic} = callbacks.diagnostic.(@ios_target)
    assert diagnostic["reason"] == "entrypoint_not_observed"
    assert diagnostic["observation"] == "marker_read"

    assert :ok = callbacks.launch.(@ios_target)
    assert :ok = callbacks.cleanup.(@ios_target)
    refute File.exists?(status_root)
    assert File.read!(sibling) == "preserve"

    File.rm_rf!(scratch)
  end

  test "iOS cleanup keeps app data created in a new parent after removing the status root" do
    scratch = DesktopSetup.Test.TempDir.create!("status-ios-parent-app-data")
    container = Path.join(scratch, "container")
    bundle_path = Path.join(scratch, "bundle")
    File.mkdir_p!(container)

    assert {:ok, _bundle} =
             StatusDevBundle.build(bundle_path, bundle_attrs(@ios_target, "ios-simulator-arm64"))

    command = fn "xcrun", ["simctl", "get_app_container", _device, _app_id, "data"], _timeout ->
      {:ok, 0, container}
    end

    callbacks = StatusTargetAdapter.callbacks(@ios_target, command: command)
    app_home = Path.join([container, "Library", @ios_target["app_id"]])
    status_root = Path.join([app_home, "desktop_dev", "status"])
    app_data = Path.join(app_home, "app-data")

    assert :ok = callbacks.stage.(bundle_path, bootstrap(@ios_target), @ios_target)
    File.write!(app_data, "preserve")

    assert :ok = callbacks.cleanup.(@ios_target)
    refute File.exists?(status_root)
    assert File.read!(app_data) == "preserve"

    File.rm_rf!(scratch)
  end

  test "iOS ignores a diagnostic if the staged status root device/inode changes" do
    scratch = DesktopSetup.Test.TempDir.create!("status-ios-replaced-root")
    container = Path.join(scratch, "container")
    bundle_path = Path.join(scratch, "bundle")
    File.mkdir_p!(container)

    assert {:ok, _bundle} =
             StatusDevBundle.build(bundle_path, bundle_attrs(@ios_target, "ios-simulator-arm64"))

    command = fn "xcrun", ["simctl", "get_app_container", _device, _app_id, "data"], _timeout ->
      {:ok, 0, container}
    end

    callbacks = StatusTargetAdapter.callbacks(@ios_target, command: command)

    status_root =
      Path.join([container, "Library", @ios_target["app_id"], "desktop_dev", "status"])

    assert :ok = callbacks.stage.(bundle_path, bootstrap(@ios_target), @ios_target)

    replaced_root = Path.join(scratch, "replaced-status-root")
    assert :ok = File.rename(status_root, replaced_root)
    assert :ok = File.mkdir(status_root)

    assert :ok =
             StatusBootstrapStore.write_diagnostic(
               status_root,
               :tls_handshake,
               :complete,
               :target
             )

    assert {:ok,
            %{
              "stage" => "target_diagnostic",
              "reason" => "ownership_mismatch",
              "source" => "host",
              "observation" => "ownership_mismatch"
            }} = callbacks.diagnostic.(@ios_target)

    assert {:error, :status_root_unconfirmed} = callbacks.cleanup.(@ios_target)
    assert {:ok, diagnostic} = StatusBootstrapStore.read_diagnostic(status_root)
    assert diagnostic["stage"] == "tls_handshake"
    File.rm_rf!(scratch)
  end

  test "iOS cleanup reports an owned parent identity change separately from root removal" do
    scratch = DesktopSetup.Test.TempDir.create!("status-ios-replaced-parent")
    container = Path.join(scratch, "container")
    bundle_path = Path.join(scratch, "bundle")
    File.mkdir_p!(container)

    assert {:ok, _bundle} =
             StatusDevBundle.build(bundle_path, bundle_attrs(@ios_target, "ios-simulator-arm64"))

    command = fn "xcrun", ["simctl", "get_app_container", _device, _app_id, "data"], _timeout ->
      {:ok, 0, container}
    end

    callbacks = StatusTargetAdapter.callbacks(@ios_target, command: command)
    desktop_dev = Path.join([container, "Library", @ios_target["app_id"], "desktop_dev"])
    outside = Path.join(scratch, "replacement")

    assert :ok = callbacks.stage.(bundle_path, bootstrap(@ios_target), @ios_target)
    File.mkdir!(outside)
    File.rename!(desktop_dev, Path.join(scratch, "original-desktop-dev"))
    File.ln_s!(outside, desktop_dev)

    assert {:error, :owned_parent_unconfirmed} = callbacks.cleanup.(@ios_target)
    assert {:ok, %File.Stat{type: :symlink}} = File.lstat(desktop_dev)
    assert File.ls!(outside) == []

    File.rm_rf!(scratch)
  end

  test "iOS cleanup removes the same owned root under a replaced real parent and preserves that parent" do
    scratch = DesktopSetup.Test.TempDir.create!("status-ios-moved-root")
    container = Path.join(scratch, "container")
    bundle_path = Path.join(scratch, "bundle")
    File.mkdir_p!(container)

    assert {:ok, _bundle} =
             StatusDevBundle.build(bundle_path, bundle_attrs(@ios_target, "ios-simulator-arm64"))

    command = fn "xcrun", ["simctl", "get_app_container", _device, _app_id, "data"], _timeout ->
      {:ok, 0, container}
    end

    callbacks = StatusTargetAdapter.callbacks(@ios_target, command: command)
    desktop_dev = Path.join([container, "Library", @ios_target["app_id"], "desktop_dev"])
    old_desktop_dev = Path.join(scratch, "old-desktop-dev")
    status_root = Path.join(desktop_dev, "status")

    assert :ok = callbacks.stage.(bundle_path, bootstrap(@ios_target), @ios_target)
    File.rename!(desktop_dev, old_desktop_dev)
    File.mkdir!(desktop_dev)
    File.rename!(Path.join(old_desktop_dev, "status"), status_root)

    assert :ok = callbacks.cleanup.(@ios_target)
    refute File.exists?(status_root)
    assert File.dir?(desktop_dev)

    File.rm_rf!(scratch)
  end

  test "reports an absent iOS status root separately from an unread entrypoint marker" do
    scratch = DesktopSetup.Test.TempDir.create!("status-ios-missing-root")
    container = Path.join(scratch, "container")
    bundle_path = Path.join(scratch, "bundle")
    File.mkdir_p!(container)

    assert {:ok, _bundle} =
             StatusDevBundle.build(bundle_path, bundle_attrs(@ios_target, "ios-simulator-arm64"))

    command = fn "xcrun", ["simctl", "get_app_container", _device, _app_id, "data"], _timeout ->
      {:ok, 0, container}
    end

    callbacks = StatusTargetAdapter.callbacks(@ios_target, command: command)

    status_root =
      Path.join([container, "Library", @ios_target["app_id"], "desktop_dev", "status"])

    assert :ok = callbacks.stage.(bundle_path, bootstrap(@ios_target), @ios_target)
    File.rm_rf!(status_root)

    assert {:ok,
            %{
              "stage" => "target_diagnostic",
              "reason" => "root_missing",
              "source" => "host",
              "observation" => "root_missing"
            }} = callbacks.diagnostic.(@ios_target)

    assert :ok = callbacks.cleanup.(@ios_target)
    File.rm_rf!(scratch)
  end

  test "reports an invalid iOS diagnostic marker without reading it" do
    scratch = DesktopSetup.Test.TempDir.create!("status-ios-invalid-marker")
    container = Path.join(scratch, "container")
    bundle_path = Path.join(scratch, "bundle")
    File.mkdir_p!(container)

    assert {:ok, _bundle} =
             StatusDevBundle.build(bundle_path, bundle_attrs(@ios_target, "ios-simulator-arm64"))

    command = fn "xcrun", ["simctl", "get_app_container", _device, _app_id, "data"], _timeout ->
      {:ok, 0, container}
    end

    callbacks = StatusTargetAdapter.callbacks(@ios_target, command: command)

    status_root =
      Path.join([container, "Library", @ios_target["app_id"], "desktop_dev", "status"])

    assert :ok = callbacks.stage.(bundle_path, bootstrap(@ios_target), @ios_target)
    diagnostic_path = StatusBootstrapStore.diagnostic_path(status_root)
    assert :ok = File.rm(diagnostic_path)

    assert {:ok,
            %{
              "stage" => "target_diagnostic",
              "reason" => "marker_missing",
              "source" => "host",
              "observation" => "marker_missing"
            }} = callbacks.diagnostic.(@ios_target)

    File.mkdir!(diagnostic_path)

    assert {:ok,
            %{
              "stage" => "target_diagnostic",
              "reason" => "marker_invalid",
              "source" => "host",
              "observation" => "marker_invalid"
            }} = callbacks.diagnostic.(@ios_target)

    assert :ok = callbacks.cleanup.(@ios_target)
    File.rm_rf!(scratch)
  end

  test "rejects and retains a pre-existing iOS status root" do
    scratch = DesktopSetup.Test.TempDir.create!("status-ios-preexisting-root")
    container = Path.join(scratch, "container")
    desktop_dev = Path.join([container, "Library", @ios_target["app_id"], "desktop_dev"])
    status_root = Path.join(desktop_dev, "status")
    sentinel = Path.join(status_root, "keep.txt")
    bundle_path = Path.join(scratch, "bundle")
    File.mkdir_p!(status_root)
    File.write!(sentinel, "existing status data")

    assert {:ok, _bundle} =
             StatusDevBundle.build(bundle_path, bundle_attrs(@ios_target, "ios-simulator-arm64"))

    command = fn "xcrun", ["simctl", "get_app_container", device, app_id, "data"], _timeout ->
      assert device == @ios_target["device"]
      assert app_id == @ios_target["app_id"]
      {:ok, 0, container}
    end

    callbacks = StatusTargetAdapter.callbacks(@ios_target, command: command)

    assert {:error, :status_stage_failed} =
             callbacks.stage.(bundle_path, bootstrap(@ios_target), @ios_target)

    assert :ok = callbacks.cleanup.(@ios_target)
    assert File.read!(sentinel) == "existing status data"
    assert File.ls!(status_root) == ["keep.txt"]

    File.rm_rf!(scratch)
  end

  test "rejects a symlinked iOS desktop_dev parent without writing through it" do
    scratch = DesktopSetup.Test.TempDir.create!("status-ios-symlink-parent")
    container = Path.join(scratch, "container")
    library_home = Path.join([container, "Library", @ios_target["app_id"]])
    desktop_dev = Path.join(library_home, "desktop_dev")
    outside = Path.join(scratch, "outside")
    bundle_path = Path.join(scratch, "bundle")
    File.mkdir_p!(library_home)
    File.mkdir!(outside)
    File.ln_s!(outside, desktop_dev)

    assert {:ok, _bundle} =
             StatusDevBundle.build(bundle_path, bundle_attrs(@ios_target, "ios-simulator-arm64"))

    command = fn "xcrun", ["simctl", "get_app_container", device, app_id, "data"], _timeout ->
      assert device == @ios_target["device"]
      assert app_id == @ios_target["app_id"]
      {:ok, 0, container}
    end

    callbacks = StatusTargetAdapter.callbacks(@ios_target, command: command)

    assert {:error, :status_stage_failed} =
             callbacks.stage.(bundle_path, bootstrap(@ios_target), @ios_target)

    assert :ok = callbacks.cleanup.(@ios_target)
    assert {:ok, %File.Stat{type: :symlink}} = File.lstat(desktop_dev)
    assert File.ls!(outside) == []

    File.rm_rf!(scratch)
  end

  test "rolls back the fresh iOS status root and owned parents after a rejected bootstrap" do
    scratch = DesktopSetup.Test.TempDir.create!("status-ios-parent-rollback")
    container = Path.join(scratch, "container")
    bundle_path = Path.join(scratch, "bundle")
    File.mkdir_p!(container)

    assert {:ok, _bundle} =
             StatusDevBundle.build(bundle_path, bundle_attrs(@ios_target, "ios-simulator-arm64"))

    command = fn "xcrun", ["simctl", "get_app_container", _device, _app_id, "data"], _timeout ->
      {:ok, 0, container}
    end

    callbacks = StatusTargetAdapter.callbacks(@ios_target, command: command)
    invalid_bootstrap = Map.put(bootstrap(@ios_target), "capability", "invalid")

    assert {:error, :status_stage_failed} =
             callbacks.stage.(bundle_path, invalid_bootstrap, @ios_target)

    assert :ok = callbacks.cleanup.(@ios_target)
    refute File.exists?(Path.join(container, "Library"))

    File.rm_rf!(scratch)
  end

  test "Android stages bounded bytes over adb stdin and removes its exact app-private tree" do
    scratch = DesktopSetup.Test.TempDir.create!("status-android-adapter")
    bundle_path = Path.join(scratch, "bundle")

    assert {:ok, _bundle} =
             StatusDevBundle.build(
               bundle_path,
               bundle_attrs(@android_target, "android-arm64-v8a")
             )

    parent = self()

    command = fn "adb", args, timeout ->
      send(parent, {:adb_args, args})

      cond do
        List.last(args) == "pwd" ->
          {:ok, 0, "/data/user/0/#{@android_target["app_id"]}\n"}

        "cat" in args ->
          send(parent, {:diagnostic_read_timeout, timeout})

          diagnostic =
            StatusDiagnostic.new(:target_bootstrap, :entrypoint_not_observed, :host)
            |> :json.encode()
            |> IO.iodata_to_binary()

          diagnostic =
            cond do
              Process.get(:desktop_status_malformed_fixture) ->
                "{"

              Process.get(:desktop_status_oversized_fixture) ->
                diagnostic <> String.duplicate(" ", StatusDiagnostic.max_bytes())

              true ->
                diagnostic
            end

          {:ok, 0, diagnostic}

        true ->
          {:ok, 0, "0"}
      end
    end

    stream = fn "adb", args, bytes, _cwd ->
      refute Enum.any?(args, &(&1 == @capability))

      assert Enum.any?(
               args,
               &String.contains?(
                 &1,
                 "/data/user/0/com.example.desktopdevfixture/files/desktop_dev/status"
               )
             )

      assert Enum.any?(args, &String.contains?(&1, "head -c #{byte_size(bytes)}"))
      send(parent, {:streamed, byte_size(bytes)})
      :ok
    end

    callbacks =
      StatusTargetAdapter.callbacks(@android_target,
        command: command,
        stream: stream,
        cwd: scratch
      )

    assert :ok = callbacks.stage.(bundle_path, bootstrap(@android_target), @android_target)

    assert {:ok, %{"reason" => "entrypoint_not_observed", "observation" => "marker_read"}} =
             callbacks.diagnostic.(@android_target)

    assert_received {:diagnostic_read_timeout, 2}

    Process.put(:desktop_status_malformed_fixture, true)

    assert {:ok,
            %{
              "stage" => "target_diagnostic",
              "reason" => "marker_invalid",
              "source" => "host",
              "observation" => "marker_invalid"
            }} = callbacks.diagnostic.(@android_target)

    Process.delete(:desktop_status_malformed_fixture)
    assert_received {:diagnostic_read_timeout, 2}

    Process.put(:desktop_status_oversized_fixture, true)

    assert {:ok,
            %{
              "stage" => "target_diagnostic",
              "reason" => "marker_read_failed",
              "source" => "host",
              "observation" => "marker_read_failed"
            }} = callbacks.diagnostic.(@android_target)

    Process.delete(:desktop_status_oversized_fixture)

    assert_received {:diagnostic_read_timeout, 2}
    assert :ok = callbacks.launch.(@android_target)
    assert :ok = callbacks.cleanup.(@android_target)

    assert_received {:adb_args,
                     [
                       "-s",
                       "fixture-serial",
                       "shell",
                       "-T",
                       "run-as",
                       "com.example.desktopdevfixture",
                       "pwd"
                     ]}

    streamed = collect_streamed([])
    assert length(streamed) == length(StatusDevBundle.support_modules()) + 3
    assert Enum.all?(streamed, &(&1 in 1..StatusDevBundle.max_module_bytes()))

    File.rm_rf!(scratch)
  end

  test "rejects a callback invocation for a different target without running commands" do
    command = fn _executable, _args, _timeout -> flunk("unexpected command") end
    callbacks = StatusTargetAdapter.callbacks(@ios_target, command: command)

    assert {:error, :status_target_mismatch} = callbacks.launch.(@android_target)
    assert {:error, :status_target_mismatch} = callbacks.cleanup.(@android_target)
  end

  defp collect_streamed(acc) do
    receive do
      {:streamed, size} -> collect_streamed([size | acc])
      {:adb_args, _args} -> collect_streamed(acc)
    after
      0 -> Enum.reverse(acc)
    end
  end

  defp bundle_attrs(target, arch) do
    %{
      target: target,
      target_arch: arch,
      app: :desktop_setup,
      app_version: "0.2.0",
      app_build_id: String.duplicate("b", 64),
      runtime_profile: %{"database" => "none", "nifs" => "none"},
      status_module_allowlist: [RuntimeStatus]
    }
  end

  defp bootstrap(target) do
    now = DateTime.utc_now()

    %{
      "schema_version" => 1,
      "operation" => "status",
      "target" => target,
      "endpoint" => %{
        "scheme" => "https",
        "host" => "127.0.0.1",
        "port" => 43_121,
        "path" => "/v1/status"
      },
      "server_certificate_sha256" => String.duplicate("a", 64),
      "capability" => @capability,
      "issued_at" => DateTime.to_iso8601(now),
      "expires_at" => DateTime.add(now, 60, :second) |> DateTime.to_iso8601()
    }
  end
end
