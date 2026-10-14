defmodule DesktopSetup.Devex.StatusHostSessionOpenFailureListener do
  def open(0, _ssl_options) do
    send(Process.get(:desktop_status_host_early_failure_parent), :listener_open_attempted)
    {:error, :fixture_open_failure}
  end

  def open_detailed(0, ssl_options) do
    case open(0, ssl_options) do
      {:error, _reason} ->
        {:error, :status_listener_unavailable,
         Process.get(:desktop_status_open_cleanup_state, :unconfirmed)}
    end
  end

  def serve_once(_listener, _adapter_options, _timeout_ms, _now) do
    send(Process.get(:desktop_status_host_early_failure_parent), :listener_serve_attempted)
    {:error, :unexpected_listener_serve}
  end

  def close(_listener) do
    send(Process.get(:desktop_status_host_early_failure_parent), :listener_close_attempted)
    :ok
  end
end

defmodule DesktopSetup.Devex.StatusHostSessionEarlyFailureTest do
  use ExUnit.Case, async: false

  alias DesktopSetup.Devex.{RuntimeStatus, StatusDevBundle, StatusHostSession}
  alias Mix.Tasks.Desktop.Dev.Status

  @now ~U[2026-10-06 12:00:00Z]
  @bundle_target %{
    "os" => "ios",
    "device" => "fixture-device",
    "app_id" => "com.example.hostsessionfixture"
  }
  @build_id String.duplicate("c", 64)

  test "bundle target mismatch returns preflight and starts neither listener nor target callbacks" do
    root = DesktopSetup.Test.TempDir.create!("desktop-status-preflight-mismatch")
    bundle_path = Path.join(root, "status-bundle")
    assert {:ok, _bundle} = StatusDevBundle.build(bundle_path, bundle_attrs())

    Process.put(:desktop_status_host_early_failure_parent, self())

    options =
      session_options(bundle_path)
      |> Map.put(:target, %{
        "os" => "ios",
        "device" => "different-fixture-device",
        "app_id" => @bundle_target["app_id"]
      })

    assert {:error,
            %{
              "stage" => "preflight",
              "reason" => "bundle_config_invalid",
              "source" => "host"
            }} = StatusHostSession.run(options, @now)

    refute_receive :listener_open_attempted
    refute_receive :target_callback_attempted

    Process.delete(:desktop_status_host_early_failure_parent)
    File.rm_rf!(root)
  end

  test "listener open failure stays unconfirmed while target files remain not started" do
    root = DesktopSetup.Test.TempDir.create!("desktop-status-listener-open-failure")
    bundle_path = Path.join(root, "status-bundle")
    assert {:ok, _bundle} = StatusDevBundle.build(bundle_path, bundle_attrs())
    parent = self()
    Process.put(:desktop_status_host_early_failure_parent, parent)

    callbacks = %{
      stage: fn _, _, _ ->
        send(parent, :target_callback_attempted)
        :ok
      end,
      launch: fn _ ->
        send(parent, :target_callback_attempted)
        :ok
      end,
      cleanup: fn _ ->
        send(parent, :target_callback_attempted)
        :ok
      end
    }

    adapters = %{
      listener_module: DesktopSetup.Devex.StatusHostSessionOpenFailureListener,
      start_replay_guard: fn -> {:ok, self()} end,
      stop_replay_guard: fn _guard -> :ok end,
      cleanup_credentials: fn _credentials -> :ok end
    }

    credentials = %{
      certificate_der: "fixture-cert",
      capability: "fixture-capability",
      ssl_options: []
    }

    assert {:error,
            {:status_failure,
             %{
               failure_code: :cleanup_unconfirmed,
               diagnostic: %{
                 "stage" => "host_listener",
                 "reason" => "open_failed",
                 "source" => "host"
               },
               cleanup: %{
                 host_listener: :unconfirmed,
                 target_files: :not_started,
                 replay_guard: :complete,
                 credentials: :complete
               }
             }}} =
             Status.run_session(
               @bundle_target,
               bundle_path,
               credentials,
               callbacks,
               adapters
             )

    assert_receive :listener_open_attempted
    refute_receive :listener_serve_attempted
    refute_receive :listener_close_attempted
    refute_receive :target_callback_attempted

    Process.delete(:desktop_status_host_early_failure_parent)
    File.rm_rf!(root)
  end

  test "a detailed listener open error with no socket is a resolved failure" do
    root = DesktopSetup.Test.TempDir.create!("desktop-status-listener-not-started")
    bundle_path = Path.join(root, "status-bundle")
    assert {:ok, _bundle} = StatusDevBundle.build(bundle_path, bundle_attrs())
    parent = self()
    Process.put(:desktop_status_host_early_failure_parent, parent)
    Process.put(:desktop_status_open_cleanup_state, :not_started)

    callbacks = %{
      stage: fn _, _, _ -> flunk("target staging must not start") end,
      launch: fn _ -> flunk("target launch must not start") end,
      cleanup: fn _ -> flunk("target cleanup must not start") end
    }

    adapters = %{
      listener_module: DesktopSetup.Devex.StatusHostSessionOpenFailureListener,
      start_replay_guard: fn -> {:ok, self()} end,
      stop_replay_guard: fn _guard -> :ok end,
      cleanup_credentials: fn _credentials -> :ok end
    }

    credentials = %{
      certificate_der: "fixture-cert",
      capability: "fixture-capability",
      ssl_options: []
    }

    assert {:error,
            {:status_failure,
             %{
               failure_code: :status_exchange_failed,
               diagnostic: %{
                 "stage" => "host_listener",
                 "reason" => "open_failed",
                 "source" => "host"
               },
               cleanup: %{
                 host_listener: :not_started,
                 target_files: :not_started,
                 replay_guard: :complete,
                 credentials: :complete
               }
             }}} =
             Status.run_session(@bundle_target, bundle_path, credentials, callbacks, adapters)

    assert_receive :listener_open_attempted
    refute_receive :listener_serve_attempted
    refute_receive :listener_close_attempted
    Process.delete(:desktop_status_host_early_failure_parent)
    Process.delete(:desktop_status_open_cleanup_state)
    File.rm_rf!(root)
  end

  defp session_options(bundle_path) do
    parent = self()

    %{
      confirmed_target_access: true,
      target: @bundle_target,
      bundle_path: bundle_path,
      certificate_der: "fixture-certificate",
      capability: "fixture-capability",
      ssl_options: [],
      replay_guard: self(),
      audit: fn _ -> :ok end,
      listener_module: DesktopSetup.Devex.StatusHostSessionOpenFailureListener,
      stage: fn _, _, _ ->
        send(parent, :target_callback_attempted)
        :ok
      end,
      launch: fn _ ->
        send(parent, :target_callback_attempted)
        :ok
      end,
      cleanup: fn _ ->
        send(parent, :target_callback_attempted)
        :ok
      end
    }
  end

  defp bundle_attrs do
    %{
      target: @bundle_target,
      target_arch: "ios-simulator-arm64",
      app: :desktop_setup,
      app_version: "0.2.0",
      app_build_id: @build_id,
      runtime_profile: %{"database" => "none", "nifs" => "none"},
      status_module_allowlist: [RuntimeStatus]
    }
  end
end
