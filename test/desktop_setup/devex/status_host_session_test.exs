defmodule DesktopSetup.Test.FakeStatusHostListener do
  alias DesktopSetup.Devex.{RuntimeStatus, StatusAdapter, StatusBootstrapStore, StatusClient}

  def open(0, _ssl_options), do: {:ok, %{port: 43_121}}

  def serve_once(_listener, adapter_options, _timeout_ms, now) do
    case Process.get(:desktop_status_host_session_fixture_reply) do
      {:error, reason} ->
        {:error, reason}

      {:response, response} ->
        {:ok, response}

      nil ->
        serve_fixture_exchange(adapter_options, now)
    end
  end

  defp serve_fixture_exchange(adapter_options, now) do
    ctx = Process.get(:desktop_status_host_session_test)

    with {:ok, bootstrap} <- StatusBootstrapStore.consume(ctx.bundle_path, ctx.target, now),
         {:ok, snapshot} <- RuntimeStatus.capture(ctx.app, ctx.target, ctx.runtime_config),
         {:ok, result} <-
           StatusClient.fetch(
             bootstrap,
             ctx.target,
             snapshot,
             transport(adapter_options, now),
             now
           ) do
      {:ok, %{status: 200, body: :json.encode(result) |> IO.iodata_to_binary()}}
    else
      _ -> {:error, :fixture_exchange_failed}
    end
  end

  def close(_listener) do
    send(Process.get(:desktop_status_host_session_test).parent, :listener_closed)
    :ok
  end

  defp transport(adapter_options, now) do
    %{
      request: fn request ->
        uri = URI.parse(request.url)

        response =
          StatusAdapter.handle(
            %{
              method: "GET",
              path: uri.path,
              headers: [{"host", "#{uri.host}:#{uri.port}"} | request.headers],
              body: ""
            },
            adapter_options,
            now
          )

        {:ok,
         %{
           status: response.status,
           headers: response.headers,
           body: response.body,
           peer_certificate_sha256: request.tls.server_certificate_sha256,
           effective_url: request.url,
           redirect_count: 0
         }}
      end,
      close: fn -> :ok end
    }
  end
end

defmodule DesktopSetup.Devex.StatusHostSessionTest do
  use ExUnit.Case, async: false

  alias DesktopSetup.Devex.{
    ReplayGuard,
    RuntimeStatus,
    StatusBootstrapStore,
    StatusDiagnostic,
    StatusDevBundle,
    StatusHostSession
  }

  @now ~U[2026-10-06 12:00:00Z]
  @target %{
    "os" => "ios",
    "device" => "C815636D-EC97-4443-8184-A35C80BAAF30",
    "app_id" => "com.example.desktopdevfixture"
  }
  @build_id String.duplicate("b", 64)

  test "bundles an actual host BEAM snapshot through one-shot bootstrap and closes the host lifecycle" do
    root = DesktopSetup.Test.TempDir.create!("desktop-status-session")
    bundle_path = Path.join(root, "status-bundle")
    runtime_config = runtime_config()

    assert {:ok, _bundle} = StatusDevBundle.build(bundle_path, bundle_attrs())
    assert {:ok, replay_guard} = ReplayGuard.start_link()
    parent = self()

    Process.put(:desktop_status_host_session_test, %{
      parent: parent,
      bundle_path: bundle_path,
      target: @target,
      app: :desktop_setup,
      runtime_config: runtime_config
    })

    Process.put(
      :desktop_status_target_diagnostic,
      StatusDiagnostic.new(:response_validation, :complete, :target)
    )

    options = session_options(bundle_path, replay_guard, parent)
    assert {:ok, status} = StatusHostSession.run(options, @now)
    Process.delete(:desktop_status_host_session_test)
    Process.delete(:desktop_status_target_diagnostic)

    assert status["status"] == "success"
    assert status["target"] == @target
    assert status["runtime_identity"]["otp_release"] == System.otp_release()
    assert status["runtime_status"]["app_build_id"] == @build_id
    assert status["runtime_status"]["loaded_module_count"] > 0
    assert is_integer(status["vm_metrics"]["memory_bytes"]["total"])
    assert is_integer(status["vm_metrics"]["process_count"])
    refute inspect(status) =~ String.duplicate("A", 43)
    refute Map.has_key?(status, "environment")
    refute Map.has_key?(status["vm_metrics"], "process_names")
    refute Map.has_key?(status["vm_metrics"], "pids")
    refute Map.has_key?(status, "cookie")

    refute File.exists?(StatusBootstrapStore.bootstrap_path(bundle_path))
    assert_receive :staged
    assert_receive :launched
    assert_receive :listener_closed
    assert_receive :diagnostic_read
    assert_receive :target_cleaned

    GenServer.stop(replay_guard)
    File.rm_rf(root)
  end

  test "cleans up listener and app-private files after target launch failure" do
    root = DesktopSetup.Test.TempDir.create!("desktop-status-session-failure")
    bundle_path = Path.join(root, "status-bundle")
    assert {:ok, bundle} = StatusDevBundle.build(bundle_path, bundle_attrs())
    assert {:ok, replay_guard} = ReplayGuard.start_link()
    parent = self()

    Process.put(:desktop_status_host_session_test, %{
      parent: parent,
      bundle_path: bundle_path,
      target: @target,
      app: :desktop_setup,
      runtime_config: runtime_config()
    })

    options =
      session_options(bundle_path, replay_guard, parent)
      |> Map.put(:launch, fn _target -> {:error, :fixture_failure} end)

    assert {:error,
            {:status_exchange_failed,
             %{"stage" => "target_launch", "reason" => "launch_failed", "source" => "host"}}} =
             StatusHostSession.run(options, @now)

    Process.delete(:desktop_status_host_session_test)

    assert_receive :staged
    assert_receive :listener_closed
    assert_receive :diagnostic_read
    assert_receive :target_cleaned
    refute File.exists?(StatusBootstrapStore.bootstrap_path(bundle.path))

    GenServer.stop(replay_guard)
    File.rm_rf(root)
  end

  test "waits for target response completion marker before cleanup after a successful exchange" do
    root = DesktopSetup.Test.TempDir.create!("desktop-status-session-response-marker")
    bundle_path = Path.join(root, "status-bundle")
    assert {:ok, _bundle} = StatusDevBundle.build(bundle_path, bundle_attrs())
    assert {:ok, replay_guard} = ReplayGuard.start_link()
    parent = self()

    Process.put(:desktop_status_host_session_test, %{
      parent: parent,
      bundle_path: bundle_path,
      target: @target,
      app: :desktop_setup,
      runtime_config: runtime_config()
    })

    intermediate = StatusDiagnostic.new(:vm_capture, :started, :target)
    complete = StatusDiagnostic.new(:response_validation, :complete, :target)

    options =
      session_options(bundle_path, replay_guard, parent)
      |> Map.put(:diagnostic, fn target ->
        assert target == @target
        count = Process.get(:desktop_status_response_marker_reads, 0) + 1
        Process.put(:desktop_status_response_marker_reads, count)
        send(parent, {:response_marker_read, count})
        {:ok, if(count == 1, do: intermediate, else: complete)}
      end)
      |> Map.put(:cleanup, fn target ->
        assert target == @target
        assert Process.get(:desktop_status_response_marker_reads) == 3
        send(parent, :target_cleaned_after_response_marker)
        :ok
      end)

    assert {:ok, status} = StatusHostSession.run(options, @now)
    Process.delete(:desktop_status_host_session_test)
    Process.delete(:desktop_status_response_marker_reads)

    assert status["status"] == "success"
    assert_receive {:response_marker_read, 1}
    assert_receive {:response_marker_read, 2}
    assert_receive {:response_marker_read, 3}
    assert_receive :listener_closed
    assert_receive :target_cleaned_after_response_marker

    GenServer.stop(replay_guard)
    File.rm_rf(root)
  end

  test "fails closed and still cleans up when target response marker never completes" do
    root = DesktopSetup.Test.TempDir.create!("desktop-status-session-response-marker-timeout")
    bundle_path = Path.join(root, "status-bundle")
    assert {:ok, _bundle} = StatusDevBundle.build(bundle_path, bundle_attrs())
    assert {:ok, replay_guard} = ReplayGuard.start_link()
    parent = self()

    Process.put(:desktop_status_host_session_test, %{
      parent: parent,
      bundle_path: bundle_path,
      target: @target,
      app: :desktop_setup,
      runtime_config: runtime_config()
    })

    options =
      session_options(bundle_path, replay_guard, parent)
      |> Map.put(:diagnostic, fn target ->
        assert target == @target
        send(parent, :response_marker_unavailable)
        {:error, :diagnostic_unavailable}
      end)

    assert {:error,
            {:status_exchange_failed,
             %{
               "stage" => "target_diagnostic",
               "reason" => "marker_missing",
               "source" => "host"
             }}} = StatusHostSession.run(options, @now)

    Process.delete(:desktop_status_host_session_test)
    assert_receive :listener_closed
    assert_receive :response_marker_unavailable
    assert_receive :target_cleaned

    GenServer.stop(replay_guard)
    File.rm_rf(root)
  end

  test "fails closed after a successful exchange when no target diagnostic adapter exists" do
    root = DesktopSetup.Test.TempDir.create!("desktop-status-session-no-diagnostic-adapter")
    bundle_path = Path.join(root, "status-bundle")
    assert {:ok, _bundle} = StatusDevBundle.build(bundle_path, bundle_attrs())
    assert {:ok, replay_guard} = ReplayGuard.start_link()
    parent = self()

    Process.put(:desktop_status_host_session_test, %{
      parent: parent,
      bundle_path: bundle_path,
      target: @target,
      app: :desktop_setup,
      runtime_config: runtime_config()
    })

    options = session_options(bundle_path, replay_guard, parent) |> Map.delete(:diagnostic)

    assert {:error,
            {:status_exchange_failed,
             %{
               "stage" => "target_diagnostic",
               "reason" => "marker_missing",
               "source" => "host"
             }}} = StatusHostSession.run(options, @now)

    Process.delete(:desktop_status_host_session_test)
    assert_receive :listener_closed
    assert_receive :target_cleaned

    GenServer.stop(replay_guard)
    File.rm_rf(root)
  end

  test "prefers a safe target-side TLS diagnostic after a one-shot timeout" do
    root = DesktopSetup.Test.TempDir.create!("desktop-status-session-timeout")
    bundle_path = Path.join(root, "status-bundle")
    assert {:ok, _bundle} = StatusDevBundle.build(bundle_path, bundle_attrs())
    assert {:ok, replay_guard} = ReplayGuard.start_link()
    parent = self()

    Process.put(:desktop_status_host_session_test, %{
      parent: parent,
      bundle_path: bundle_path,
      target: @target,
      app: :desktop_setup,
      runtime_config: runtime_config()
    })

    Process.put(:desktop_status_host_session_fixture_reply, {:error, :target_request_timeout})

    target_diagnostic = StatusDiagnostic.new(:tls_handshake, :connection_failed, :target)
    Process.put(:desktop_status_target_diagnostic, target_diagnostic)

    options = session_options(bundle_path, replay_guard, parent)

    assert {:error, {:status_exchange_failed, ^target_diagnostic}} =
             StatusHostSession.run(options, @now)

    Process.delete(:desktop_status_host_session_test)
    Process.delete(:desktop_status_host_session_fixture_reply)
    Process.delete(:desktop_status_target_diagnostic)
    assert_receive :staged
    assert_receive :launched
    assert_receive :listener_closed
    assert_receive :diagnostic_read
    assert_receive :target_cleaned

    GenServer.stop(replay_guard)
    File.rm_rf(root)
  end

  test "reports target cleanup failure instead of claiming the session was closed" do
    root = DesktopSetup.Test.TempDir.create!("desktop-status-cleanup-failure")
    bundle_path = Path.join(root, "status-bundle")
    assert {:ok, _bundle} = StatusDevBundle.build(bundle_path, bundle_attrs())
    assert {:ok, replay_guard} = ReplayGuard.start_link()
    parent = self()

    Process.put(:desktop_status_host_session_test, %{
      parent: parent,
      bundle_path: bundle_path,
      target: @target,
      app: :desktop_setup,
      runtime_config: runtime_config()
    })

    Process.put(
      :desktop_status_target_diagnostic,
      StatusDiagnostic.new(:response_validation, :complete, :target)
    )

    options =
      session_options(bundle_path, replay_guard, parent)
      |> Map.put(:cleanup, fn _target ->
        send(parent, :target_cleanup_attempted)
        {:error, :fixture_cleanup_failure}
      end)

    assert {:error,
            {:status_session_failure,
             %{
               failure_code: :cleanup_unconfirmed,
               diagnostic: %{
                 "stage" => "cleanup",
                 "reason" => "target_files_unconfirmed",
                 "source" => "host"
               },
               cleanup: %{host_listener: :complete, target_files: :unconfirmed}
             }}} = StatusHostSession.run(options, @now)

    Process.delete(:desktop_status_host_session_test)
    Process.delete(:desktop_status_target_diagnostic)

    assert_receive :staged
    assert_receive :launched
    assert_receive :listener_closed
    assert_receive :diagnostic_read
    assert_receive :target_cleanup_attempted
    GenServer.stop(replay_guard)
    File.rm_rf(root)
  end

  test "retains the exchange diagnostic when target cleanup is unconfirmed" do
    root = DesktopSetup.Test.TempDir.create!("desktop-status-session-diagnostic-cleanup")
    bundle_path = Path.join(root, "status-bundle")
    assert {:ok, _bundle} = StatusDevBundle.build(bundle_path, bundle_attrs())
    assert {:ok, replay_guard} = ReplayGuard.start_link()
    parent = self()

    Process.put(:desktop_status_host_session_test, %{
      parent: parent,
      bundle_path: bundle_path,
      target: @target,
      app: :desktop_setup,
      runtime_config: runtime_config()
    })

    Process.put(:desktop_status_host_session_fixture_reply, {:error, :target_request_timeout})
    target_diagnostic = StatusDiagnostic.new(:tls_handshake, :connection_failed, :target)
    Process.put(:desktop_status_target_diagnostic, target_diagnostic)

    options =
      session_options(bundle_path, replay_guard, parent)
      |> Map.put(:cleanup, fn _target ->
        send(parent, :target_cleanup_attempted)
        {:error, :fixture_cleanup_failure}
      end)

    assert {:error,
            {:status_session_failure,
             %{
               failure_code: :cleanup_unconfirmed,
               diagnostic: ^target_diagnostic,
               cleanup: %{host_listener: :complete, target_files: :unconfirmed}
             }}} = StatusHostSession.run(options, @now)

    Process.delete(:desktop_status_host_session_test)
    Process.delete(:desktop_status_host_session_fixture_reply)
    Process.delete(:desktop_status_target_diagnostic)

    assert_receive :listener_closed
    assert_receive :diagnostic_read
    assert_receive :target_cleanup_attempted
    GenServer.stop(replay_guard)
    File.rm_rf(root)
  end

  test "reports the fixed cleanup phase when the iOS status root could not be removed" do
    root = DesktopSetup.Test.TempDir.create!("desktop-status-session-root-cleanup")
    bundle_path = Path.join(root, "status-bundle")
    assert {:ok, _bundle} = StatusDevBundle.build(bundle_path, bundle_attrs())
    assert {:ok, replay_guard} = ReplayGuard.start_link()
    parent = self()

    Process.put(:desktop_status_host_session_test, %{
      parent: parent,
      bundle_path: bundle_path,
      target: @target,
      app: :desktop_setup,
      runtime_config: runtime_config()
    })

    Process.put(
      :desktop_status_target_diagnostic,
      StatusDiagnostic.new(:response_validation, :complete, :target)
    )

    options =
      session_options(bundle_path, replay_guard, parent)
      |> Map.put(:cleanup, fn _target -> {:error, :status_root_unconfirmed} end)

    assert {:error,
            {:status_session_failure,
             %{
               failure_code: :cleanup_unconfirmed,
               diagnostic: %{
                 "stage" => "cleanup",
                 "reason" => "status_root_unconfirmed",
                 "source" => "host"
               },
               cleanup: %{host_listener: :complete, target_files: :unconfirmed}
             }}} = StatusHostSession.run(options, @now)

    Process.delete(:desktop_status_host_session_test)
    Process.delete(:desktop_status_target_diagnostic)
    assert_receive :staged
    assert_receive :launched
    assert_receive :listener_closed
    assert_receive :diagnostic_read
    GenServer.stop(replay_guard)
    File.rm_rf(root)
  end

  defp session_options(bundle_path, replay_guard, parent) do
    %{
      confirmed_target_access: true,
      target: @target,
      bundle_path: bundle_path,
      certificate_der: "fixture-certificate-der",
      capability: "AAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAA",
      ssl_options: [cert: "fixture-cert", key: {:fixture_key, "never generated"}],
      replay_guard: replay_guard,
      audit: fn _event -> :ok end,
      listener_module: DesktopSetup.Test.FakeStatusHostListener,
      stage: fn path, bootstrap, target ->
        assert path == bundle_path
        assert target == @target
        assert :ok = StatusBootstrapStore.write(path, bootstrap, target, @now)
        send(parent, :staged)
        :ok
      end,
      launch: fn target ->
        assert target == @target
        send(parent, :launched)
        :ok
      end,
      diagnostic: fn target ->
        assert target == @target
        send(parent, :diagnostic_read)

        case Process.get(:desktop_status_target_diagnostic) do
          diagnostic when is_map(diagnostic) -> {:ok, diagnostic}
          _ -> {:error, :diagnostic_unavailable}
        end
      end,
      cleanup: fn target ->
        assert target == @target
        _ = File.rm(StatusBootstrapStore.bootstrap_path(bundle_path))
        send(parent, :target_cleaned)
        :ok
      end
    }
  end

  defp bundle_attrs do
    %{
      target: @target,
      target_arch: "ios-simulator-arm64",
      app: :desktop_setup,
      app_version: "0.2.0",
      app_build_id: @build_id,
      runtime_profile: %{"database" => "sqlite", "nifs" => "exqlite"},
      status_module_allowlist: [RuntimeStatus]
    }
  end

  defp runtime_config do
    %{
      app_id: @target["app_id"],
      target_arch: "ios-simulator-arm64",
      app_build_id: @build_id,
      runtime_profile: %{"database" => "sqlite", "nifs" => "exqlite"},
      status_module_allowlist: [RuntimeStatus]
    }
  end
end
