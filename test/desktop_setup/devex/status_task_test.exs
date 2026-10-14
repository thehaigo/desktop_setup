defmodule Mix.Tasks.Desktop.Dev.StatusTest do
  use ExUnit.Case, async: true

  alias DesktopSetup.Devex.{StatusCredentials, StatusDiagnostic}
  alias Mix.Tasks.Desktop.Dev.Status

  @target %{
    "os" => "ios",
    "device" => "fixture-device",
    "app_id" => "com.example.desktopdevfixture"
  }

  @credentials %StatusCredentials.Session{
    certificate_der: "fixture-certificate",
    capability: "fixture-capability",
    ssl_options: [],
    directory: "/tmp/elixir-desktop-status-fixture"
  }

  test "failure wording says target cleanup may be incomplete" do
    message = Status.failure_message(:target_cleanup_unconfirmed)

    assert message =~ "may remain"
    refute message =~ "closed"
  end

  test "failure wording does not claim host listener close when it is unconfirmed" do
    message = Status.failure_message(:host_listener_cleanup_unconfirmed)

    assert message =~ "was not confirmed"
    refute message =~ "closed"
  end

  test "failure wording reports both target and credential cleanup failures" do
    message =
      Status.failure_message(
        {:cleanup_unconfirmed, [:target, :credentials], :target_cleanup_unconfirmed}
      )

    assert message =~ "target files"
    assert message =~ "temporary credentials"
  end

  test "unverified status response wording distinguishes exchange failure from cleanup failure" do
    message = Status.failure_message(:status_exchange_failed)

    assert message =~ "No valid status response was verified"
    assert message =~ "host and target cleanup completed"
    refute message =~ "cleanup was not confirmed"
  end

  test "reports only the fixed stage/reason diagnostic in task failure wording" do
    diagnostic = %{
      "schema_version" => 1,
      "stage" => "tls_handshake",
      "reason" => "connection_failed",
      "source" => "target"
    }

    message = Status.failure_message({:status_exchange_failed, diagnostic})

    assert message =~ "tls_handshake/connection_failed"
    refute message =~ "certificate"
    refute message =~ "capability"
  end

  test "reports credential cleanup failure when replay guard startup fails" do
    parent = self()

    adapters = %{
      start_replay_guard: fn -> {:error, :fixture_start_failure} end,
      run_status_session: fn _options -> flunk("status exchange must not start") end,
      cleanup_credentials: fn credentials ->
        assert credentials == @credentials
        send(parent, :credentials_cleanup_attempted)
        {:error, :fixture_cleanup_failure}
      end
    }

    assert {:error,
            {:status_failure,
             %{
               failure_code: :cleanup_unconfirmed,
               diagnostic: %{
                 "stage" => "replay_guard",
                 "reason" => "start_failed",
                 "source" => "host"
               },
               cleanup: %{
                 host_listener: :not_started,
                 target_files: :not_started,
                 replay_guard: :not_started,
                 credentials: :unconfirmed
               }
             }}} = Status.run_session(@target, "unused-bundle", @credentials, %{}, adapters)

    assert_receive :credentials_cleanup_attempted
  end

  test "aggregates target and credential cleanup failures after a failed exchange" do
    parent = self()
    callbacks = %{stage: fn _, _, _ -> :ok end, launch: fn _ -> :ok end, cleanup: fn _ -> :ok end}

    adapters = %{
      start_replay_guard: fn -> {:ok, self()} end,
      stop_replay_guard: fn guard ->
        assert guard == self()
        :ok
      end,
      run_status_session: fn options ->
        assert options.target == @target
        {:error, :target_cleanup_unconfirmed}
      end,
      cleanup_credentials: fn _credentials ->
        send(parent, :credentials_cleanup_attempted)
        {:error, :fixture_cleanup_failure}
      end
    }

    assert {:error,
            {:status_failure,
             %{
               failure_code: :cleanup_unconfirmed,
               cleanup: %{
                 host_listener: :complete,
                 target_files: :unconfirmed,
                 replay_guard: :complete,
                 credentials: :unconfirmed
               }
             }}} = Status.run_session(@target, "unused-bundle", @credentials, callbacks, adapters)

    assert_receive :credentials_cleanup_attempted
  end

  test "preserves a direct host-listener diagnostic and marks only listener cleanup unconfirmed" do
    callbacks = %{stage: fn _, _, _ -> :ok end, launch: fn _ -> :ok end, cleanup: fn _ -> :ok end}

    adapters = %{
      start_replay_guard: fn -> {:ok, self()} end,
      stop_replay_guard: fn _guard -> :ok end,
      run_status_session: fn _options ->
        {:error, StatusDiagnostic.new(:host_listener, :open_failed)}
      end,
      cleanup_credentials: fn _credentials -> :ok end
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
             Status.run_session(@target, "unused-bundle", @credentials, callbacks, adapters)
  end

  test "ignores non-module listener overrides so the default listener remains selected" do
    callbacks = %{stage: fn _, _, _ -> :ok end, launch: fn _ -> :ok end, cleanup: fn _ -> :ok end}

    for invalid_override <- [false, "Invalid.Listener"] do
      adapters = %{
        start_replay_guard: fn -> {:ok, self()} end,
        stop_replay_guard: fn _guard -> :ok end,
        run_status_session: fn options ->
          refute Map.has_key?(options, :listener_module)
          {:error, :target_cleanup_unconfirmed}
        end,
        cleanup_credentials: fn _credentials -> :ok end,
        listener_module: invalid_override
      }

      assert {:error, {:status_failure, %{failure_code: :cleanup_unconfirmed}}} =
               Status.run_session(@target, "unused-bundle", @credentials, callbacks, adapters)
    end
  end

  test "field provenance distinguishes dev configuration from live VM observations" do
    provenance = Status.field_provenance()

    assert "runtime_identity.target_arch" in provenance["dev_config_not_native_attestation"]
    assert "runtime_status.app_build_id" in provenance["dev_config_not_native_attestation"]
    assert provenance["app_build_id_is_independently_attested"] == false
    assert "runtime_identity.otp_release" in provenance["live_target_vm"]
    assert "runtime_identity.os" in provenance["selected_target"]
    assert "runtime_identity.erts_version" in provenance["live_target_vm"]
    assert "runtime_identity.elixir_version" in provenance["live_target_vm"]
    assert "runtime_status.app_version" in provenance["live_target_vm"]
    assert "vm_metrics.memory_bytes.total" in provenance["live_target_vm"]
    assert "vm_metrics.process_count" in provenance["live_target_vm"]
    assert "loaded_module_hashes" in provenance["live_target_vm"]
  end

  test "forwards exact target arguments to the status bundle using Mix task option names" do
    options = [
      os: "ios",
      device: "C815636D-EC97-4443-8184-A35C80BAAF30",
      app_id: "com.example.StatusIosOfficial",
      target_arch: "ios-simulator-arm64"
    ]

    assert Status.bundle_args(options) == [
             "--os",
             "ios",
             "--device",
             "C815636D-EC97-4443-8184-A35C80BAAF30",
             "--app-id",
             "com.example.StatusIosOfficial",
             "--target-arch",
             "ios-simulator-arm64"
           ]
  end
end
