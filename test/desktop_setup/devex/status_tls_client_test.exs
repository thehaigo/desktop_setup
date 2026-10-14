defmodule DesktopSetup.Test.FakeStatusTlsConnectFailure do
  def connect(ip, port, options, timeout) do
    send(self(), {:connect, ip, port, options, timeout})
    {:error, :econnrefused}
  end
end

defmodule DesktopSetup.Devex.StatusTLSClientTest do
  use ExUnit.Case, async: true

  alias DesktopSetup.Devex.{StatusBootstrapStore, StatusTLSClient}

  @pin String.duplicate("a", 64)
  @now ~U[2026-10-06 12:00:00Z]
  @target %{
    "os" => "ios",
    "device" => "C815636D-EC97-4443-8184-A35C80BAAF30",
    "app_id" => "com.example.desktopdevfixture"
  }

  test "reports a finite TLS connection stage without opening a real socket" do
    ensure_public_key_available!()
    assert Keyword.has_key?(StatusTLSClient.tls_options(@pin), :verify_fun)
    parent = self()

    assert {:error, :econnrefused} =
             DesktopSetup.Test.FakeStatusTlsConnectFailure.connect(
               {127, 0, 0, 1},
               43_121,
               [],
               1
             )

    assert_receive {:connect, {127, 0, 0, 1}, 43_121, [], 1}

    diagnostic_fun = fn stage, reason ->
      send(parent, {:diagnostic, stage, reason})
      :ok
    end

    assert {:error, :tls_connection_failed} =
             StatusTLSClient.request_with_ssl(
               valid_request(),
               DesktopSetup.Test.FakeStatusTlsConnectFailure,
               diagnostic_fun
             )

    assert_receive {:diagnostic, :tls_setup, :started}
    assert_receive {:diagnostic, :tls_handshake, :started}

    assert_receive {:connect, {127, 0, 0, 1}, 43_121, _options, timeout}
                   when timeout in 1..20_000

    assert_receive {:diagnostic, :tls_handshake, :connection_failed}
  end

  test "persists a TLS-before-request failure after the one-shot bootstrap is consumed" do
    ensure_public_key_available!()
    root = temp_dir!()
    File.mkdir_p!(root)

    assert :ok = StatusBootstrapStore.write(root, bootstrap(), @target, @now)
    assert {:ok, _grant} = StatusBootstrapStore.consume(root, @target, @now)

    diagnostic_fun = fn stage, reason ->
      StatusBootstrapStore.write_diagnostic(root, stage, reason, :target)
    end

    assert {:error, :tls_connection_failed} =
             StatusTLSClient.request_with_ssl(
               valid_request(),
               DesktopSetup.Test.FakeStatusTlsConnectFailure,
               diagnostic_fun
             )

    assert_receive {:connect, {127, 0, 0, 1}, 43_121, _options, timeout}
                   when timeout in 1..20_000

    refute File.exists?(StatusBootstrapStore.bootstrap_path(root))

    assert {:ok,
            %{
              "stage" => "tls_handshake",
              "reason" => "connection_failed",
              "source" => "target"
            }} = StatusBootstrapStore.read_diagnostic(root)
  end

  test "rejects malformed requests before calling the TLS adapter" do
    parent = self()

    diagnostic_fun = fn stage, reason ->
      send(parent, {:diagnostic, stage, reason})
      :ok
    end

    assert {:error, :invalid_status_request} =
             StatusTLSClient.request_with_ssl(
               %{method: :post},
               DesktopSetup.Test.FakeStatusTlsConnectFailure,
               diagnostic_fun
             )

    assert_receive {:diagnostic, :tls_setup, :started}
    assert_receive {:diagnostic, :preflight, :invalid_options}
    refute_receive {:connect, _, _}
  end

  defp valid_request do
    %{
      method: :get,
      url: "https://127.0.0.1:43121/v1/status",
      headers: [
        {"accept", "application/json"},
        {"authorization", "Bearer fixture-capability"},
        {"connection", "close"},
        {"x-elixir-desktop-request-id", "devop-123-1"},
        {"x-elixir-desktop-runtime-status", "e30"}
      ],
      timeout_ms: 20_000,
      max_body_bytes: 65_536,
      max_header_bytes: 24_576,
      tls: %{
        verify: :verify_peer,
        hostname: "127.0.0.1",
        server_certificate_sha256: @pin
      },
      follow_redirects: false,
      retries: 0,
      connection: :close
    }
  end

  defp bootstrap do
    %{
      "schema_version" => 1,
      "operation" => "status",
      "target" => @target,
      "endpoint" => %{
        "scheme" => "https",
        "host" => "127.0.0.1",
        "port" => 43_121,
        "path" => "/v1/status"
      },
      "server_certificate_sha256" => @pin,
      "capability" => String.duplicate("A", 43),
      "issued_at" => DateTime.to_iso8601(@now),
      "expires_at" => DateTime.add(@now, 60, :second) |> DateTime.to_iso8601()
    }
  end

  defp temp_dir! do
    path =
      Path.join(
        System.tmp_dir!(),
        "desktop-status-tls-fixture-#{System.os_time(:microsecond)}-#{System.unique_integer([:positive])}"
      )

    ExUnit.Callbacks.on_exit(fn -> File.rm_rf!(path) end)
    path
  end

  defp ensure_public_key_available! do
    public_key_ebin =
      Path.join([:code.root_dir() |> List.to_string(), "lib", "public_key-*"])
      |> Path.join("ebin")
      |> Path.wildcard()
      |> Enum.find(&File.dir?/1)

    assert is_binary(public_key_ebin), "OTP public_key ebin directory must be present"

    public_key_ebin_charlist = String.to_charlist(public_key_ebin)

    unless public_key_ebin_charlist in :code.get_path() do
      assert true = Code.prepend_path(public_key_ebin_charlist)
    end

    assert :ok = Application.ensure_loaded(:public_key)
    assert {:module, :public_key} = Code.ensure_loaded(:public_key)
  end
end
