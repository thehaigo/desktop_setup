defmodule DesktopSetup.Test.FakeStatusSsl do
  def listen(port, options) do
    Process.put(:status_ssl_listener_options, options)
    Process.put(:status_ssl_requested_port, port)

    case Process.get(:status_ssl_listen_result, :default) do
      :default -> {:ok, :fixture_listener}
      result -> result
    end
  end

  def sockname(:fixture_listener) do
    Process.get(:status_ssl_sockname_result, {:ok, {{127, 0, 0, 1}, 43_121}})
  end

  def transport_accept(:fixture_listener, _timeout), do: {:ok, :fixture_transport}
  def handshake(:fixture_transport, _timeout), do: {:ok, :fixture_connection}

  def recv(:fixture_connection, 0, _timeout) do
    case Process.get(:status_ssl_request) do
      nil ->
        {:error, :closed}

      request ->
        Process.delete(:status_ssl_request)
        {:ok, request}
    end
  end

  def send(:fixture_connection, bytes) do
    Process.put(:status_ssl_response, IO.iodata_to_binary(bytes))
    :ok
  end

  def close(socket) do
    Kernel.send(self(), {:status_ssl_closed, socket})

    Process.get(:status_ssl_close_result, :ok)
  end
end

defmodule DesktopSetup.Devex.StatusHostListenerTest do
  use ExUnit.Case, async: false

  alias DesktopSetup.Devex.{StatusCredentials, StatusHostListener}

  test "uses only loopback, accepts one bounded request, and closes accepted socket and listener" do
    Process.put(
      :status_ssl_request,
      "GET /v1/status HTTP/1.1\r\nHost: 127.0.0.1:43121\r\n\r\n"
    )

    assert {:ok, listener} =
             StatusHostListener.open(
               0,
               [cert: "fixture-cert", key: {:fixture_key, "unused"}],
               DesktopSetup.Test.FakeStatusSsl
             )

    assert listener.port == 43_121
    options = Process.get(:status_ssl_listener_options)
    assert {:ip, {127, 0, 0, 1}} in options
    assert {:reuseaddr, false} in options
    assert Process.get(:status_ssl_requested_port) == 0

    assert {:ok, %{status: 403}} =
             StatusHostListener.serve_once(listener, %{}, 20_000, ~U[2026-10-06 12:00:00Z])

    assert Process.get(:status_ssl_response) =~ "HTTP/1.1 403 Forbidden"
    assert_receive {:status_ssl_closed, :fixture_connection}
    assert :ok = StatusHostListener.close(listener)
    assert_receive {:status_ssl_closed, :fixture_listener}
    refute inspect(listener) =~ "fixture_key"

    Process.delete(:status_ssl_listener_options)
    Process.delete(:status_ssl_requested_port)
    Process.delete(:status_ssl_response)
  end

  test "rejects caller attempts to override the fixed bind and socket boundary" do
    assert {:error, :status_listener_unavailable} =
             StatusHostListener.open(
               0,
               [cert: "fixture-cert", key: "fixture-key", ip: {0, 0, 0, 0}],
               DesktopSetup.Test.FakeStatusSsl
             )
  end

  test "reports a listen error as not started and does not try to close a socket" do
    Process.put(:status_ssl_listen_result, {:error, :eaddrinuse})

    assert {:error, :status_listener_unavailable, :not_started} =
             StatusHostListener.open_detailed(
               0,
               [cert: "fixture-cert", key: "fixture-key"],
               DesktopSetup.Test.FakeStatusSsl
             )

    refute_receive {:status_ssl_closed, _socket}
  end

  test "closes a socket after sockname failure and reports whether close was confirmed" do
    Process.put(:status_ssl_sockname_result, {:error, :fixture_failure})

    assert {:error, :status_listener_unavailable, :complete} =
             StatusHostListener.open_detailed(
               0,
               [cert: "fixture-cert", key: "fixture-key"],
               DesktopSetup.Test.FakeStatusSsl
             )

    assert_receive {:status_ssl_closed, :fixture_listener}

    Process.put(:status_ssl_close_result, {:error, :fixture_failure})

    assert {:error, :status_listener_unavailable, :unconfirmed} =
             StatusHostListener.open_detailed(
               0,
               [cert: "fixture-cert", key: "fixture-key"],
               DesktopSetup.Test.FakeStatusSsl
             )

    assert_receive {:status_ssl_closed, :fixture_listener}
  end

  test "generated P-256 credentials open an actual loopback SSL listener" do
    assert {:ok, credentials} = StatusCredentials.generate()

    try do
      keyfile = credentials.ssl_options |> Keyword.fetch!(:keyfile) |> List.to_string()

      assert [{:ECPrivateKey, _der, :not_encrypted}] =
               apply(:public_key, :pem_decode, [File.read!(keyfile)])

      assert {:ok, listener} = StatusHostListener.open(0, credentials.ssl_options)
      assert listener.port in 1..65_535
      assert :ok = StatusHostListener.close(listener)
    after
      assert :ok = StatusCredentials.cleanup(credentials)
    end
  end
end
