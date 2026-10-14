defmodule DesktopSetup.Devex.IexTLSClient do
  @moduledoc """
  Target-side TLS connection limited to a pinned host listener on 127.0.0.1.

  iOS Simulator uses its loopback path to the host. Android requires an
  ADB-reverse route on the exact selected serial; this client still connects to
  device loopback. Public, LAN, proxy, DNS, retry, and redirect paths are not
  accepted here.
  """

  @compile {:no_warn_undefined, :ssl}
  @pin ~r/\A[0-9a-f]{64}\z/

  @doc "Connects to a host loopback endpoint after exact route and pin validation."
  def connect(endpoint, certificate_sha256, transport, timeout_ms \\ 10_000)

  def connect(endpoint, certificate_sha256, transport, timeout_ms)
      when is_map(endpoint) and is_binary(certificate_sha256) and is_map(transport) and
             is_integer(timeout_ms) and timeout_ms in 1..30_000 do
    with :ok <- valid_endpoint(endpoint),
         true <- Regex.match?(@pin, certificate_sha256),
         :ok <- valid_route(transport, endpoint["port"]),
         {:ok, _apps} <- Application.ensure_all_started(:ssl),
         {:ok, socket} <-
           :ssl.connect(
             {127, 0, 0, 1},
             endpoint["port"],
             DesktopSetup.Devex.StatusTLSClient.tls_options(certificate_sha256),
             timeout_ms
           ) do
      {:ok,
       %{
         socket: socket,
         transport: transport,
         tls_ready: true,
         send_fun: &:ssl.send/2,
         recv_fun: &:ssl.recv/3,
         close_fun: &:ssl.close/1
       }}
    else
      false -> {:error, :invalid_tls_endpoint}
      {:error, :timeout} -> {:error, :timeout}
      _ -> {:error, :tls_connection_failed}
    end
  rescue
    _ -> {:error, :tls_connection_failed}
  catch
    _, _ -> {:error, :tls_connection_failed}
  end

  def connect(_, _, _, _), do: {:error, :invalid_tls_endpoint}

  defp valid_endpoint(endpoint) do
    if Enum.sort(Map.keys(endpoint)) == Enum.sort(~w(host path port scheme)) and
         endpoint["scheme"] == "tls" and endpoint["host"] == "127.0.0.1" and
         endpoint["path"] == "/v1/iex" and is_integer(endpoint["port"]) and
         endpoint["port"] in 1..65_535 do
      :ok
    else
      {:error, :invalid_tls_endpoint}
    end
  end

  defp valid_route(
         %{kind: :ios_simulator_loopback, host_ip: {127, 0, 0, 1}, host_port: port} = route,
         port
       )
       when map_size(route) == 3,
       do: :ok

  defp valid_route(
         %{
           kind: :android_adb_reverse,
           host_bind_ip: {127, 0, 0, 1},
           device_connect_ip: {127, 0, 0, 1},
           host_port: port,
           device_port: device_port,
           adb_serial: serial
         } = route,
         port
       )
       when map_size(route) == 6 and device_port in 1..65_535 and is_binary(serial) and
              byte_size(serial) in 1..128,
       do: :ok

  defp valid_route(_, _), do: {:error, :unsupported_or_external_transport}
end
