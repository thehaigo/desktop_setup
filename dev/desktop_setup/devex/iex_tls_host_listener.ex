defmodule DesktopSetup.Devex.IexTLSHostListener do
  @moduledoc """
  One-connection TLS listener for the IEx host side.

  It binds only to IPv4 loopback and accepts exactly one target connection.
  The target authenticates the ephemeral certificate pin and then proves the
  one-time capability in its hello message. Callers must close the listener
  after the session; no retry or second-peer path is provided.
  """

  @compile {:no_warn_undefined, :ssl}

  @enforce_keys [:socket, :port]
  @derive {Inspect, only: [:port]}
  defstruct [:socket, :port]

  @doc "Opens an ephemeral IPv4 loopback TLS listener from private key options."
  def open(ssl_options) when is_list(ssl_options) do
    with :ok <- valid_server_options(ssl_options),
         {:ok, _apps} <- Application.ensure_all_started(:ssl) do
      options =
        [
          ip: {127, 0, 0, 1},
          active: false,
          mode: :binary,
          packet: :raw,
          reuseaddr: false,
          versions: [:"tlsv1.3", :"tlsv1.2"]
        ] ++ ssl_options

      case :ssl.listen(0, options) do
        {:ok, socket} ->
          case :ssl.sockname(socket) do
            {:ok, {{127, 0, 0, 1}, port}} when port in 1..65_535 ->
              {:ok, %__MODULE__{socket: socket, port: port}}

            _ ->
              _ = :ssl.close(socket)
              {:error, :listener_unavailable}
          end

        _ ->
          {:error, :listener_unavailable}
      end
    else
      _ -> {:error, :listener_unavailable}
    end
  rescue
    _ -> {:error, :listener_unavailable}
  catch
    _, _ -> {:error, :listener_unavailable}
  end

  def open(_), do: {:error, :listener_unavailable}

  @doc "Accepts one TLS peer and attaches the already selected loopback route."
  def accept(%__MODULE__{} = listener, transport, timeout_ms)
      when is_map(transport) and is_integer(timeout_ms) and timeout_ms in 1..300_000 do
    with :ok <- route_matches_listener(transport, listener.port),
         {:ok, tcp_socket} <- :ssl.transport_accept(listener.socket, timeout_ms) do
      case :ssl.handshake(tcp_socket, timeout_ms) do
        {:ok, socket} ->
          {:ok,
           %{
             socket: socket,
             transport: transport,
             tls_ready: true,
             send_fun: &:ssl.send/2,
             recv_fun: &:ssl.recv/3,
             close_fun: &:ssl.close/1
           }}

        _ ->
          _ = :ssl.close(tcp_socket)
          {:error, :accept_failed}
      end
    else
      {:error, :timeout} -> {:error, :timeout}
      _ -> {:error, :accept_failed}
    end
  rescue
    _ -> {:error, :accept_failed}
  catch
    _, _ -> {:error, :accept_failed}
  end

  def accept(_, _, _), do: {:error, :accept_failed}

  @doc "Closes the single listener, idempotently."
  def close(%__MODULE__{socket: socket}) do
    case :ssl.close(socket) do
      :ok -> :ok
      {:error, :closed} -> :ok
      _ -> {:error, :listener_close_failed}
    end
  rescue
    _ -> {:error, :listener_close_failed}
  catch
    _, _ -> {:error, :listener_close_failed}
  end

  def close(_), do: {:error, :listener_close_failed}

  defp valid_server_options(options) do
    keys = Keyword.keys(options)

    if length(keys) == length(Enum.uniq(keys)) and Enum.sort(keys) == [:certfile, :keyfile] and
         Enum.all?(options, fn {_key, path} -> is_list(path) and path != [] end) do
      :ok
    else
      {:error, :invalid_tls_options}
    end
  end

  defp route_matches_listener(
         %{kind: :ios_simulator_loopback, host_ip: {127, 0, 0, 1}, host_port: port} = route,
         port
       )
       when map_size(route) == 3,
       do: :ok

  defp route_matches_listener(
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

  defp route_matches_listener(_, _), do: {:error, :unsupported_route}
end
