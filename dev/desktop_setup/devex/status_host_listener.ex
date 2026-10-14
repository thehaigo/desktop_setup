defmodule DesktopSetup.Devex.StatusHostListener do
  @moduledoc """
  One-request TLS listener for a status-only exchange.

  The listener is hard-bound to IPv4 loopback, accepts one bounded HTTP/1.1 GET,
  dispatches only to `StatusAdapter`, and closes the accepted socket and listener
  on every path. Certificate/key creation is deliberately owned by the session
  credential provider and is never performed by this module.
  """

  alias DesktopSetup.Devex.StatusAdapter

  @max_request_bytes 24_576
  @default_timeout_ms 20_000

  defmodule Listener do
    @derive {Inspect, only: [:port]}
    defstruct [:socket, :port, :ssl_module]
  end

  def max_request_bytes, do: @max_request_bytes

  def open(port, ssl_options, ssl_module \\ :ssl)

  def open(port, ssl_options, ssl_module)
      when is_integer(port) and port in 0..65_535 and is_list(ssl_options) and
             is_atom(ssl_module) do
    case open_detailed(port, ssl_options, ssl_module) do
      {:ok, listener} -> {:ok, listener}
      {:error, _reason, _cleanup_state} -> {:error, :status_listener_unavailable}
    end
  end

  def open(_, _, _), do: {:error, :status_listener_unavailable}

  @doc "Opens the loopback listener and reports the fixed cleanup state on failure."
  def open_detailed(port, ssl_options, ssl_module \\ :ssl)

  def open_detailed(port, ssl_options, ssl_module)
      when is_integer(port) and port in 0..65_535 and is_list(ssl_options) and
             is_atom(ssl_module) do
    with :ok <- validate_ssl_options(ssl_options),
         :ok <- ensure_ssl_started(ssl_module) do
      open_socket(port, ssl_options, ssl_module)
    else
      _ -> {:error, :status_listener_unavailable, :not_started}
    end
  rescue
    _ -> {:error, :status_listener_unavailable, :not_started}
  catch
    _, _ -> {:error, :status_listener_unavailable, :not_started}
  end

  def open_detailed(_, _, _), do: {:error, :status_listener_unavailable, :not_started}

  def serve_once(
        listener,
        adapter_options,
        timeout_ms \\ @default_timeout_ms,
        now \\ DateTime.utc_now()
      )

  def serve_once(%Listener{} = listener, adapter_options, timeout_ms, %DateTime{} = now)
      when is_map(adapter_options) and is_integer(timeout_ms) and timeout_ms in 1..20_000 do
    ssl = listener.ssl_module

    with {:ok, transport_socket} <- ssl.transport_accept(listener.socket, timeout_ms) do
      case safe_handshake(ssl, transport_socket, timeout_ms) do
        {:ok, socket} ->
          serve_connection(ssl, socket, adapter_options, timeout_ms, now)

        _ ->
          _ = ssl.close(transport_socket)
          {:error, :tls_handshake_failed}
      end
    else
      {:error, :timeout} -> {:error, :target_request_timeout}
      _ -> {:error, :listener_accept_failed}
    end
  rescue
    _ -> {:error, :listener_accept_failed}
  catch
    _, _ -> {:error, :listener_accept_failed}
  end

  def serve_once(_, _, _, _), do: {:error, :listener_accept_failed}

  def close(%Listener{} = listener) do
    case listener.ssl_module.close(listener.socket) do
      :ok -> :ok
      {:error, :closed} -> :ok
      _ -> {:error, :status_listener_close_failed}
    end
  rescue
    _ -> {:error, :status_listener_close_failed}
  catch
    _, _ -> {:error, :status_listener_close_failed}
  end

  defp validate_ssl_options(options) do
    keys = Keyword.keys(options)

    cond do
      length(keys) != length(Enum.uniq(keys)) ->
        {:error, :duplicate_ssl_option}

      Enum.any?(keys, &(&1 in [:ip, :port, :reuseaddr, :active, :mode, :packet])) ->
        {:error, :reserved_ssl_option}

      not valid_certificate_options?(options) ->
        {:error, :server_certificate_required}

      true ->
        :ok
    end
  end

  defp serve_connection(ssl, socket, adapter_options, timeout_ms, now) do
    try do
      case receive_request(ssl, socket, timeout_ms) do
        {:ok, request} ->
          response = StatusAdapter.handle(request, adapter_options, now)

          case send_response(ssl, socket, response) do
            :ok -> {:ok, response}
            _ -> {:error, :response_send_failed}
          end

        {:error, :timeout} ->
          {:error, :target_request_timeout}

        _ ->
          {:error, :invalid_http_request}
      end
    after
      _ = ssl.close(socket)
    end
  rescue
    _ -> {:error, :invalid_http_request}
  catch
    _, _ -> {:error, :invalid_http_request}
  end

  defp safe_sockname(ssl, socket) do
    ssl.sockname(socket)
  rescue
    _ -> {:error, :sockname_failed}
  catch
    _, _ -> {:error, :sockname_failed}
  end

  defp open_socket(ssl_port, ssl_options, ssl_module) do
    case safe_listen(ssl_module, ssl_port, listener_options(ssl_options)) do
      {:ok, socket} ->
        case safe_sockname(ssl_module, socket) do
          {:ok, {{127, 0, 0, 1}, actual_port}} ->
            {:ok, %Listener{socket: socket, port: actual_port, ssl_module: ssl_module}}

          _ ->
            cleanup_state = close_unpublished_socket(ssl_module, socket)
            {:error, :status_listener_unavailable, cleanup_state}
        end

      {:error, :not_started} ->
        {:error, :status_listener_unavailable, :not_started}

      {:error, :unconfirmed} ->
        {:error, :status_listener_unavailable, :unconfirmed}
    end
  end

  defp safe_listen(ssl_module, port, options) do
    case ssl_module.listen(port, options) do
      {:ok, socket} -> {:ok, socket}
      {:error, _reason} -> {:error, :not_started}
      _ -> {:error, :unconfirmed}
    end
  rescue
    _ -> {:error, :unconfirmed}
  catch
    _, _ -> {:error, :unconfirmed}
  end

  defp close_unpublished_socket(ssl_module, socket) do
    case ssl_module.close(socket) do
      :ok -> :complete
      {:error, :closed} -> :complete
      _ -> :unconfirmed
    end
  rescue
    _ -> :unconfirmed
  catch
    _, _ -> :unconfirmed
  end

  defp safe_handshake(ssl, socket, timeout_ms) do
    ssl.handshake(socket, timeout_ms)
  rescue
    _ -> {:error, :handshake_failed}
  catch
    _, _ -> {:error, :handshake_failed}
  end

  defp valid_certificate_options?(options) do
    memory_pair = Keyword.has_key?(options, :cert) and Keyword.has_key?(options, :key)
    file_pair = Keyword.has_key?(options, :certfile) and Keyword.has_key?(options, :keyfile)
    memory_pair != file_pair
  end

  defp ensure_ssl_started(:ssl) do
    case Application.ensure_all_started(:ssl) do
      {:ok, _started_apps} -> :ok
      {:error, _reason} -> {:error, :ssl_unavailable}
    end
  end

  defp ensure_ssl_started(_injected_ssl_module), do: :ok

  defp listener_options(server_options) do
    [
      {:ip, {127, 0, 0, 1}},
      {:active, false},
      :binary,
      {:packet, :raw},
      {:reuseaddr, false},
      {:versions, [:"tlsv1.3", :"tlsv1.2"]}
      | server_options
    ]
  end

  defp receive_request(ssl, socket, timeout_ms),
    do: receive_request(ssl, socket, timeout_ms, [], 0)

  defp receive_request(ssl, socket, timeout_ms, chunks, size) do
    cond do
      size >= @max_request_bytes ->
        {:error, :request_too_large}

      true ->
        case ssl.recv(socket, 0, timeout_ms) do
          {:ok, bytes} when is_binary(bytes) and byte_size(bytes) > 0 ->
            combined = [bytes | chunks] |> Enum.reverse() |> IO.iodata_to_binary()

            case :binary.match(combined, "\r\n\r\n") do
              {offset, 4} ->
                header_size = offset + 4

                if header_size <= @max_request_bytes and byte_size(combined) == header_size,
                  do: parse_request(binary_part(combined, 0, offset)),
                  else: {:error, :request_body_or_extra_bytes}

              :nomatch ->
                receive_request(
                  ssl,
                  socket,
                  timeout_ms,
                  [bytes | chunks],
                  size + byte_size(bytes)
                )
            end

          {:error, :timeout} ->
            {:error, :timeout}

          _ ->
            {:error, :invalid_http_request}
        end
    end
  rescue
    _ -> {:error, :invalid_http_request}
  end

  defp parse_request(header) do
    case String.split(header, "\r\n") do
      [request_line | header_lines] ->
        with [method, path, "HTTP/1.1"] <- String.split(request_line, " ", trim: false),
             {:ok, headers} <- parse_headers(header_lines) do
          {:ok, %{method: method, path: path, headers: headers, body: ""}}
        else
          _ -> {:error, :invalid_http_request}
        end

      _ ->
        {:error, :invalid_http_request}
    end
  end

  defp parse_headers(lines) do
    Enum.reduce_while(lines, {:ok, []}, fn line, {:ok, acc} ->
      case String.split(line, ":", parts: 2) do
        [name, value] when name != "" ->
          if Regex.match?(~r/\A[A-Za-z0-9-]+\z/, name) do
            {:cont, {:ok, [{String.downcase(name), String.trim(value)} | acc]}}
          else
            {:halt, {:error, :invalid_http_headers}}
          end

        _ ->
          {:halt, {:error, :invalid_http_headers}}
      end
    end)
    |> case do
      {:ok, headers} -> {:ok, Enum.reverse(headers)}
      error -> error
    end
  end

  defp send_response(ssl, socket, response) do
    reason = if response.status == 200, do: "OK", else: "Forbidden"

    bytes = [
      "HTTP/1.1 #{response.status} #{reason}\r\n",
      Enum.map(response.headers, fn {name, value} -> [name, ": ", value, "\r\n"] end),
      "\r\n",
      response.body
    ]

    case ssl.send(socket, bytes) do
      :ok -> :ok
      _ -> {:error, :send_failed}
    end
  rescue
    _ -> {:error, :send_failed}
  end
end
