defmodule DesktopSetup.Devex.IexWire do
  @moduledoc """
  Bounded length-prefixed JSON framing for the development IEx stream.

  Socket ownership stays with the caller. The caller must use TLS pinned to
  the session certificate, bind only host IPv4 loopback, and close the stream
  on every exit path. This module accepts injected send/receive functions so
  protocol tests do not open a listener or contact an app.
  """

  @max_frame_bytes 32_768
  @send_failure_categories [
    :peer_closed,
    :not_owner,
    :not_connected,
    :timeout,
    :tls_alert,
    :transport_error,
    :send_exception,
    :invalid_return,
    :frame_too_large,
    :invalid_frame,
    :invalid_arguments
  ]

  def max_frame_bytes, do: @max_frame_bytes
  def send_failure_categories, do: @send_failure_categories

  @doc "Encodes one JSON object as a four-byte big-endian length and body."
  def encode_frame(message) when is_map(message) do
    body = :json.encode(message) |> IO.iodata_to_binary()

    if byte_size(body) in 1..@max_frame_bytes do
      {:ok, <<byte_size(body)::unsigned-big-32, body::binary>>}
    else
      {:error, :frame_too_large}
    end
  rescue
    _ -> {:error, :invalid_frame}
  catch
    _, _ -> {:error, :invalid_frame}
  end

  def encode_frame(_), do: {:error, :invalid_frame}

  @doc "Decodes exactly one complete frame and rejects trailing bytes."
  def decode_frame(<<length::unsigned-big-32, body::binary>>)
      when length in 1..@max_frame_bytes and byte_size(body) == length do
    case :json.decode(body) do
      message when is_map(message) -> {:ok, message}
      _ -> {:error, :invalid_frame}
    end
  rescue
    _ -> {:error, :invalid_frame}
  catch
    _, _ -> {:error, :invalid_frame}
  end

  def decode_frame(<<_length::unsigned-big-32, _body::binary>>),
    do: {:error, :invalid_frame}

  def decode_frame(_), do: {:error, :invalid_frame}

  @doc "Sends one bounded JSON object through an injected socket send function."
  def send_frame(socket, message, send_fun \\ &:ssl.send/2)

  def send_frame(socket, message, send_fun)
      when is_function(send_fun, 2) do
    case encode_frame(message) do
      {:ok, bytes} -> safe_send(send_fun, socket, bytes)
      {:error, :frame_too_large} -> {:error, :frame_too_large}
      _ -> {:error, :invalid_frame}
    end
  end

  def send_frame(_, _, _), do: {:error, :invalid_arguments}

  @doc "Receives one bounded JSON object before a shared monotonic deadline."
  def recv_frame(socket, timeout_ms, recv_fun \\ &:ssl.recv/3)

  def recv_frame(socket, timeout_ms, recv_fun)
      when is_integer(timeout_ms) and timeout_ms in 1..300_000 and is_function(recv_fun, 3) do
    deadline = System.monotonic_time(:millisecond) + timeout_ms

    with {:ok, header} <- read_exact(socket, 4, deadline, recv_fun),
         <<length::unsigned-big-32>> <- header,
         true <- length in 1..@max_frame_bytes,
         {:ok, body} <- read_exact(socket, length, deadline, recv_fun),
         {:ok, message} <- decode_body(body) do
      {:ok, message}
    else
      false -> {:error, :invalid_frame}
      {:error, _reason} = error -> error
      _ -> {:error, :invalid_frame}
    end
  rescue
    _ -> {:error, :receive_failed}
  catch
    _, _ -> {:error, :receive_failed}
  end

  def recv_frame(_, _, _), do: {:error, :invalid_frame}

  defp read_exact(_socket, 0, _deadline, _recv_fun), do: {:ok, <<>>}

  defp read_exact(socket, expected, deadline, recv_fun) do
    do_read_exact(socket, expected, <<>>, deadline, recv_fun)
  end

  defp do_read_exact(_socket, expected, acc, _deadline, _recv_fun)
       when byte_size(acc) == expected,
       do: {:ok, acc}

  defp do_read_exact(socket, expected, acc, deadline, recv_fun) do
    remaining_ms = deadline - System.monotonic_time(:millisecond)

    if remaining_ms <= 0 do
      {:error, :timeout}
    else
      requested = expected - byte_size(acc)

      case safe_recv(recv_fun, socket, requested, remaining_ms) do
        {:ok, bytes}
        when is_binary(bytes) and byte_size(bytes) > 0 and byte_size(bytes) <= requested ->
          do_read_exact(socket, expected, acc <> bytes, deadline, recv_fun)

        {:ok, _bytes} ->
          {:error, :invalid_frame}

        {:error, :timeout} ->
          {:error, :timeout}

        _ ->
          {:error, :receive_failed}
      end
    end
  end

  defp decode_body(body) do
    case :json.decode(body) do
      message when is_map(message) -> {:ok, message}
      _ -> {:error, :invalid_frame}
    end
  rescue
    _ -> {:error, :invalid_frame}
  catch
    _, _ -> {:error, :invalid_frame}
  end

  defp safe_send(send_fun, socket, bytes) do
    case send_fun.(socket, bytes) do
      :ok ->
        :ok

      {:error, :closed} ->
        {:error, :peer_closed}

      {:error, :not_owner} ->
        {:error, :not_owner}

      {:error, reason} when reason in [:enotconn, :econnreset, :econnrefused, :shutdown] ->
        {:error, :not_connected}

      {:error, :timeout} ->
        {:error, :timeout}

      {:error, {:tls_alert, _details}} ->
        {:error, :tls_alert}

      {:error, _reason} ->
        {:error, :transport_error}

      _ ->
        {:error, :invalid_return}
    end
  rescue
    _ -> {:error, :send_exception}
  catch
    _, _ -> {:error, :send_exception}
  end

  defp safe_recv(recv_fun, socket, length, timeout_ms) do
    recv_fun.(socket, length, timeout_ms)
  rescue
    _ -> {:error, :receive_failed}
  catch
    _, _ -> {:error, :receive_failed}
  end
end
