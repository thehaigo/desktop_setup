defmodule DesktopSetup.Devex.StatusTLSClient do
  @moduledoc """
  OTP SSL transport for the one-shot loopback status exchange.

  The adapter connects only to IPv4 loopback, uses `verify_peer`, pins the
  presented certificate before sending the bearer capability, validates the
  IP hostname during the TLS handshake, sends one GET, reads a bounded
  Content-Length response, and closes the socket before returning. It has no
  redirect, retry, cookie, proxy, or keep-alive path.
  """

  @max_header_bytes 24_576
  @max_response_header_bytes 8_192
  @max_body_bytes 65_536
  @allowed_request_headers ~w(accept authorization connection x-elixir-desktop-request-id x-elixir-desktop-runtime-status)

  @compile {:no_warn_undefined, :public_key}

  def transport(diagnostic_fun \\ fn _stage, _reason -> :ok end)

  def transport(diagnostic_fun) when is_function(diagnostic_fun, 2) do
    %{
      request: fn request -> request(request, diagnostic_fun) end,
      close: fn -> :ok end
    }
  end

  @doc false
  def request(request), do: request_with_ssl(request, :ssl)

  @doc false
  def request(request, diagnostic_fun) when is_function(diagnostic_fun, 2),
    do: request_with_ssl(request, :ssl, diagnostic_fun)

  @doc false
  def request_with_ssl(request, ssl_module)
      when is_map(request) and is_atom(ssl_module),
      do: request_with_ssl(request, ssl_module, fn _stage, _reason -> :ok end)

  def request_with_ssl(_, _), do: {:error, :invalid_status_request}

  @doc false
  def request_with_ssl(request, ssl_module, diagnostic_fun)
      when is_map(request) and is_atom(ssl_module) and is_function(diagnostic_fun, 2) do
    notify(diagnostic_fun, :tls_setup, :started)

    with {:ok, endpoint} <- validate_request(request),
         :ok <- ensure_ssl_started(ssl_module),
         deadline <- System.monotonic_time(:millisecond) + request.timeout_ms do
      connect_and_exchange(ssl_module, endpoint, request, deadline, diagnostic_fun)
    else
      {:error, :tls_unavailable} = error ->
        notify(diagnostic_fun, :tls_setup, :ssl_unavailable)
        error

      {:error, _reason} = error ->
        notify(diagnostic_fun, :preflight, :invalid_options)
        error
    end
  rescue
    _ ->
      notify(diagnostic_fun, :response_validation, :invalid_document)
      {:error, :transport_failure}
  catch
    _, _ ->
      notify(diagnostic_fun, :response_validation, :invalid_document)
      {:error, :transport_failure}
  end

  def request_with_ssl(_, _, _), do: {:error, :invalid_status_request}

  defp connect_and_exchange(ssl_module, endpoint, request, deadline, diagnostic_fun) do
    notify(diagnostic_fun, :tls_handshake, :started)

    case connect(ssl_module, endpoint, request, deadline) do
      {:ok, socket} ->
        notify(diagnostic_fun, :tls_handshake, :complete)
        exchange_on_socket(ssl_module, socket, endpoint, request, deadline, diagnostic_fun)

      {:error, :timeout} = error ->
        notify(diagnostic_fun, :timeout, :response_timeout)
        error

      {:error, _reason} = error ->
        notify(diagnostic_fun, :tls_handshake, :connection_failed)
        error
    end
  end

  defp exchange_on_socket(ssl_module, socket, endpoint, request, deadline, diagnostic_fun) do
    try do
      notify(diagnostic_fun, :certificate_pin, :started)

      result =
        with {:ok, pin} <- verify_peer(ssl_module, socket, request.tls.server_certificate_sha256),
             :ok <- notify(diagnostic_fun, :http_request, :started),
             :ok <- ssl_send(ssl_module, socket, serialize_request(request, endpoint), deadline),
             :ok <- notify(diagnostic_fun, :response_validation, :started),
             {:ok, bytes} <- receive_response(ssl_module, socket, deadline),
             {:ok, response} <- parse_response(bytes, request.url, pin) do
          {:ok, response}
        end

      diagnose_result(result, diagnostic_fun)
      result
    after
      _ = ssl_module.close(socket)
    end
  rescue
    _ ->
      notify(diagnostic_fun, :response_validation, :invalid_document)
      {:error, :transport_failure}
  catch
    _, _ ->
      notify(diagnostic_fun, :response_validation, :invalid_document)
      {:error, :transport_failure}
  end

  defp diagnose_result({:ok, _response}, diagnostic_fun),
    do: notify(diagnostic_fun, :response_validation, :complete)

  defp diagnose_result({:error, :certificate_pin_mismatch}, diagnostic_fun),
    do: notify(diagnostic_fun, :certificate_pin, :mismatch)

  defp diagnose_result({:error, :tls_connection_failed}, diagnostic_fun),
    do: notify(diagnostic_fun, :tls_handshake, :handshake_failed)

  defp diagnose_result({:error, :timeout}, diagnostic_fun),
    do: notify(diagnostic_fun, :timeout, :response_timeout)

  defp diagnose_result({:error, :send_failed}, diagnostic_fun),
    do: notify(diagnostic_fun, :http_request, :send_failed)

  defp diagnose_result({:error, :invalid_http_response}, diagnostic_fun),
    do: notify(diagnostic_fun, :response_validation, :invalid_headers)

  defp diagnose_result({:error, :response_too_large}, diagnostic_fun),
    do: notify(diagnostic_fun, :response_validation, :http_rejected)

  defp diagnose_result(_, diagnostic_fun),
    do: notify(diagnostic_fun, :response_validation, :http_rejected)

  defp notify(diagnostic_fun, stage, reason) do
    _ = diagnostic_fun.(stage, reason)
    :ok
  rescue
    _ -> :ok
  catch
    _, _ -> :ok
  end

  @doc false
  def tls_options(pin) when is_binary(pin) do
    verify_fun = fn cert, der, event, state -> verify_event(cert, der, event, state, pin) end

    [
      active: false,
      mode: :binary,
      packet: :raw,
      verify: :verify_peer,
      cacerts: [],
      depth: 0,
      verify_fun: {verify_fun, :unverified},
      versions: [:"tlsv1.3", :"tlsv1.2"],
      customize_hostname_check: [
        match_fun: :public_key.pkix_verify_hostname_match_fun(:https)
      ],
      reuse_sessions: false
    ]
  end

  def tls_options(_), do: []

  defp validate_request(request) do
    uri = URI.parse(request.url)

    with true <- request.method == :get,
         true <- uri.scheme == "https" and uri.host == "127.0.0.1" and uri.path == "/v1/status",
         true <- is_nil(uri.userinfo) and is_nil(uri.query) and is_nil(uri.fragment),
         true <- is_integer(uri.port) and uri.port in 1..65_535,
         true <- request.tls.verify == :verify_peer and request.tls.hostname == "127.0.0.1",
         true <- valid_digest?(request.tls.server_certificate_sha256),
         true <- request.timeout_ms in 1..20_000,
         true <- request.max_body_bytes in 1..@max_body_bytes,
         true <- request.max_header_bytes in 1..@max_header_bytes,
         true <-
           request.follow_redirects == false and request.retries == 0 and
             request.connection == :close,
         {:ok, headers} <- normalize_request_headers(request.headers),
         true <- Map.keys(headers) |> Enum.sort() == Enum.sort(@allowed_request_headers),
         true <- headers["accept"] == "application/json" and headers["connection"] == "close",
         true <-
           Regex.match?(~r/\Adevop-\d{1,20}-\d{1,20}\z/, headers["x-elixir-desktop-request-id"]),
         true <- byte_size(headers["x-elixir-desktop-runtime-status"]) <= request.max_header_bytes do
      {:ok,
       %{host: uri.host, ip: {127, 0, 0, 1}, port: uri.port, path: uri.path, headers: headers}}
    else
      _ -> {:error, :invalid_status_request}
    end
  rescue
    _ -> {:error, :invalid_status_request}
  end

  defp normalize_request_headers(headers) when is_list(headers) do
    Enum.reduce_while(headers, {:ok, %{}}, fn
      {name, value}, {:ok, acc} when is_binary(name) and is_binary(value) ->
        name = String.downcase(name)

        if name in @allowed_request_headers and not Map.has_key?(acc, name) and
             not String.contains?(value, ["\r", "\n", <<0>>]) do
          {:cont, {:ok, Map.put(acc, name, value)}}
        else
          {:halt, {:error, :invalid_status_request}}
        end

      _, _ ->
        {:halt, {:error, :invalid_status_request}}
    end)
  end

  defp normalize_request_headers(_), do: {:error, :invalid_status_request}

  defp ensure_ssl_started(:ssl) do
    case Application.ensure_all_started(:ssl) do
      {:ok, _apps} -> :ok
      {:error, _reason} -> {:error, :tls_unavailable}
    end
  end

  defp ensure_ssl_started(_injected_ssl), do: :ok

  defp connect(ssl_module, endpoint, request, deadline) do
    timeout = remaining_ms(deadline)

    if timeout <= 0 do
      {:error, :timeout}
    else
      case ssl_module.connect(
             endpoint.ip,
             endpoint.port,
             tls_options(request.tls.server_certificate_sha256),
             timeout
           ) do
        {:ok, socket} -> {:ok, socket}
        {:error, :timeout} -> {:error, :timeout}
        {:error, _reason} -> {:error, :tls_connection_failed}
        _ -> {:error, :tls_connection_failed}
      end
    end
  rescue
    _ -> {:error, :tls_connection_failed}
  end

  defp verify_peer(ssl_module, socket, expected_pin) do
    with {:ok, der} <- ssl_module.peercert(socket),
         true <- sha256(der) == expected_pin do
      {:ok, expected_pin}
    else
      _ -> {:error, :certificate_pin_mismatch}
    end
  rescue
    _ -> {:error, :certificate_pin_mismatch}
  end

  defp verify_event(cert, der, {:bad_cert, reason}, _state, pin)
       when reason in [:unknown_ca, :selfsigned_peer] do
    if pinned_certificate?(cert, der, pin),
      do: {:valid, :pinned_peer},
      else: {:fail, :pinned_peer_required}
  end

  defp verify_event(_cert, _der, {:bad_cert, reason}, _state, _pin), do: {:fail, reason}
  defp verify_event(_cert, _der, {:extension, _}, state, _pin), do: {:unknown, state}

  defp verify_event(cert, der, :valid_peer, _state, pin) do
    if pinned_certificate?(cert, der, pin),
      do: {:valid, :pinned_peer},
      else: {:fail, :pinned_peer_required}
  end

  defp verify_event(_cert, _der, :valid, state, _pin), do: {:valid, state}
  defp verify_event(_cert, _der, _event, state, _pin), do: {:unknown, state}

  defp pinned_certificate?(cert, der, pin) when is_binary(der) do
    sha256(der) == pin and :public_key.pkix_verify_hostname(cert, [{:ip, {127, 0, 0, 1}}])
  rescue
    _ -> false
  end

  defp pinned_certificate?(_cert, _der, _pin), do: false

  defp serialize_request(request, endpoint) do
    headers = [
      {"host", "#{endpoint.host}:#{endpoint.port}"}
      | request.headers
    ]

    [
      "GET #{endpoint.path} HTTP/1.1\r\n",
      Enum.map(headers, fn {name, value} -> [name, ": ", value, "\r\n"] end),
      "\r\n"
    ]
    |> IO.iodata_to_binary()
  end

  defp ssl_send(ssl_module, socket, bytes, deadline) do
    if byte_size(bytes) > @max_header_bytes do
      {:error, :request_headers_too_large}
    else
      case ssl_module.send(socket, bytes) do
        :ok -> if remaining_ms(deadline) > 0, do: :ok, else: {:error, :timeout}
        {:error, :timeout} -> {:error, :timeout}
        _ -> {:error, :send_failed}
      end
    end
  rescue
    _ -> {:error, :send_failed}
  end

  defp receive_response(ssl_module, socket, deadline),
    do: receive_response(ssl_module, socket, deadline, [], 0)

  defp receive_response(ssl_module, socket, deadline, chunks, size) do
    timeout = remaining_ms(deadline)

    cond do
      timeout <= 0 ->
        {:error, :timeout}

      size > @max_response_header_bytes + @max_body_bytes ->
        {:error, :response_too_large}

      true ->
        case ssl_module.recv(socket, 0, timeout) do
          {:ok, bytes} when is_binary(bytes) and byte_size(bytes) > 0 ->
            receive_response(
              ssl_module,
              socket,
              deadline,
              [bytes | chunks],
              size + byte_size(bytes)
            )

          {:error, :closed} ->
            {:ok, chunks |> Enum.reverse() |> IO.iodata_to_binary()}

          {:error, :timeout} ->
            {:error, :timeout}

          _ ->
            {:error, :receive_failed}
        end
    end
  rescue
    _ -> {:error, :receive_failed}
  end

  defp parse_response(bytes, effective_url, peer_pin) when is_binary(bytes) do
    with {head, body} <- split_head(bytes),
         true <- byte_size(head) <= @max_response_header_bytes,
         {:ok, status, headers} <- parse_response_head(head),
         {:ok, length} <- content_length(headers),
         true <- length <= @max_body_bytes and byte_size(body) == length,
         true <- headers["connection"] == "close",
         true <-
           headers["content-type"] |> String.downcase() |> String.starts_with?("application/json") do
      {:ok,
       %{
         status: status,
         headers: headers,
         body: body,
         peer_certificate_sha256: peer_pin,
         effective_url: effective_url,
         redirect_count: 0
       }}
    else
      _ -> {:error, :invalid_http_response}
    end
  rescue
    _ -> {:error, :invalid_http_response}
  end

  defp parse_response(_bytes, _effective_url, _peer_pin), do: {:error, :invalid_http_response}

  defp split_head(bytes) do
    case :binary.match(bytes, "\r\n\r\n") do
      {index, 4} ->
        {binary_part(bytes, 0, index),
         binary_part(bytes, index + 4, byte_size(bytes) - index - 4)}

      :nomatch ->
        :error
    end
  end

  defp parse_response_head(head) do
    case String.split(head, "\r\n") do
      [status_line | lines] ->
        with ["HTTP/1.1", code | _] <- String.split(status_line, " ", parts: 3),
             {status, ""} when status in 100..599 <- Integer.parse(code),
             {:ok, headers} <- parse_response_headers(lines) do
          {:ok, status, headers}
        else
          _ -> {:error, :invalid_http_status}
        end

      _ ->
        {:error, :invalid_http_status}
    end
  end

  defp parse_response_headers(lines) do
    Enum.reduce_while(lines, {:ok, %{}}, fn line, {:ok, acc} ->
      case String.split(line, ":", parts: 2) do
        [name, value] ->
          key = String.downcase(name)

          if key != "" and not Map.has_key?(acc, key) and
               not String.contains?(value, ["\r", "\n", <<0>>]) do
            {:cont, {:ok, Map.put(acc, key, String.trim(value))}}
          else
            {:halt, {:error, :invalid_http_headers}}
          end

        _ ->
          {:halt, {:error, :invalid_http_headers}}
      end
    end)
  end

  defp content_length(headers) do
    if is_nil(headers["transfer-encoding"]) and is_nil(headers["content-encoding"]) do
      case Integer.parse(headers["content-length"] || "") do
        {length, ""} when length >= 0 -> {:ok, length}
        _ -> {:error, :invalid_content_length}
      end
    else
      {:error, :unsupported_http_encoding}
    end
  end

  defp remaining_ms(deadline), do: max(deadline - System.monotonic_time(:millisecond), 0)
  defp valid_digest?(value), do: is_binary(value) and Regex.match?(~r/\A[0-9a-f]{64}\z/, value)
  defp sha256(binary), do: :crypto.hash(:sha256, binary) |> Base.encode16(case: :lower)
end
