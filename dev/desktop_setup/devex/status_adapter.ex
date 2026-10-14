defmodule DesktopSetup.Devex.StatusAdapter do
  @moduledoc """
  Handles exactly one authenticated, read-only status GET after TLS termination.

  The platform host must bind only `127.0.0.1`, validate the peer certificate
  pin on the client side, and call this adapter with one parsed HTTP/1.1 request.
  This module does not open sockets, create credentials, or log headers. Runtime
  status is produced by `RuntimeStatus.capture/2` in the target BEAM and carried
  in a bounded, explicit allowlist header.
  """

  alias DesktopSetup.Devex.{DevProtocol, ReplayGuard, RuntimeStatus, StatusBootstrap}

  @request_id ~r/\Adevop-\d{1,20}-\d{1,20}\z/
  @max_header_bytes 24_576
  @allowed_headers ~w(accept authorization connection host x-elixir-desktop-request-id x-elixir-desktop-runtime-status)
  @audit_fields ~w(event request_id operation phase decision principal_id target candidate_bundle_id_label module payload_sha256 payload_size_bytes previous_module_sha256 recorded_at)

  @doc "Validates and dispatches one parsed status-only HTTP request without opening a listener."
  def handle(request, opts, now \\ DateTime.utc_now())

  def handle(request, opts, %DateTime{} = now) when is_map(request) and is_map(opts) do
    with {:ok, adapter} <- validate_options(opts),
         {:ok, grant} <- StatusBootstrap.validate(adapter.bootstrap, adapter.expected_target, now),
         {:ok, parsed} <- validate_http_request(request, grant),
         :ok <- authorize(parsed.authorization, grant.capability),
         {:ok, snapshot} <- decode_snapshot(parsed.encoded_snapshot, grant.target),
         {:ok, session} <- authenticated_session(grant, adapter.expected_target, now) do
      dispatch_status(parsed.request_id, snapshot, session, adapter, now)
    else
      {:error, reason} -> blocked(reason)
    end
  rescue
    _ -> blocked(:invalid_status_exchange)
  catch
    _, _ -> blocked(:invalid_status_exchange)
  end

  def handle(_, _, _), do: blocked(:invalid_status_exchange)

  defp validate_options(opts) do
    expected = [:bootstrap, :expected_target, :replay_guard, :audit]

    if Enum.sort(Map.keys(opts)) == Enum.sort(expected) and is_pid(opts.replay_guard) and
         Process.alive?(opts.replay_guard) and is_function(opts.audit, 1) do
      {:ok, opts}
    else
      {:error, :adapter_unavailable}
    end
  end

  defp validate_http_request(request, grant) do
    with true <- Map.keys(request) |> Enum.sort() == Enum.sort([:method, :path, :headers, :body]),
         true <- request.method == "GET",
         true <- request.path == "/v1/status",
         true <- request.body in [nil, "", <<>>],
         {:ok, headers} <- normalize_headers(request.headers),
         true <- Map.keys(headers) |> Enum.sort() == Enum.sort(@allowed_headers),
         true <- headers["host"] == "#{grant.endpoint["host"]}:#{grant.endpoint["port"]}",
         true <- headers["accept"] == "application/json",
         true <- headers["connection"] == "close",
         request_id when is_binary(request_id) <- headers["x-elixir-desktop-request-id"],
         true <- Regex.match?(@request_id, request_id),
         encoded when is_binary(encoded) <- headers["x-elixir-desktop-runtime-status"],
         true <- byte_size(encoded) <= @max_header_bytes do
      {:ok,
       %{
         request_id: request_id,
         authorization: headers["authorization"],
         encoded_snapshot: encoded
       }}
    else
      _ -> {:error, :invalid_http_request}
    end
  end

  defp normalize_headers(headers) when is_map(headers),
    do: normalize_headers(Map.to_list(headers))

  defp normalize_headers(headers) when is_list(headers) do
    Enum.reduce_while(headers, {:ok, %{}}, fn
      {name, value}, {:ok, acc} when is_binary(name) and is_binary(value) ->
        key = String.downcase(name)

        if key in @allowed_headers and not Map.has_key?(acc, key) and
             not String.contains?(value, ["\r", "\n", <<0>>]) do
          {:cont, {:ok, Map.put(acc, key, String.trim(value))}}
        else
          {:halt, {:error, :invalid_http_headers}}
        end

      _, _ ->
        {:halt, {:error, :invalid_http_headers}}
    end)
  end

  defp normalize_headers(_), do: {:error, :invalid_http_headers}

  defp authorize("Bearer " <> presented, expected) do
    if byte_size(presented) == byte_size(expected) and
         :crypto.hash_equals(:crypto.hash(:sha256, presented), :crypto.hash(:sha256, expected)),
       do: :ok,
       else: {:error, :authentication_required}
  end

  defp authorize(_, _), do: {:error, :authentication_required}

  defp decode_snapshot(encoded, target) do
    with {:ok, json} <- Base.url_decode64(encoded, padding: false),
         true <- byte_size(json) <= @max_header_bytes,
         snapshot when is_map(snapshot) <- :json.decode(json),
         :ok <- RuntimeStatus.validate_snapshot(snapshot, target) do
      {:ok, snapshot}
    else
      _ -> {:error, :invalid_runtime_snapshot}
    end
  rescue
    _ -> {:error, :invalid_runtime_snapshot}
  end

  defp authenticated_session(grant, expected_target, now) do
    with {:ok, expires_at, _offset} <- DateTime.from_iso8601(grant.expires_at),
         true <-
           DateTime.diff(expires_at, now, :microsecond) in 1..(StatusBootstrap.max_lifetime_seconds() *
                                                                 1_000_000) do
      session_id = :crypto.hash(:sha256, grant.capability) |> Base.encode16(case: :lower)

      {:ok,
       %{
         authenticated: true,
         principal_id: "status-bootstrap",
         session_id: session_id,
         authorized_operation: "status",
         authorized_target: expected_target,
         authorized_app_id: expected_target["app_id"],
         authorized_module: nil,
         expires_at: expires_at
       }}
    else
      _ -> {:error, :authentication_expired}
    end
  end

  defp dispatch_status(request_id, snapshot, session, adapter, now) do
    target = %{
      "target" => snapshot["target"],
      "build_id" => snapshot["target_build_id"],
      "runtime_identity" => snapshot["runtime_identity"],
      "runtime_status" => snapshot["runtime_status"],
      "vm_metrics" => snapshot["vm_metrics"],
      "allowlist" => Map.new(snapshot["allowed_modules"], &{&1, %{"restart_required" => false}}),
      "loaded_module_hashes" => snapshot["loaded_module_hashes"]
    }

    issued_at = DateTime.to_iso8601(now)
    grant_expiry = session.expires_at

    request_expiry =
      min_datetime(grant_expiry, DateTime.add(now, DevProtocol.request_ttl_seconds(), :second))

    internal_request = %{
      "protocol" => "elixir-desktop-dev-control",
      "protocol_version" => DevProtocol.protocol_version(),
      "request_id" => request_id,
      "operation" => "status",
      "issued_at" => issued_at,
      "expires_at" => DateTime.to_iso8601(request_expiry),
      "target" => snapshot["target"],
      "expected_runtime" => snapshot["runtime_identity"],
      "candidate_bundle_id_label" => snapshot["target_build_id"],
      "expected_target_build_id" => :null
    }

    callbacks = %{
      audit: fn event -> safe_audit(adapter.audit, event) end,
      claim_request: fn session_id, id, operation, expiry, current ->
        ReplayGuard.claim(adapter.replay_guard, session_id, id, operation, expiry, current)
      end
    }

    response = DevProtocol.handle(internal_request, target, session, callbacks, now)
    http_status = if response["status"] == "success", do: 200, else: 403
    body = response |> :json.encode() |> IO.iodata_to_binary()

    if byte_size(body) <= 65_536 do
      %{
        status: http_status,
        headers: [
          {"content-type", "application/json"},
          {"content-length", Integer.to_string(byte_size(body))},
          {"connection", "close"}
        ],
        body: body
      }
    else
      blocked(:response_too_large)
    end
  end

  defp safe_audit(audit, event) do
    sanitized = Map.take(event, @audit_fields)

    case audit.(sanitized) do
      :ok -> :ok
      _ -> {:error, :audit_unavailable}
    end
  rescue
    _ -> {:error, :audit_unavailable}
  catch
    _, _ -> {:error, :audit_unavailable}
  end

  defp min_datetime(left, right),
    do: if(DateTime.compare(left, right) == :lt, do: left, else: right)

  defp blocked(reason) do
    reason =
      if reason in [
           :authentication_required,
           :authentication_expired,
           :invalid_http_request,
           :invalid_runtime_snapshot,
           :adapter_unavailable,
           :invalid_bootstrap,
           :invalid_target,
           :target_mismatch,
           :invalid_endpoint,
           :invalid_certificate_pin,
           :invalid_capability,
           :invalid_or_expired_grant,
           :response_too_large
         ],
         do: Atom.to_string(reason),
         else: "status_exchange_rejected"

    body =
      %{
        "protocol" => "elixir-desktop-dev-control",
        "protocol_version" => DevProtocol.protocol_version(),
        "operation" => "status",
        "status" => "blocked",
        "reason" => reason
      }
      |> :json.encode()
      |> IO.iodata_to_binary()

    %{
      status: 403,
      headers: [
        {"content-type", "application/json"},
        {"content-length", Integer.to_string(byte_size(body))},
        {"connection", "close"}
      ],
      body: body
    }
  end
end
