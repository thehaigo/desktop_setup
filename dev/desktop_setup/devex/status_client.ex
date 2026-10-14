defmodule DesktopSetup.Devex.StatusClient do
  @moduledoc """
  Builds and validates one status-only request from a verified bootstrap.

  No network transport is installed by default. Callers must inject a one-shot
  transport with `request/1` and `close/0` functions. The transport contract
  requires standard TLS peer verification plus the exact certificate pin,
  loopback-only routing, no redirects, no chunked transfer, and a closed
  connection before returning. This module never retries or logs credentials.
  """

  alias DesktopSetup.Devex.{RuntimeStatus, StatusBootstrap, StatusTLSClient}

  @timeout_ms 20_000
  @max_body_bytes 65_536
  @max_status_header_bytes 24_576
  @app_id ~r/\A[A-Za-z0-9-]+(?:\.[A-Za-z0-9-]+)+\z/
  @module_name ~r/\A[A-Z][A-Za-z0-9_]*(?:\.[A-Z][A-Za-z0-9_]*)*\z/
  @request_id ~r/\Adevop-\d{1,20}-\d{1,20}\z/
  @sha256 ~r/\A[0-9a-f]{64}\z/
  @runtime_keys ~w(app_id os target_arch otp_release erts_version elixir_version)
  @status_response_keys ~w(protocol protocol_version request_id operation status target audit_ref candidate_bundle_id_label target_build_id runtime_identity runtime_status vm_metrics allowed_modules loaded_module_hashes)

  defmodule Request do
    @derive {Inspect,
             only: [
               :method,
               :request_id,
               :url,
               :target_build_id,
               :timeout_ms,
               :max_body_bytes,
               :tls,
               :follow_redirects,
               :retries,
               :connection
             ]}
    defstruct [
      :request_id,
      :method,
      :url,
      :headers,
      :timeout_ms,
      :max_body_bytes,
      :max_header_bytes,
      :tls,
      :follow_redirects,
      :retries,
      :connection,
      :target_build_id
    ]
  end

  @doc "Captures live BEAM status and sends one request through an injected transport."
  def fetch_live(bootstrap, expected_target, app, transport, now \\ DateTime.utc_now())

  def fetch_live(bootstrap, expected_target, app, transport, %DateTime{} = now)
      when is_atom(app) do
    with {:ok, _grant} <- StatusBootstrap.validate(bootstrap, expected_target, now),
         {:ok, snapshot} <- RuntimeStatus.capture(app, expected_target) do
      fetch(bootstrap, expected_target, snapshot, transport, now)
    end
  rescue
    _ -> {:error, :runtime_status_unavailable}
  end

  def fetch_live(_, _, _, _, _), do: {:error, :invalid_status_exchange}

  @doc "Uses the real TLS client with app config. The caller consumes the bootstrap first."
  def fetch_live_tls(bootstrap, expected_target, app) do
    fetch_live_tls(bootstrap, expected_target, app, DateTime.utc_now())
  end

  def fetch_live_tls(bootstrap, expected_target, app, %DateTime{} = now) when is_atom(app) do
    fetch_live(bootstrap, expected_target, app, StatusTLSClient.transport(), now)
  end

  @doc "Uses the real TLS client with the explicit status-only bundle config."
  def fetch_live_tls(bootstrap, expected_target, app, runtime_config)
      when is_atom(app) and is_map(runtime_config) do
    fetch_live_tls(bootstrap, expected_target, app, runtime_config, DateTime.utc_now())
  end

  def fetch_live_tls(bootstrap, expected_target, app, runtime_config, %DateTime{} = now)
      when is_atom(app) and is_map(runtime_config) do
    fetch_live_tls(
      bootstrap,
      expected_target,
      app,
      runtime_config,
      now,
      fn _stage, _reason -> :ok end
    )
  end

  def fetch_live_tls(_, _, _, _, _), do: {:error, :invalid_status_exchange}

  @doc "Captures status and writes only allowlisted stage/reason diagnostics."
  def fetch_live_tls(
        bootstrap,
        expected_target,
        app,
        runtime_config,
        %DateTime{} = now,
        diagnostic_fun
      )
      when is_atom(app) and is_map(runtime_config) and is_function(diagnostic_fun, 2) do
    notify_diagnostic(diagnostic_fun, :vm_capture, :started)

    result =
      case RuntimeStatus.capture(app, expected_target, runtime_config) do
        {:ok, snapshot} ->
          notify_diagnostic(diagnostic_fun, :vm_capture, :complete)

          fetch(
            bootstrap,
            expected_target,
            snapshot,
            StatusTLSClient.transport(diagnostic_fun),
            now
          )

        {:error, :invalid_runtime_snapshot} ->
          {:error, :invalid_runtime_snapshot}

        _ ->
          {:error, :runtime_status_unavailable}
      end

    diagnose_fetch_result(result, diagnostic_fun)
    result
  rescue
    _ ->
      notify_diagnostic(diagnostic_fun, :vm_capture, :snapshot_unavailable)
      {:error, :runtime_status_unavailable}
  end

  def fetch_live_tls(_, _, _, _, _, _), do: {:error, :invalid_status_exchange}

  @doc "Fetches and validates one status response from a verified runtime snapshot."
  def fetch(bootstrap, expected_target, runtime_snapshot, transport, now \\ DateTime.utc_now())

  def fetch(bootstrap, expected_target, runtime_snapshot, transport, %DateTime{} = now) do
    with {:ok, grant} <- StatusBootstrap.validate(bootstrap, expected_target, now),
         :ok <- RuntimeStatus.validate_snapshot(runtime_snapshot, expected_target),
         {:ok, request_fun, close_fun} <- transport_functions(transport) do
      request = build_request(grant, runtime_snapshot, now)
      response = safe_request(request_fun, request)
      close_result = safe_close(close_fun)

      case {response, close_result} do
        {{:ok, raw_response}, :ok} ->
          validate_response(raw_response, request, grant.target)

        {{:error, :timeout}, :ok} ->
          {:error, :transport_timeout}

        {{:error, reason}, :ok}
        when reason in [
               :tls_unavailable,
               :tls_connection_failed,
               :certificate_pin_mismatch,
               :send_failed,
               :invalid_http_response,
               :response_too_large,
               :transport_failure
             ] ->
          {:error, reason}

        {{:error, _reason}, :ok} ->
          {:error, :transport_failure}

        {_, {:error, _reason}} ->
          {:error, :transport_close_failure}
      end
    end
  rescue
    _ -> {:error, :invalid_status_exchange}
  end

  def fetch(_, _, _, _, _), do: {:error, :invalid_status_exchange}

  def max_body_bytes, do: @max_body_bytes
  def timeout_ms, do: @timeout_ms

  defp build_request(grant, snapshot, now) do
    endpoint = grant.endpoint
    request_id = request_id(now)

    encoded_snapshot =
      snapshot
      |> :json.encode()
      |> IO.iodata_to_binary()
      |> Base.url_encode64(padding: false)

    %Request{
      request_id: request_id,
      method: :get,
      url: "https://#{endpoint["host"]}:#{endpoint["port"]}#{endpoint["path"]}",
      headers: [
        {"accept", "application/json"},
        {"authorization", "Bearer #{grant.capability}"},
        {"connection", "close"},
        {"x-elixir-desktop-request-id", request_id},
        {"x-elixir-desktop-runtime-status", encoded_snapshot}
      ],
      timeout_ms: @timeout_ms,
      max_body_bytes: @max_body_bytes,
      max_header_bytes: @max_status_header_bytes,
      tls: %{
        verify: :verify_peer,
        hostname: endpoint["host"],
        server_certificate_sha256: grant.server_certificate_sha256
      },
      follow_redirects: false,
      retries: 0,
      connection: :close,
      target_build_id: snapshot["target_build_id"]
    }
  end

  defp transport_functions(%{request: request, close: close} = transport)
       when map_size(transport) == 2 and is_function(request, 1) and is_function(close, 0),
       do: {:ok, request, close}

  defp transport_functions(_), do: {:error, :transport_unavailable}

  defp safe_request(request_fun, request) do
    case request_fun.(request) do
      {:ok, response} ->
        {:ok, response}

      {:error, :timeout} ->
        {:error, :timeout}

      {:error, reason}
      when reason in [
             :tls_unavailable,
             :tls_connection_failed,
             :certificate_pin_mismatch,
             :send_failed,
             :invalid_http_response,
             :response_too_large,
             :transport_failure
           ] ->
        {:error, reason}

      {:error, _reason} ->
        {:error, :transport_failure}

      _ ->
        {:error, :invalid_transport_response}
    end
  rescue
    _ -> {:error, :transport_failure}
  catch
    _, _ -> {:error, :transport_failure}
  end

  defp safe_close(close_fun) do
    case close_fun.() do
      :ok -> :ok
      _ -> {:error, :close_failed}
    end
  rescue
    _ -> {:error, :close_failed}
  catch
    _, _ -> {:error, :close_failed}
  end

  defp diagnose_fetch_result({:ok, _status}, diagnostic_fun),
    do: notify_diagnostic(diagnostic_fun, :response_validation, :complete)

  defp diagnose_fetch_result({:error, :invalid_runtime_snapshot}, diagnostic_fun),
    do: notify_diagnostic(diagnostic_fun, :vm_capture, :snapshot_invalid)

  defp diagnose_fetch_result({:error, :runtime_status_unavailable}, diagnostic_fun),
    do: notify_diagnostic(diagnostic_fun, :vm_capture, :snapshot_unavailable)

  defp diagnose_fetch_result({:error, :tls_unavailable}, diagnostic_fun),
    do: notify_diagnostic(diagnostic_fun, :tls_setup, :ssl_unavailable)

  defp diagnose_fetch_result({:error, :tls_connection_failed}, diagnostic_fun),
    do: notify_diagnostic(diagnostic_fun, :tls_handshake, :connection_failed)

  defp diagnose_fetch_result({:error, :certificate_pin_mismatch}, diagnostic_fun),
    do: notify_diagnostic(diagnostic_fun, :certificate_pin, :mismatch)

  defp diagnose_fetch_result({:error, :transport_timeout}, diagnostic_fun),
    do: notify_diagnostic(diagnostic_fun, :timeout, :response_timeout)

  defp diagnose_fetch_result({:error, :send_failed}, diagnostic_fun),
    do: notify_diagnostic(diagnostic_fun, :http_request, :send_failed)

  defp diagnose_fetch_result({:error, :http_status_rejected}, diagnostic_fun),
    do: notify_diagnostic(diagnostic_fun, :authentication, :rejected)

  defp diagnose_fetch_result({:error, :authentication_required}, diagnostic_fun),
    do: notify_diagnostic(diagnostic_fun, :authentication, :rejected)

  defp diagnose_fetch_result({:error, :authentication_expired}, diagnostic_fun),
    do: notify_diagnostic(diagnostic_fun, :authentication, :expired)

  defp diagnose_fetch_result({:error, :invalid_http_request}, diagnostic_fun),
    do: notify_diagnostic(diagnostic_fun, :http_request, :request_rejected)

  defp diagnose_fetch_result({:error, :invalid_http_response}, diagnostic_fun),
    do: notify_diagnostic(diagnostic_fun, :response_validation, :invalid_headers)

  defp diagnose_fetch_result({:error, :invalid_status_response}, diagnostic_fun),
    do: notify_diagnostic(diagnostic_fun, :response_validation, :invalid_document)

  defp diagnose_fetch_result({:error, _reason}, diagnostic_fun),
    do: notify_diagnostic(diagnostic_fun, :response_validation, :http_rejected)

  defp notify_diagnostic(diagnostic_fun, stage, reason) do
    _ = diagnostic_fun.(stage, reason)
    :ok
  rescue
    _ -> :ok
  catch
    _, _ -> :ok
  end

  defp validate_response(
         %{
           status: 200,
           headers: headers,
           body: body,
           peer_certificate_sha256: peer_pin,
           effective_url: url,
           redirect_count: 0
         },
         request,
         expected_target
       )
       when is_binary(body) and is_binary(peer_pin) and is_binary(url) do
    with true <- url == request.url,
         true <- peer_pin == request.tls.server_certificate_sha256,
         true <- byte_size(body) <= @max_body_bytes,
         {:ok, normalized} <- normalize_headers(headers),
         {:ok, json_body} <- validate_headers(normalized, body),
         decoded when is_map(decoded) <- :json.decode(json_body),
         {:ok, status} <- sanitize_status(decoded, expected_target, request) do
      {:ok, status}
    else
      false -> {:error, :invalid_status_response}
      {:error, _reason} -> {:error, :invalid_status_response}
      _ -> {:error, :invalid_status_response}
    end
  rescue
    _ -> {:error, :invalid_status_response}
  end

  defp validate_response(%{status: status}, _request, _target)
       when is_integer(status) and status in 300..399,
       do: {:error, :redirect_rejected}

  defp validate_response(%{status: 403, body: body}, _request, _target) when is_binary(body) do
    case :json.decode(body) do
      %{
        "protocol" => "elixir-desktop-dev-control",
        "protocol_version" => 1,
        "operation" => "status",
        "status" => "blocked",
        "reason" => "authentication_required"
      } ->
        {:error, :authentication_required}

      %{
        "protocol" => "elixir-desktop-dev-control",
        "protocol_version" => 1,
        "operation" => "status",
        "status" => "blocked",
        "reason" => "authentication_expired"
      } ->
        {:error, :authentication_expired}

      %{
        "protocol" => "elixir-desktop-dev-control",
        "protocol_version" => 1,
        "operation" => "status",
        "status" => "blocked",
        "reason" => "invalid_http_request"
      } ->
        {:error, :invalid_http_request}

      _ ->
        {:error, :http_status_rejected}
    end
  rescue
    _ -> {:error, :http_status_rejected}
  end

  defp validate_response(%{status: status}, _request, _target)
       when is_integer(status) and status != 200,
       do: {:error, :http_status_rejected}

  defp validate_response(_, _, _), do: {:error, :invalid_status_response}

  defp normalize_headers(headers) when is_map(headers),
    do: normalize_headers(Map.to_list(headers))

  defp normalize_headers(headers) when is_list(headers) do
    Enum.reduce_while(headers, {:ok, %{}}, fn
      {name, value}, {:ok, acc} when is_binary(name) and is_binary(value) ->
        name = String.downcase(name)

        if Map.has_key?(acc, name) do
          {:halt, {:error, :duplicate_http_header}}
        else
          {:cont, {:ok, Map.put(acc, name, String.trim(value))}}
        end

      _, _ ->
        {:halt, {:error, :invalid_http_headers}}
    end)
  end

  defp normalize_headers(_), do: {:error, :invalid_http_headers}

  defp validate_headers(headers, body) do
    content_type = Map.get(headers, "content-type", "")
    content_length = Map.get(headers, "content-length")
    transfer_encoding = Map.get(headers, "transfer-encoding")
    content_encoding = Map.get(headers, "content-encoding")

    with true <-
           String.downcase(String.split(content_type, ";", parts: 2) |> hd()) ==
             "application/json",
         true <- is_nil(transfer_encoding),
         true <- content_encoding in [nil, "identity"],
         {:ok, declared_length} <- parse_content_length(content_length),
         true <- declared_length == byte_size(body),
         true <- declared_length <= @max_body_bytes do
      {:ok, body}
    else
      _ -> {:error, :invalid_http_entity}
    end
  end

  defp parse_content_length(value) when is_binary(value) do
    case Integer.parse(value) do
      {length, ""} when length >= 0 -> {:ok, length}
      _ -> {:error, :invalid_content_length}
    end
  end

  defp parse_content_length(_), do: {:error, :missing_content_length}

  defp sanitize_status(response, expected_target, request) do
    with true <- Enum.sort(Map.keys(response)) == Enum.sort(@status_response_keys),
         true <- response["protocol"] == "elixir-desktop-dev-control",
         true <- response["protocol_version"] == 1,
         true <- response["operation"] == "status",
         true <- response["status"] == "success",
         true <- response["target"] == expected_target,
         true <- response["request_id"] == request.request_id,
         request_id when is_binary(request_id) <- response["request_id"],
         true <- Regex.match?(@request_id, request_id),
         true <- response["audit_ref"] == request_id,
         build_id when is_binary(build_id) <- response["target_build_id"],
         true <- Regex.match?(@sha256, build_id),
         true <- build_id == request.target_build_id,
         true <- response["candidate_bundle_id_label"] == build_id,
         {:ok, identity} <-
           sanitize_runtime_identity(response["runtime_identity"], expected_target),
         {:ok, runtime_status} <- sanitize_runtime_status(response["runtime_status"], build_id),
         {:ok, vm_metrics} <- RuntimeStatus.normalize_vm_metrics(response["vm_metrics"]),
         {:ok, modules} <- sanitize_modules(response["allowed_modules"]),
         {:ok, loaded} <- sanitize_loaded_hashes(response["loaded_module_hashes"]),
         true <- Enum.all?(Map.keys(loaded), &(&1 in modules)) do
      {:ok,
       %{
         "protocol" => "elixir-desktop-dev-control",
         "protocol_version" => 1,
         "request_id" => request_id,
         "operation" => "status",
         "status" => "success",
         "target" => expected_target,
         "audit_ref" => request_id,
         "target_build_id" => build_id,
         "candidate_bundle_id_label" => build_id,
         "runtime_identity" => identity,
         "runtime_status" => runtime_status,
         "vm_metrics" => vm_metrics,
         "allowed_modules" => modules,
         "loaded_module_hashes" => loaded
       }}
    else
      _ -> {:error, :invalid_status_document}
    end
  end

  defp sanitize_runtime_identity(identity, target) when is_map(identity) do
    if Enum.sort(Map.keys(identity)) == Enum.sort(@runtime_keys) and
         Enum.all?(@runtime_keys, fn key ->
           value = identity[key]

           is_binary(value) and byte_size(value) in 1..128 and
             not String.contains?(value, ["\n", "\r", <<0>>])
         end) and Regex.match?(@app_id, identity["app_id"]) and
         identity["app_id"] == target["app_id"] and identity["os"] in ["ios", "android"] and
         identity["os"] == target["os"] do
      {:ok, Map.take(identity, @runtime_keys)}
    else
      {:error, :invalid_runtime_identity}
    end
  end

  defp sanitize_runtime_identity(_, _), do: {:error, :invalid_runtime_identity}

  defp sanitize_runtime_status(status, expected_build_id) when is_map(status) do
    profile = status["runtime_profile"]

    if Enum.sort(Map.keys(status)) ==
         Enum.sort(~w(app_version app_build_id runtime_profile loaded_module_count)) and
         is_binary(status["app_version"]) and byte_size(status["app_version"]) in 1..128 and
         not String.contains?(status["app_version"], ["\n", "\r", <<0>>]) and
         status["app_build_id"] == expected_build_id and is_map(profile) and
         Enum.sort(Map.keys(profile)) == Enum.sort(~w(database nifs)) and
         profile["database"] in ["none", "sqlite", "postgresql"] and
         profile["nifs"] in ["none", "exqlite"] and
         is_integer(status["loaded_module_count"]) and
         status["loaded_module_count"] in 0..1_000_000 do
      {:ok, status}
    else
      {:error, :invalid_runtime_status}
    end
  end

  defp sanitize_runtime_status(_, _), do: {:error, :invalid_runtime_status}

  defp sanitize_modules(modules) when is_list(modules) and length(modules) <= 64 do
    if Enum.all?(modules, &(is_binary(&1) and Regex.match?(@module_name, &1))) do
      {:ok, modules |> Enum.uniq() |> Enum.sort()}
    else
      {:error, :invalid_module_list}
    end
  end

  defp sanitize_modules(_), do: {:error, :invalid_module_list}

  defp sanitize_loaded_hashes(hashes) when is_map(hashes) and map_size(hashes) <= 64 do
    if Enum.all?(hashes, fn {name, digest} ->
         is_binary(name) and Regex.match?(@module_name, name) and is_binary(digest) and
           Regex.match?(@sha256, digest)
       end) do
      {:ok, hashes}
    else
      {:error, :invalid_loaded_module_hashes}
    end
  end

  defp sanitize_loaded_hashes(_), do: {:error, :invalid_loaded_module_hashes}

  defp request_id(now) do
    timestamp = DateTime.to_unix(now, :microsecond)
    sequence = System.unique_integer([:positive, :monotonic])
    "devop-#{timestamp}-#{sequence}"
  end
end
