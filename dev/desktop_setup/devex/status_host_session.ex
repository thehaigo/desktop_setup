defmodule DesktopSetup.Devex.StatusHostSession do
  @moduledoc """
  Coordinates one explicitly approved status-only target exchange.

  Callers supply the one-shot capability, TLS server options, target staging,
  launch, and cleanup adapters. This module binds the listener to loopback,
  builds a target-bound bootstrap after choosing the ephemeral port, stages the
  verified status bundle, waits for one request, and closes/cleans up on every
  path. It never handles reload payloads or invokes the native UI Bridge.
  """

  alias DesktopSetup.Devex.{
    StatusBootstrap,
    StatusDevBundle,
    StatusDiagnostic,
    StatusHostListener
  }

  @required_keys [
    :confirmed_target_access,
    :target,
    :bundle_path,
    :certificate_der,
    :capability,
    :ssl_options,
    :replay_guard,
    :audit,
    :stage,
    :launch,
    :cleanup
  ]
  @optional_keys [:listener_module, :diagnostic]
  @target_diagnostic_wait_ms 1_000
  @target_diagnostic_poll_ms 50

  @doc "Runs one status-only exchange; it is never called by plan mode."
  def run(opts, now \\ DateTime.utc_now())

  def run(opts, %DateTime{} = now) when is_map(opts) do
    listener_module = Map.get(opts, :listener_module, StatusHostListener)

    with :ok <- validate_options(opts, listener_module),
         {:ok, bundle} <- safe_bundle_verify(opts.bundle_path),
         true <- bundle.manifest["target"] == opts.target,
         {:ok, listener} <- safe_listener_open(listener_module, opts.ssl_options) do
      result = exchange(listener_module, listener, bundle, opts, now)
      close_result = safe_listener_close(listener_module, listener)
      {result, target_diagnostic} = safe_target_diagnostic(opts, result)
      cleanup_result = safe_cleanup(opts.cleanup, opts.target)

      finish(result, target_diagnostic, close_result, cleanup_result)
    else
      false -> status_failure(:preflight, :bundle_config_invalid)
      {:error, :invalid_status_session} -> status_failure(:preflight, :invalid_options)
      {:error, :bundle_config_invalid} -> status_failure(:preflight, :bundle_config_invalid)
      {:error, {:listener_open_failed, cleanup_state}} -> listener_open_failure(cleanup_state)
    end
  rescue
    _ -> status_failure(:preflight, :invalid_options)
  catch
    _, _ -> status_failure(:preflight, :invalid_options)
  end

  def run(_, _), do: status_failure(:preflight, :invalid_options)

  defp finish(result, target_diagnostic, close_result, cleanup_result) do
    if match?({:ok, _status}, result) and close_result == :ok and cleanup_result == :ok do
      {:ok, elem(result, 1)}
    else
      diagnostic =
        case result do
          {:error, host_diagnostic} ->
            case StatusDiagnostic.validate(host_diagnostic) do
              {:ok, valid_host_diagnostic} when is_map(target_diagnostic) ->
                prefer_target_diagnostic(valid_host_diagnostic, target_diagnostic)

              {:ok, valid_host_diagnostic} ->
                valid_host_diagnostic

              _ ->
                validate_target_diagnostic(target_diagnostic)
            end

          _ ->
            nil
        end

      cleanup = %{
        host_listener: cleanup_state(close_result),
        target_files: cleanup_state(cleanup_result)
      }

      diagnostic = diagnostic || cleanup_diagnostic(close_result, cleanup_result)

      cleanup_unconfirmed? = Enum.any?(cleanup, fn {_scope, state} -> state == :unconfirmed end)

      if cleanup_unconfirmed? do
        {:error,
         {:status_session_failure,
          %{
            failure_code: :cleanup_unconfirmed,
            diagnostic: diagnostic,
            cleanup: cleanup
          }}}
      else
        {:error, {:status_exchange_failed, diagnostic}}
      end
    end
  end

  defp cleanup_state(:ok), do: :complete
  defp cleanup_state(_), do: :unconfirmed

  defp validate_target_diagnostic(diagnostic) do
    case StatusDiagnostic.validate(diagnostic) do
      {:ok, valid} -> valid
      _ -> nil
    end
  end

  defp exchange(listener_module, listener, bundle, opts, now) do
    bootstrap = bootstrap(opts, listener.port, now)

    with {:ok, _grant} <- StatusBootstrap.validate(bootstrap, opts.target, now),
         :ok <- safe_stage(opts.stage, bundle.path, bootstrap, opts.target),
         :ok <- safe_launch(opts.launch, opts.target),
         {:ok, response} <-
           listener_module.serve_once(
             listener,
             adapter_options(bootstrap, opts),
             20_000,
             now
           ),
         {:ok, decoded} <- validate_listener_response(response, opts.target) do
      {:ok, decoded}
    else
      {:error, :target_stage_failed} ->
        status_failure(:target_staging, :stage_failed)

      {:error, :target_launch_failed} ->
        status_failure(:target_launch, :launch_failed)

      {:error, :target_request_timeout} ->
        status_failure(:timeout, :target_request_timeout)

      {:error, :listener_accept_failed} ->
        status_failure(:host_listener, :accept_failed)

      {:error, :tls_handshake_failed} ->
        status_failure(:tls_handshake, :handshake_failed)

      {:error, :invalid_http_request} ->
        status_failure(:http_request, :request_rejected)

      {:error, :response_send_failed} ->
        status_failure(:response_validation, :response_send_failed)

      {:error, :status_bundle_mismatch} ->
        status_failure(:target_staging, :bundle_mismatch)

      {:error, _} ->
        status_failure(:response_validation, :invalid_document)

      _ ->
        status_failure(:response_validation, :invalid_document)
    end
  rescue
    _ -> status_failure(:response_validation, :invalid_document)
  catch
    _, _ -> status_failure(:response_validation, :invalid_document)
  end

  defp status_failure(stage, reason),
    do: {:error, StatusDiagnostic.new(stage, reason, :host)}

  defp safe_bundle_verify(path) do
    case StatusDevBundle.verify(path) do
      {:ok, bundle} -> {:ok, bundle}
      _ -> {:error, :bundle_config_invalid}
    end
  rescue
    _ -> {:error, :bundle_config_invalid}
  catch
    _, _ -> {:error, :bundle_config_invalid}
  end

  defp safe_listener_open(listener_module, ssl_options) do
    if function_exported?(listener_module, :open_detailed, 2) do
      case listener_module.open_detailed(0, ssl_options) do
        {:ok, listener} ->
          {:ok, listener}

        {:error, _reason, cleanup_state}
        when cleanup_state in [:complete, :not_started, :unconfirmed] ->
          {:error, {:listener_open_failed, cleanup_state}}

        _ ->
          {:error, {:listener_open_failed, :unconfirmed}}
      end
    else
      case listener_module.open(0, ssl_options) do
        {:ok, listener} -> {:ok, listener}
        _ -> {:error, {:listener_open_failed, :unconfirmed}}
      end
    end
  rescue
    _ -> {:error, {:listener_open_failed, :unconfirmed}}
  catch
    _, _ -> {:error, {:listener_open_failed, :unconfirmed}}
  end

  defp listener_open_failure(cleanup_state) do
    failure_code =
      if cleanup_state == :unconfirmed, do: :cleanup_unconfirmed, else: :status_exchange_failed

    {:error,
     {:status_session_failure,
      %{
        failure_code: failure_code,
        diagnostic: StatusDiagnostic.new(:host_listener, :open_failed),
        cleanup: %{host_listener: cleanup_state, target_files: :not_started}
      }}}
  end

  defp safe_listener_close(listener_module, listener) do
    case listener_module.close(listener) do
      :ok -> :ok
      _ -> {:error, :listener_close_failed}
    end
  rescue
    _ -> {:error, :listener_close_failed}
  catch
    _, _ -> {:error, :listener_close_failed}
  end

  defp validate_options(opts, listener_module) do
    keys = Map.keys(opts)
    extra_keys = keys -- @required_keys

    with true <- Enum.all?(@required_keys, &Map.has_key?(opts, &1)),
         true <- Enum.all?(extra_keys, &(&1 in @optional_keys)),
         true <- opts.confirmed_target_access == true,
         true <- valid_target?(opts.target),
         true <- is_binary(opts.bundle_path),
         true <- is_binary(opts.certificate_der) and byte_size(opts.certificate_der) in 1..65_536,
         true <- is_binary(opts.capability),
         true <- is_list(opts.ssl_options),
         true <- is_pid(opts.replay_guard) and Process.alive?(opts.replay_guard),
         true <- is_function(opts.audit, 1),
         true <- is_function(opts.stage, 3),
         true <- is_function(opts.launch, 1),
         true <- is_function(opts.cleanup, 1),
         true <- is_nil(Map.get(opts, :diagnostic)) or is_function(opts.diagnostic, 1),
         true <- listener_module_available?(listener_module) do
      :ok
    else
      _ -> {:error, :invalid_status_session}
    end
  end

  defp listener_module_available?(module) when is_atom(module) do
    case Code.ensure_loaded(module) do
      {:module, ^module} ->
        function_exported?(module, :open, 2) and function_exported?(module, :serve_once, 4) and
          function_exported?(module, :close, 1)

      _ ->
        false
    end
  rescue
    _ -> false
  catch
    _, _ -> false
  end

  defp listener_module_available?(_), do: false

  defp bootstrap(opts, port, now) do
    %{
      "schema_version" => 1,
      "operation" => "status",
      "target" => opts.target,
      "endpoint" => %{
        "scheme" => "https",
        "host" => "127.0.0.1",
        "port" => port,
        "path" => "/v1/status"
      },
      "server_certificate_sha256" => sha256(opts.certificate_der),
      "capability" => opts.capability,
      "issued_at" => DateTime.to_iso8601(now),
      "expires_at" =>
        DateTime.add(now, StatusBootstrap.max_lifetime_seconds(), :second)
        |> DateTime.to_iso8601()
    }
  end

  defp adapter_options(bootstrap, opts) do
    %{
      bootstrap: bootstrap,
      expected_target: opts.target,
      replay_guard: opts.replay_guard,
      audit: opts.audit
    }
  end

  defp safe_stage(stage, bundle_path, bootstrap, target) do
    case stage.(bundle_path, bootstrap, target) do
      :ok -> :ok
      _ -> {:error, :target_stage_failed}
    end
  rescue
    _ -> {:error, :target_stage_failed}
  catch
    _, _ -> {:error, :target_stage_failed}
  end

  defp safe_launch(launch, target) do
    case launch.(target) do
      :ok -> :ok
      _ -> {:error, :target_launch_failed}
    end
  rescue
    _ -> {:error, :target_launch_failed}
  catch
    _, _ -> {:error, :target_launch_failed}
  end

  defp safe_cleanup(cleanup, target) do
    case cleanup.(target) do
      :ok ->
        :ok

      {:error, reason}
      when reason in [:status_root_unconfirmed, :owned_parent_unconfirmed] ->
        {:error, reason}

      _ ->
        {:error, :target_cleanup_failed}
    end
  rescue
    _ -> {:error, :target_cleanup_failed}
  catch
    _, _ -> {:error, :target_cleanup_failed}
  end

  defp cleanup_diagnostic(close_result, cleanup_result) do
    cond do
      close_result != :ok ->
        StatusDiagnostic.new(:cleanup, :listener_unconfirmed)

      cleanup_result == {:error, :status_root_unconfirmed} ->
        StatusDiagnostic.new(:cleanup, :status_root_unconfirmed)

      cleanup_result == {:error, :owned_parent_unconfirmed} ->
        StatusDiagnostic.new(:cleanup, :owned_parent_unconfirmed)

      cleanup_result != :ok ->
        StatusDiagnostic.new(:cleanup, :target_files_unconfirmed)

      true ->
        nil
    end
  end

  defp safe_target_diagnostic(opts, result) do
    case Map.get(opts, :diagnostic) do
      callback when is_function(callback, 1) ->
        diagnostic = read_target_diagnostic(callback, opts.target)

        if match?({:ok, _}, result) do
          case await_target_response_diagnostic(
                 callback,
                 opts.target,
                 diagnostic,
                 System.monotonic_time(:millisecond) + @target_diagnostic_wait_ms,
                 if(target_response_complete?(diagnostic), do: 1, else: 0)
               ) do
            {:ok, complete_diagnostic} ->
              {result, complete_diagnostic}

            {:error, diagnostic_failure} ->
              {{:error, diagnostic_failure}, diagnostic}
          end
        else
          {result, diagnostic}
        end

      _ ->
        if match?({:ok, _}, result) do
          diagnostic = StatusDiagnostic.new(:target_diagnostic, :marker_missing)
          {{:error, diagnostic}, nil}
        else
          {result, nil}
        end
    end
  rescue
    _ ->
      if match?({:ok, _}, result) do
        diagnostic = StatusDiagnostic.new(:target_diagnostic, :marker_missing)
        {{:error, diagnostic}, nil}
      else
        {result, nil}
      end
  catch
    _, _ ->
      if match?({:ok, _}, result) do
        diagnostic = StatusDiagnostic.new(:target_diagnostic, :marker_missing)
        {{:error, diagnostic}, nil}
      else
        {result, nil}
      end
  end

  defp await_target_response_diagnostic(callback, target, diagnostic, deadline, stable_reads) do
    cond do
      stable_reads >= 2 ->
        {:ok, diagnostic}

      match?(%{"source" => "host"}, diagnostic) ->
        {:error, StatusDiagnostic.new(:target_diagnostic, :marker_invalid)}

      System.monotonic_time(:millisecond) >= deadline ->
        {:error, StatusDiagnostic.new(:target_diagnostic, :marker_missing)}

      true ->
        remaining = deadline - System.monotonic_time(:millisecond)
        Process.sleep(min(@target_diagnostic_poll_ms, max(remaining, 1)))

        case read_target_diagnostic(callback, target) do
          %{"source" => "target"} = next_diagnostic ->
            next_stable_reads =
              if target_response_complete?(next_diagnostic), do: stable_reads + 1, else: 0

            await_target_response_diagnostic(
              callback,
              target,
              next_diagnostic,
              deadline,
              next_stable_reads
            )

          %{"source" => "host"} ->
            {:error, StatusDiagnostic.new(:target_diagnostic, :marker_invalid)}

          _ ->
            await_target_response_diagnostic(callback, target, nil, deadline, 0)
        end
    end
  end

  defp read_target_diagnostic(callback, target) do
    case callback.(target) do
      {:ok, diagnostic} ->
        case StatusDiagnostic.validate(diagnostic) do
          {:ok, valid} -> valid
          _ -> nil
        end

      _ ->
        nil
    end
  rescue
    _ -> nil
  catch
    _, _ -> nil
  end

  defp target_response_complete?(%{
         "stage" => "response_validation",
         "reason" => "complete",
         "source" => "target"
       }),
       do: true

  defp target_response_complete?(_), do: false

  defp prefer_target_diagnostic(host, target) do
    with {:ok, host} <- StatusDiagnostic.validate(host),
         {:ok, target} <- StatusDiagnostic.validate(target),
         true <- target_diagnostic_is_more_specific?(host, target) do
      target
    else
      _ -> host
    end
  end

  defp target_diagnostic_is_more_specific?(%{"stage" => host_stage}, %{"source" => "target"}),
    do:
      host_stage in ~w(timeout host_listener tls_handshake certificate_pin http_request response_validation)

  defp target_diagnostic_is_more_specific?(
         %{"stage" => host_stage},
         %{
           "stage" => "target_bootstrap",
           "reason" => "entrypoint_not_observed",
           "source" => "host"
         }
       ),
       do: host_stage in ~w(timeout host_listener)

  defp target_diagnostic_is_more_specific?(_, _), do: false

  defp validate_listener_response(%{status: 200, body: body}, target) when is_binary(body) do
    with response when is_map(response) <- :json.decode(body),
         true <- response["operation"] == "status",
         true <- response["status"] == "success",
         true <- response["target"] == target,
         true <- is_map(response["runtime_identity"]),
         true <- is_map(response["runtime_status"]) do
      {:ok, response}
    else
      _ -> status_failure(:response_validation, :invalid_document)
    end
  rescue
    _ -> status_failure(:response_validation, :invalid_document)
  end

  defp validate_listener_response(%{status: 403, body: body}, _target) when is_binary(body) do
    case :json.decode(body) do
      %{
        "protocol" => "elixir-desktop-dev-control",
        "protocol_version" => 1,
        "operation" => "status",
        "status" => "blocked",
        "reason" => reason
      }
      when is_binary(reason) ->
        blocked_response_diagnostic(reason)

      _ ->
        status_failure(:response_validation, :http_rejected)
    end
  rescue
    _ -> status_failure(:response_validation, :http_rejected)
  end

  defp validate_listener_response(_, _),
    do: status_failure(:response_validation, :invalid_document)

  defp blocked_response_diagnostic("authentication_required"),
    do: {:error, StatusDiagnostic.new(:authentication, :rejected, :target)}

  defp blocked_response_diagnostic("authentication_expired"),
    do: {:error, StatusDiagnostic.new(:authentication, :expired, :target)}

  defp blocked_response_diagnostic("invalid_http_request"),
    do: {:error, StatusDiagnostic.new(:http_request, :request_rejected, :target)}

  defp blocked_response_diagnostic(_),
    do: {:error, StatusDiagnostic.new(:response_validation, :http_rejected, :target)}

  defp valid_target?(target) when is_map(target) do
    Map.keys(target) |> Enum.sort() == Enum.sort(~w(app_id os device)) and
      target["os"] in ["ios", "android"] and is_binary(target["app_id"]) and
      Regex.match?(~r/\A[A-Za-z0-9-]+(?:\.[A-Za-z0-9-]+)+\z/, target["app_id"]) and
      is_binary(target["device"]) and byte_size(target["device"]) in 1..128 and
      Regex.match?(~r/\A[A-Za-z0-9][A-Za-z0-9._:-]{0,127}\z/, target["device"])
  rescue
    _ -> false
  end

  defp valid_target?(_), do: false
  defp sha256(bytes), do: :crypto.hash(:sha256, bytes) |> Base.encode16(case: :lower)
end
