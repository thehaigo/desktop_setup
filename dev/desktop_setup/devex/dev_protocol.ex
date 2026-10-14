defmodule DesktopSetup.Devex.DevProtocol do
  @moduledoc """
  Versioned status and allowlisted BEAM reload protocol core.

  This module has no network transport or authenticator. An adapter must supply
  a real authenticated session bound to the exact target, app, operation, and
  (for reload) module; one shared serialized replay guard for every request to
  that target; an audit sink; and an explicitly injected code loader. A guard
  restart loses its in-memory replay history, so the adapter must revoke all
  sessions issued under the prior guard instance. `candidate_bundle_id_label`
  is caller supplied correlation metadata; it is not proof that the selected
  payload belongs to that bundle.
  """

  alias DesktopSetup.Devex.{DevBundle, RuntimeStatus}

  @protocol "elixir-desktop-dev-control"
  @version 1
  @request_ttl_seconds 20
  @request_ttl_microseconds @request_ttl_seconds * 1_000_000
  @max_auth_session_seconds 300
  @max_request_bytes 6_000_000
  @identity_keys ~w(app_id os target_arch otp_release erts_version elixir_version)
  @target_keys ~w(app_id os device)
  @common_request_keys ~w(protocol protocol_version request_id operation issued_at expires_at target expected_runtime candidate_bundle_id_label expected_target_build_id)
  @status_request_keys @common_request_keys
  @reload_request_keys @common_request_keys ++ ["module", "payload"]
  @request_id ~r/\Adevop-[0-9]+-[0-9]+\z/
  @device_id ~r/\A[A-Za-z0-9][A-Za-z0-9._:-]{0,127}\z/
  @ios_udid ~r/\A[0-9A-Fa-f]{8}-[0-9A-Fa-f]{4}-[0-9A-Fa-f]{4}-[0-9A-Fa-f]{4}-[0-9A-Fa-f]{12}\z/

  def protocol_version, do: @version
  def request_ttl_seconds, do: @request_ttl_seconds
  def max_request_bytes, do: @max_request_bytes

  def build_request(plan, now \\ DateTime.utc_now())

  def build_request(%{operation: operation, bundle: bundle} = plan, %DateTime{} = now)
      when operation in [:status, :reload] do
    manifest = bundle.manifest
    identity = manifest["identity"]
    request_id = request_id(now)

    request = %{
      "protocol" => @protocol,
      "protocol_version" => @version,
      "request_id" => request_id,
      "operation" => Atom.to_string(operation),
      "issued_at" => DateTime.to_iso8601(now),
      "expires_at" => DateTime.add(now, @request_ttl_seconds, :second) |> DateTime.to_iso8601(),
      "target" => %{
        "os" => Atom.to_string(plan.os),
        "device" => plan.device,
        "app_id" => plan.app_id
      },
      "expected_runtime" => expected_runtime(identity),
      "candidate_bundle_id_label" => manifest["bundle_id"],
      "expected_target_build_id" => plan.expected_target_build_id || :null
    }

    case operation do
      :status ->
        request

      :reload ->
        beam = Map.fetch!(bundle.payloads, plan.module)
        entry = Enum.find(manifest["modules"], &(&1["name"] == plan.module))

        Map.merge(request, %{
          "module" => plan.module,
          "payload" => %{
            "sha256" => entry["sha256"],
            "size_bytes" => entry["size_bytes"],
            "beam_base64" => Base.encode64(beam)
          }
        })
    end
  end

  def build_request(_, _), do: {:error, :invalid_plan}

  def handle(request, target, auth_session, callbacks, now \\ DateTime.utc_now())

  def handle(request, target, auth_session, callbacks, %DateTime{} = now)
      when is_map(request) and is_map(target) and is_map(auth_session) and is_map(callbacks) do
    with :ok <- validate_request_size(request),
         :ok <- validate_request(request, now),
         :ok <- validate_target(request, target),
         {:ok, auth} <- authenticated_principal(auth_session, request, now),
         :ok <- valid_audit_callback(callbacks),
         :ok <- claim_request(request, auth, callbacks, now) do
      principal = auth.principal_id
      mismatches = runtime_mismatches(request["expected_runtime"], target["runtime_identity"])

      if mismatches == [] do
        case request["operation"] do
          "status" -> handle_status(request, target, principal, callbacks, now)
          "reload" -> handle_reload(request, target, principal, callbacks, now)
        end
      else
        audit(
          callbacks,
          audit_event(request, principal, "blocked", "runtime_identity_mismatch", now)
        )

        response(request, target, "blocked", %{
          "reason" => "runtime_identity_mismatch",
          "identity_mismatches" => mismatches,
          "audit_ref" => request["request_id"]
        })
      end
    else
      {:error, reason} -> rejected_response(request, target, reason)
    end
  rescue
    _ -> rejected_response(request, target, :protocol_failure)
  end

  def handle(_, _, _, _, _), do: %{"status" => "blocked", "reason" => "invalid_request"}

  def compatible_identity(expected, actual) when is_map(expected) and is_map(actual) do
    runtime_mismatches(expected, actual)
  end

  def compatible_identity(_, _), do: [:invalid_identity]

  defp validate_request_size(request) do
    case bounded_json_size(request, @max_request_bytes, 0) do
      {:ok, _size} -> :ok
      _ -> {:error, :request_too_large}
    end
  end

  defp bounded_json_size(_value, remaining, depth) when remaining < 0 or depth > 32,
    do: :too_large

  defp bounded_json_size(value, remaining, _depth) when is_binary(value) do
    with true <- remaining >= 2,
         {:ok, content_size} <- bounded_json_string_size(value, remaining - 2, 0) do
      {:ok, content_size + 2}
    else
      _ -> :too_large
    end
  end

  defp bounded_json_size(value, remaining, _depth) when is_integer(value) do
    size = byte_size(Integer.to_string(value))
    if size <= remaining, do: {:ok, size}, else: :too_large
  end

  defp bounded_json_size(value, remaining, _depth) when is_float(value) do
    size = byte_size(:erlang.float_to_binary(value, [:short]))
    if size <= remaining, do: {:ok, size}, else: :too_large
  end

  defp bounded_json_size(value, remaining, _depth) when value in [true, false, :null],
    do: bounded_atom_size(value, remaining)

  defp bounded_json_size(value, remaining, depth) when is_list(value),
    do: bounded_json_list_size(value, remaining, depth + 1, 2, 0)

  defp bounded_json_size(value, remaining, depth) when is_map(value) and map_size(value) <= 128 do
    value
    |> Enum.flat_map(fn {key, item} -> [key, item] end)
    |> bounded_collection_size(remaining, depth + 1, 2 + 2 * map_size(value))
  end

  defp bounded_json_size(_value, _remaining, _depth), do: :too_large

  defp bounded_collection_size(values, remaining, depth, overhead) when overhead <= remaining do
    Enum.reduce_while(values, {:ok, overhead}, fn value, {:ok, used} ->
      case bounded_json_size(value, remaining - used, depth) do
        {:ok, size} -> {:cont, {:ok, used + size}}
        _ -> {:halt, :too_large}
      end
    end)
  end

  defp bounded_collection_size(_values, _remaining, _depth, _overhead), do: :too_large

  defp bounded_json_list_size([], remaining, _depth, used, _count),
    do: if(used <= remaining, do: {:ok, used}, else: :too_large)

  defp bounded_json_list_size([_head | _tail], _remaining, _depth, _used, count)
       when count >= 128,
       do: :too_large

  defp bounded_json_list_size([head | tail], remaining, depth, used, count) do
    separator = if count == 0, do: 0, else: 1

    with true <- used + separator <= remaining,
         {:ok, item_size} <- bounded_json_size(head, remaining - used - separator, depth) do
      bounded_json_list_size(tail, remaining, depth, used + separator + item_size, count + 1)
    else
      _ -> :too_large
    end
  end

  defp bounded_json_list_size(_improper_list, _remaining, _depth, _used, _count), do: :too_large

  defp bounded_json_string_size(<<>>, _remaining, used), do: {:ok, used}

  defp bounded_json_string_size(<<byte, tail::binary>>, remaining, used) do
    byte_cost =
      cond do
        byte == ?\" or byte == ?\\ -> 2
        byte < 32 -> 6
        byte < 128 -> 1
        true -> 6
      end

    if used + byte_cost <= remaining,
      do: bounded_json_string_size(tail, remaining, used + byte_cost),
      else: :too_large
  end

  defp bounded_atom_size(true, remaining), do: if(4 <= remaining, do: {:ok, 4}, else: :too_large)
  defp bounded_atom_size(false, remaining), do: if(5 <= remaining, do: {:ok, 5}, else: :too_large)
  defp bounded_atom_size(:null, remaining), do: if(4 <= remaining, do: {:ok, 4}, else: :too_large)

  defp handle_status(request, target, principal, callbacks, now) do
    audit_result = audit(callbacks, audit_event(request, principal, "allow", "status", now))

    if audit_result == :ok do
      response(request, target, "success", %{
        "audit_ref" => request["request_id"],
        "target_build_id" => target["build_id"],
        "runtime_identity" => target["runtime_identity"],
        "runtime_status" => target["runtime_status"],
        "vm_metrics" => target["vm_metrics"],
        "allowed_modules" => allowed_modules(target),
        "loaded_module_hashes" => loaded_module_hashes(target)
      })
    else
      response(request, target, "blocked", %{"reason" => "audit_unavailable"})
    end
  end

  defp handle_reload(request, target, principal, callbacks, now) do
    with :ok <- validate_expected_target_build(request, target),
         {:ok, module, beam, payload_sha, payload_size} <- validate_payload(request, target),
         :ok <- valid_loader_callbacks(callbacks),
         {:ok, previous_beam} <- callback(callbacks, :snapshot, [module]),
         {:ok, ^module} <- DevBundle.module_from_beam(previous_beam),
         :ok <- loaded_module_snapshot_consistent(target, module, previous_beam),
         :ok <-
           audit(
             callbacks,
             audit_event(
               request,
               principal,
               "allow",
               "reload_start",
               now,
               module,
               payload_sha,
               payload_size,
               sha256(previous_beam)
             )
           ) do
      if sha256(previous_beam) == payload_sha do
        already_applied_response(
          request,
          target,
          principal,
          callbacks,
          module,
          payload_sha,
          payload_size,
          previous_beam,
          now
        )
      else
        apply_reload(
          request,
          target,
          principal,
          callbacks,
          module,
          beam,
          payload_sha,
          payload_size,
          previous_beam,
          now
        )
      end
    else
      {:error, :audit_unavailable} ->
        response(request, target, "blocked", %{"reason" => "audit_unavailable"})

      {:error, reason} ->
        rejected_response(request, target, reason)

      _ ->
        rejected_response(request, target, :invalid_reload_state)
    end
  end

  defp already_applied_response(
         request,
         target,
         principal,
         callbacks,
         module,
         digest,
         size,
         previous,
         now
       ) do
    event =
      audit_event(
        request,
        principal,
        "success",
        "reload_already_applied",
        now,
        module,
        digest,
        size,
        sha256(previous)
      )

    if audit(callbacks, event) == :ok do
      response(request, target, "success", %{
        "audit_ref" => request["request_id"],
        "target_build_id" => target["build_id"],
        "module" => module,
        "payload_sha256" => digest,
        "payload_size_bytes" => size,
        "previous_module_sha256" => sha256(previous),
        "rollback" => %{"status" => "not_needed"},
        "restart_required" => false,
        "target_state" => "already_applied"
      })
    else
      response(request, target, "blocked", %{"reason" => "audit_unavailable"})
    end
  end

  defp apply_reload(
         request,
         target,
         principal,
         callbacks,
         module,
         beam,
         digest,
         size,
         previous,
         now
       ) do
    load_result = callback(callbacks, :load, [module, beam])

    verification =
      case load_result do
        :ok -> callback(callbacks, :verify, [module, digest])
        _ -> {:error, :load_failed}
      end

    case verification do
      :ok ->
        completion =
          audit(
            callbacks,
            audit_event(
              request,
              principal,
              "success",
              "reload_complete",
              now,
              module,
              digest,
              size,
              sha256(previous)
            )
          )

        if completion == :ok do
          response(request, target, "success", %{
            "audit_ref" => request["request_id"],
            "target_build_id" => target["build_id"],
            "candidate_bundle_id_label" => request["candidate_bundle_id_label"],
            "module" => module,
            "payload_sha256" => digest,
            "payload_size_bytes" => size,
            "previous_module_sha256" => sha256(previous),
            "rollback" => %{"status" => "not_needed"},
            "restart_required" => false,
            "target_state" => "reloaded"
          })
        else
          rollback_response(
            request,
            target,
            principal,
            callbacks,
            module,
            previous,
            digest,
            size,
            :audit_completion_failed,
            now
          )
        end

      _ ->
        rollback_response(
          request,
          target,
          principal,
          callbacks,
          module,
          previous,
          digest,
          size,
          :reload_failed,
          now
        )
    end
  end

  defp rollback_response(
         request,
         target,
         principal,
         callbacks,
         module,
         previous,
         digest,
         size,
         failure,
         now
       ) do
    restored =
      with :ok <- callback(callbacks, :restore, [module, previous]),
           {:ok, restored_beam} <- callback(callbacks, :snapshot, [module]),
           true <- sha256(restored_beam) == sha256(previous) do
        :ok
      else
        _ -> {:error, :rollback_failed}
      end

    {rollback, target_state} =
      case restored do
        :ok -> {%{"status" => "success", "restored_sha256" => sha256(previous)}, "rolled_back"}
        _ -> {%{"status" => "failed"}, "uncertain"}
      end

    _ =
      audit(
        callbacks,
        audit_event(
          request,
          principal,
          if(restored == :ok, do: "rolled_back", else: "uncertain"),
          "reload_rollback",
          now,
          module,
          digest,
          size,
          sha256(previous)
        )
      )

    response(request, target, "failure", %{
      "reason" => Atom.to_string(failure),
      "module" => module,
      "payload_sha256" => digest,
      "payload_size_bytes" => size,
      "rollback" => rollback,
      "restart_required" => true,
      "target_state" => target_state,
      "audit_ref" => request["request_id"]
    })
  end

  defp validate_request(request, now) do
    operation = request["operation"]
    expected_keys = if operation == "status", do: @status_request_keys, else: @reload_request_keys

    cond do
      operation not in ["status", "reload"] ->
        {:error, :unsupported_operation}

      Map.keys(request) |> Enum.sort() != Enum.sort(expected_keys) ->
        {:error, :invalid_request_fields}

      request["protocol"] != @protocol or request["protocol_version"] != @version ->
        {:error, :unsupported_protocol}

      not is_binary(request["request_id"]) or not Regex.match?(@request_id, request["request_id"]) ->
        {:error, :invalid_request_id}

      not is_binary(request["candidate_bundle_id_label"]) or
          not valid_digest?(request["candidate_bundle_id_label"]) ->
        {:error, :invalid_bundle_id}

      not valid_expected_runtime?(request["expected_runtime"]) ->
        {:error, :invalid_runtime_identity}

      not valid_time_window?(request, now) ->
        {:error, :expired_request}

      operation == "reload" and
          (not is_binary(request["expected_target_build_id"]) or
             not valid_digest?(request["expected_target_build_id"])) ->
        {:error, :missing_expected_target_build_id}

      true ->
        :ok
    end
  end

  defp validate_target(request, target) do
    requested = request["target"]
    actual = target["target"]

    cond do
      not is_map(requested) or Map.keys(requested) |> Enum.sort() != Enum.sort(@target_keys) ->
        {:error, :invalid_target}

      not is_map(actual) or actual != requested ->
        {:error, :target_identity_mismatch}

      not valid_device?(requested["os"], requested["device"]) ->
        {:error, :invalid_target}

      not is_binary(target["build_id"]) or not valid_digest?(target["build_id"]) ->
        {:error, :invalid_target_build_id}

      not valid_expected_runtime?(target["runtime_identity"]) ->
        {:error, :invalid_runtime_identity}

      request["operation"] == "status" and
          (not valid_runtime_status?(Map.get(target, "runtime_status")) or
             target["build_id"] != get_in(target, ["runtime_status", "app_build_id"]) or
             RuntimeStatus.validate_vm_metrics(Map.get(target, "vm_metrics")) != :ok) ->
        {:error, :invalid_runtime_status}

      not valid_allowlist?(Map.get(target, "allowlist")) ->
        {:error, :invalid_allowlist}

      true ->
        :ok
    end
  end

  defp validate_expected_target_build(request, target) do
    if request["expected_target_build_id"] == target["build_id"],
      do: :ok,
      else: {:error, :target_build_changed}
  end

  defp validate_payload(request, target) do
    module = request["module"]
    payload = request["payload"]
    allowlist = target["allowlist"]
    policy = if is_map(allowlist), do: Map.get(allowlist, module), else: nil

    with true <- is_binary(module),
         true <- is_map(policy),
         false <- Map.get(policy, "restart_required", true),
         true <-
           is_map(payload) and
             Map.keys(payload) |> Enum.sort() == ["beam_base64", "sha256", "size_bytes"],
         true <- is_binary(payload["beam_base64"]),
         true <- valid_payload_encoding?(payload),
         {:ok, beam} <- Base.decode64(payload["beam_base64"]),
         true <- byte_size(beam) > 0 and byte_size(beam) <= DevBundle.max_module_bytes(),
         true <- payload["size_bytes"] == byte_size(beam),
         true <- payload["sha256"] == sha256(beam),
         {:ok, ^module} <- DevBundle.module_from_beam(beam) do
      {:ok, module, beam, payload["sha256"], payload["size_bytes"]}
    else
      true -> {:error, :module_requires_restart}
      {:error, reason} -> {:error, reason}
      _ -> {:error, :module_not_allowlisted_or_payload_invalid}
    end
  end

  defp loaded_module_snapshot_consistent(target, module, snapshot) do
    case Map.get(target, "loaded_module_hashes", %{}) do
      hashes when is_map(hashes) ->
        case Map.get(hashes, module) do
          nil ->
            :ok

          digest ->
            if digest == sha256(snapshot),
              do: :ok,
              else: {:error, :loaded_module_snapshot_mismatch}
        end

      _ ->
        {:error, :invalid_reload_state}
    end
  end

  defp valid_payload_encoding?(payload) do
    size = payload["size_bytes"]
    encoded = payload["beam_base64"]

    is_integer(size) and size > 0 and size <= DevBundle.max_module_bytes() and
      is_binary(encoded) and byte_size(encoded) <= DevBundle.max_encoded_module_bytes() and
      byte_size(encoded) == 4 * div(size + 2, 3) and valid_digest?(payload["sha256"])
  end

  defp authenticated_principal(session, request, now) do
    principal = session[:principal_id]
    expires = session[:expires_at]
    session_id = session[:session_id]
    operation = request["operation"]
    target = request["target"]

    cond do
      session[:authenticated] != true ->
        {:error, :authentication_required}

      not is_binary(principal) or not Regex.match?(~r/\A[A-Za-z0-9._:@-]{1,128}\z/, principal) ->
        {:error, :authentication_required}

      session[:authorized_operation] != operation ->
        {:error, :operation_not_authorized}

      session[:authorized_target] != target ->
        {:error, :target_not_authorized}

      session[:authorized_app_id] != target["app_id"] ->
        {:error, :app_not_authorized}

      operation == "reload" and session[:authorized_module] != request["module"] ->
        {:error, :module_not_authorized}

      operation == "status" and not is_nil(session[:authorized_module]) ->
        {:error, :module_not_authorized}

      not is_binary(session_id) or not Regex.match?(~r/\A[A-Za-z0-9._:-]{16,128}\z/, session_id) ->
        {:error, :authentication_required}

      not valid_auth_expiry?(expires, now) ->
        {:error, :authentication_expired}

      true ->
        {:ok, %{principal_id: principal, session_id: session_id, expires_at: expires}}
    end
  end

  defp valid_auth_expiry?(%DateTime{} = expires, now) do
    DateTime.diff(expires, now, :microsecond) in 1..(@max_auth_session_seconds * 1_000_000)
  end

  defp valid_auth_expiry?(_, _), do: false

  defp valid_time_window?(request, now) do
    with {:ok, issued, _} <- DateTime.from_iso8601(request["issued_at"]),
         {:ok, expires, _} <- DateTime.from_iso8601(request["expires_at"]),
         true <- DateTime.compare(expires, now) == :gt,
         true <- DateTime.compare(issued, now) != :gt,
         true <- DateTime.diff(expires, issued, :microsecond) in 1..@request_ttl_microseconds do
      true
    else
      _ -> false
    end
  end

  defp valid_expected_runtime?(runtime) when is_map(runtime) do
    Map.keys(runtime) |> Enum.sort() == Enum.sort(@identity_keys) and
      runtime["os"] in ["ios", "android"] and Enum.all?(@identity_keys, &is_binary(runtime[&1]))
  end

  defp valid_expected_runtime?(_), do: false

  defp valid_runtime_status?(status) when is_map(status) do
    profile = status["runtime_profile"]

    Map.keys(status) |> Enum.sort() ==
      Enum.sort(~w(app_version app_build_id runtime_profile loaded_module_count)) and
      is_binary(status["app_version"]) and byte_size(status["app_version"]) in 1..128 and
      not String.contains?(status["app_version"], ["\n", "\r", <<0>>]) and
      valid_digest?(status["app_build_id"]) and is_integer(status["loaded_module_count"]) and
      status["loaded_module_count"] in 0..1_000_000 and is_map(profile) and
      Map.keys(profile) |> Enum.sort() == Enum.sort(~w(database nifs)) and
      profile["database"] in ["none", "sqlite", "postgresql"] and
      profile["nifs"] in ["none", "exqlite"]
  end

  defp valid_runtime_status?(_), do: false

  defp valid_allowlist?(allowlist) when is_map(allowlist) and map_size(allowlist) <= 256 do
    Enum.all?(allowlist, fn {module, policy} ->
      is_binary(module) and
        Regex.match?(~r/\A[A-Z][A-Za-z0-9_]*(?:\.[A-Z][A-Za-z0-9_]*)*\z/, module) and
        is_map(policy) and Map.keys(policy) == ["restart_required"] and
        is_boolean(policy["restart_required"])
    end)
  end

  defp valid_allowlist?(_), do: false

  defp runtime_mismatches(expected, actual) when is_map(expected) and is_map(actual) do
    Enum.filter(@identity_keys, &(Map.get(expected, &1) != Map.get(actual, &1)))
  end

  defp runtime_mismatches(_, _), do: [:invalid_runtime_identity]

  defp valid_audit_callback(callbacks) do
    if is_function(Map.get(callbacks, :audit), 1), do: :ok, else: {:error, :audit_unavailable}
  end

  defp claim_request(request, auth, callbacks, now) do
    with :ok <- valid_replay_callback(callbacks),
         :ok <-
           callback(callbacks, :claim_request, [
             auth.session_id,
             request["request_id"],
             request["operation"],
             auth.expires_at,
             now
           ]) do
      :ok
    else
      {:error, reason} when is_atom(reason) -> {:error, reason}
      _ -> {:error, :replay_guard_unavailable}
    end
  end

  defp valid_replay_callback(callbacks) do
    if is_function(Map.get(callbacks, :claim_request), 5),
      do: :ok,
      else: {:error, :replay_guard_unavailable}
  end

  defp valid_loader_callbacks(callbacks) do
    required = [:snapshot, :load, :verify, :restore]

    if Enum.all?(required, &is_function(Map.get(callbacks, &1))),
      do: :ok,
      else: {:error, :reload_adapter_unavailable}
  end

  defp callback(callbacks, key, args) do
    apply(Map.fetch!(callbacks, key), args)
  rescue
    _ -> {:error, :adapter_failure}
  catch
    _, _ -> {:error, :adapter_failure}
  end

  defp audit(callbacks, event) do
    case callback(callbacks, :audit, [event]) do
      :ok -> :ok
      _ -> {:error, :audit_unavailable}
    end
  end

  defp audit_event(
         request,
         principal,
         decision,
         phase,
         now,
         module \\ nil,
         digest \\ nil,
         size \\ nil,
         previous_digest \\ nil
       ) do
    %{
      "event" => "desktop_dev_control",
      "request_id" => request["request_id"],
      "operation" => request["operation"],
      "phase" => phase,
      "decision" => decision,
      "principal_id" => principal,
      "target" => request["target"],
      "candidate_bundle_id_label" => request["candidate_bundle_id_label"],
      "module" => module || :null,
      "payload_sha256" => digest || :null,
      "payload_size_bytes" => size || :null,
      "previous_module_sha256" => previous_digest || :null,
      "recorded_at" => DateTime.to_iso8601(now)
    }
  end

  defp response(request, target, status, fields) do
    %{
      "protocol" => @protocol,
      "protocol_version" => @version,
      "request_id" => request["request_id"],
      "operation" => request["operation"],
      "status" => status,
      "target" => Map.get(target, "target"),
      "candidate_bundle_id_label" => request["candidate_bundle_id_label"],
      "runtime_identity" => safe_runtime_identity(Map.get(target, "runtime_identity"))
    }
    |> Map.merge(fields)
  end

  defp rejected_response(request, target, reason) do
    reason = if is_atom(reason), do: Atom.to_string(reason), else: "protocol_rejected"

    %{
      "protocol" => @protocol,
      "protocol_version" => @version,
      "request_id" => safe_request_id(request["request_id"]),
      "operation" =>
        if(request["operation"] in ["status", "reload"],
          do: request["operation"],
          else: "unknown"
        ),
      "status" => "blocked",
      "reason" => reason,
      "target" => safe_target(Map.get(target, "target")),
      "candidate_bundle_id_label" =>
        if(valid_digest?(request["candidate_bundle_id_label"]),
          do: request["candidate_bundle_id_label"],
          else: :null
        )
    }
  end

  defp expected_runtime(identity), do: Map.take(identity, @identity_keys)

  defp valid_device?("ios", device), do: is_binary(device) and Regex.match?(@ios_udid, device)

  defp valid_device?("android", device),
    do: is_binary(device) and Regex.match?(@device_id, device)

  defp valid_device?(_, _), do: false

  defp request_id(now) do
    timestamp = DateTime.to_unix(now, :microsecond)
    sequence = System.unique_integer([:positive, :monotonic])
    "devop-#{timestamp}-#{sequence}"
  end

  defp safe_runtime_identity(identity) when is_map(identity) do
    if valid_expected_runtime?(identity), do: Map.take(identity, @identity_keys), else: %{}
  end

  defp safe_runtime_identity(_), do: %{}

  defp safe_target(%{"os" => os, "device" => device, "app_id" => app_id} = target)
       when map_size(target) == 3 do
    if valid_device?(os, device) and
         Regex.match?(~r/\A[A-Za-z0-9-]+(?:\.[A-Za-z0-9-]+)+\z/, app_id),
       do: %{"os" => os, "device" => device, "app_id" => app_id},
       else: :null
  end

  defp safe_target(_), do: :null

  defp safe_request_id(value) when is_binary(value) do
    if Regex.match?(@request_id, value), do: value, else: :null
  end

  defp safe_request_id(_), do: :null

  defp allowed_modules(target) do
    target
    |> Map.get("allowlist", %{})
    |> Map.keys()
    |> Enum.filter(&is_binary/1)
    |> Enum.filter(&Regex.match?(~r/\A[A-Z][A-Za-z0-9_]*(?:\.[A-Z][A-Za-z0-9_]*)*\z/, &1))
    |> Enum.sort()
  end

  defp loaded_module_hashes(target) do
    allowed = allowed_modules(target)

    target
    |> Map.get("loaded_module_hashes", %{})
    |> Enum.filter(fn {module, digest} -> module in allowed and valid_digest?(digest) end)
    |> Map.new()
  end

  defp sha256(binary), do: :crypto.hash(:sha256, binary) |> Base.encode16(case: :lower)
  defp valid_digest?(value), do: is_binary(value) and Regex.match?(~r/\A[0-9a-f]{64}\z/, value)
end
