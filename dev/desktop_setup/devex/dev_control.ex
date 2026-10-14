defmodule DesktopSetup.Devex.DevControl do
  @moduledoc "Plans and validates authenticated development status/module reload operations."

  alias DesktopSetup.Devex.{DevBundle, DevProtocol, RuntimeStatus}

  @default_timeout_seconds 10
  @max_timeout_seconds 60
  @app_id ~r/\A[A-Za-z0-9-]+(?:\.[A-Za-z0-9-]+)+\z/
  @android_device ~r/\A[A-Za-z0-9][A-Za-z0-9._:-]{0,127}\z/
  @ios_device ~r/\A[0-9A-Fa-f]{8}-[0-9A-Fa-f]{4}-[0-9A-Fa-f]{4}-[0-9A-Fa-f]{4}-[0-9A-Fa-f]{12}\z/

  def plan(args, cwd \\ File.cwd!())

  def plan(args, cwd) when is_list(args) and is_binary(cwd) do
    {options, positional, invalid} =
      OptionParser.parse(args,
        strict: [
          operation: :string,
          os: :string,
          device: :string,
          app_id: :string,
          bundle: :string,
          module: :string,
          expected_target_build_id: :string,
          timeout_seconds: :integer,
          plan: :boolean,
          confirm_target_access: :boolean,
          confirm_code_execution: :boolean
        ]
      )

    with :ok <- valid_arguments(options, positional, invalid),
         {:ok, operation} <- selected_operation(options),
         {:ok, os} <- selected_os(options),
         {:ok, device} <- selected_device(os, options),
         {:ok, app_id} <- selected_app_id(options),
         {:ok, bundle_path} <- selected_bundle(options, cwd),
         {:ok, bundle} <- verified_bundle(bundle_path, os, app_id),
         {:ok, module} <- selected_module(operation, options, bundle),
         {:ok, expected_target_build_id} <- expected_target_build_id(operation, options),
         {:ok, timeout_seconds} <- timeout_seconds(options) do
      {:ok,
       %{
         operation: operation,
         os: os,
         device: device,
         app_id: app_id,
         bundle_path: bundle.path,
         bundle: bundle,
         module: module,
         expected_target_build_id: expected_target_build_id,
         timeout_seconds: timeout_seconds,
         plan_only: Keyword.get(options, :plan, false),
         confirm_target_access: Keyword.get(options, :confirm_target_access, false),
         confirm_code_execution: Keyword.get(options, :confirm_code_execution, false)
       }}
    end
  rescue
    _ -> {:error, "Could not safely inspect the development bundle."}
  end

  def plan(_, _),
    do:
      {:error,
       "Expected --operation status|reload, --os ios|android, --device ID, --app-id ID, and --bundle PATH."}

  def planned_result(%{operation: operation} = plan) do
    now = DateTime.utc_now() |> DateTime.to_iso8601()
    module = module_descriptor(plan)

    %{
      "schema_version" => 1,
      "operation" => "dev.control",
      "requested_operation" => Atom.to_string(operation),
      "target" => target(plan),
      "started_at" => now,
      "finished_at" => now,
      "duration_ms" => 0,
      "timeout_seconds" => plan.timeout_seconds,
      "status" => "planned",
      "exit_code" => 0,
      "artifact_ref" => artifact_ref(plan),
      "log_ref" => :null,
      "commands" => [],
      "steps" => [
        %{
          "name" => "authenticated_protocol_#{operation}",
          "status" => "planned",
          "request_contains_code_payload" => operation == :reload,
          "module" => module,
          "confirmation_required" =>
            if(operation == :reload,
              do: ["target_access", "code_execution"],
              else: ["target_access"]
            ),
          "transport" => "not_configured"
        }
      ],
      "target_identity_requirements" => compatibility_identity(plan.bundle.manifest["identity"]),
      "expected_target_build_id" => plan.expected_target_build_id || :null
    }
  end

  def run(plan, transport \\ nil)

  def run(%{operation: operation, plan_only: true} = plan, _transport)
      when operation in [:status, :reload],
      do: planned_result(plan)

  def run(%{confirm_target_access: false} = plan, _transport),
    do: result("blocked", 2, "target access confirmation is required", plan)

  def run(%{operation: :reload, confirm_code_execution: false} = plan, _transport),
    do: result("blocked", 2, "code execution confirmation is required", plan)

  def run(%{operation: operation} = plan, nil) when operation in [:status, :reload] do
    result("unsupported", 1, "no authenticated development transport is configured", plan)
  end

  def run(%{operation: operation} = plan, transport)
      when operation in [:status, :reload] and is_function(transport, 2) do
    started_at = DateTime.utc_now()
    started_mono = System.monotonic_time(:millisecond)
    request = DevProtocol.build_request(plan)

    response =
      try do
        transport.(request, plan.timeout_seconds)
      rescue
        _ -> {:error, :transport_failure}
      catch
        _, _ -> {:error, :transport_failure}
      end

    outcome = validate_response(response, plan, request)
    finished_at = DateTime.utc_now()

    Map.merge(outcome, %{
      "schema_version" => 1,
      "operation" => "dev.control",
      "requested_operation" => Atom.to_string(operation),
      "target" => target(plan),
      "started_at" => DateTime.to_iso8601(started_at),
      "finished_at" => DateTime.to_iso8601(finished_at),
      "duration_ms" => max(System.monotonic_time(:millisecond) - started_mono, 0),
      "timeout_seconds" => plan.timeout_seconds,
      "artifact_ref" => artifact_ref(plan),
      "log_ref" => :null,
      "steps" => [
        outcome
        |> Map.take([
          "status",
          "reason",
          "audit_ref",
          "target_state",
          "rollback",
          "restart_required",
          "module",
          "payload_sha256",
          "payload_size_bytes",
          "target_build_id",
          "runtime_identity"
        ])
        |> Map.put("name", Atom.to_string(operation))
      ]
    })
  end

  def run(_, _), do: result("unsupported", 1, "development operation is unavailable", nil)

  def error_result(message) when is_binary(message),
    do: result("blocked", 2, message, nil)

  defp validate_response({:error, :timeout}, _plan, _request),
    do: result("failure", 124, "development transport timed out", nil)

  defp validate_response({:error, _reason}, _plan, _request),
    do: result("failure", 1, "development transport failed", nil)

  defp validate_response({:ok, response}, plan, request) when is_map(response) do
    cond do
      response["protocol"] != "elixir-desktop-dev-control" or
          response["protocol_version"] != DevProtocol.protocol_version() ->
        result("failure", 1, "invalid protocol response", plan)

      response["request_id"] != request["request_id"] ->
        result("failure", 1, "protocol response correlation failed", plan)

      response["operation"] != Atom.to_string(plan.operation) ->
        result("failure", 1, "protocol response operation mismatch", plan)

      response["target"] != request["target"] ->
        result("blocked", 2, "protocol response target mismatch", plan)

      response["status"] == "blocked" ->
        safe_response_result("blocked", 2, response, plan)

      response["status"] == "failure" ->
        safe_response_result("failure", 1, response, plan)

      response["status"] != "success" ->
        result("failure", 1, "invalid protocol response status", plan)

      not target_runtime_compatible?(response, plan) ->
        result("blocked", 2, "target OTP/ERTS/Elixir identity mismatch", plan)

      plan.operation == :status and not status_acknowledged?(response, request) ->
        result("failure", 1, "status response did not match the request", plan)

      plan.operation == :reload and not reload_acknowledged?(response, plan) ->
        result("failure", 1, "reload acknowledgement did not match the requested payload", plan)

      true ->
        safe_response_result("succeeded", 0, response, plan)
    end
  end

  defp validate_response(_, _plan, _request),
    do: result("failure", 1, "invalid development transport response", nil)

  defp target_runtime_compatible?(response, plan) do
    identity = response["runtime_identity"]
    runtime_status = response["runtime_status"]

    identity_compatible? =
      is_map(identity) and
        DevProtocol.compatible_identity(
          compatibility_identity(plan.bundle.manifest["identity"]),
          identity
        ) == []

    status_compatible? =
      plan.operation == :reload or
        (is_map(runtime_status) and
           runtime_status["app_version"] == plan.bundle.manifest["identity"]["app_version"])

    identity_compatible? and status_compatible?
  end

  defp status_acknowledged?(response, request) do
    runtime_status = response["runtime_status"]

    response["audit_ref"] == request["request_id"] and
      valid_digest?(response["target_build_id"]) and
      response["target_build_id"] == (runtime_status || %{})["app_build_id"] and
      is_list(response["allowed_modules"]) and is_map(runtime_status) and
      is_integer(runtime_status["loaded_module_count"]) and
      RuntimeStatus.validate_vm_metrics(response["vm_metrics"]) == :ok
  end

  defp reload_acknowledged?(response, plan) do
    descriptor = module_descriptor(plan)

    response["module"] == plan.module and response["payload_sha256"] == descriptor["sha256"] and
      response["payload_size_bytes"] == descriptor["size_bytes"] and
      response["target_build_id"] == plan.expected_target_build_id and
      response["target_state"] in ["reloaded", "already_applied"] and
      response["restart_required"] == false and
      response["rollback"] == %{"status" => "not_needed"} and
      response["audit_ref"] == response["request_id"]
  end

  defp safe_response_result(status, exit_code, response, plan) do
    base = result(status, exit_code, safe_reason(response["reason"]), plan)

    fields =
      response
      |> Map.take([
        "audit_ref",
        "target_state",
        "rollback",
        "restart_required",
        "module",
        "payload_sha256",
        "payload_size_bytes",
        "target_build_id",
        "runtime_identity",
        "vm_metrics",
        "allowed_modules",
        "loaded_module_hashes",
        "runtime_status",
        "identity_mismatches"
      ])
      |> sanitize_response_fields()

    Map.merge(base, fields)
  end

  defp sanitize_response_fields(fields) do
    fields
    |> Map.update(
      "runtime_identity",
      nil,
      &Map.take(&1 || %{}, ~w(app_id os target_arch otp_release erts_version elixir_version))
    )
    |> Map.update("runtime_status", nil, &sanitize_runtime_status/1)
    |> Map.update("vm_metrics", nil, &sanitize_vm_metrics/1)
    |> Map.update(
      "allowed_modules",
      [],
      fn values ->
        values
        |> List.wrap()
        |> Enum.filter(&safe_module_name?/1)
        |> Enum.uniq()
        |> Enum.take(64)
      end
    )
    |> Map.update("loaded_module_hashes", %{}, &sanitize_module_hashes/1)
    |> Map.update("rollback", %{}, &sanitize_rollback/1)
    |> Map.update(
      "identity_mismatches",
      [],
      &Enum.filter(List.wrap(&1), fn value ->
        value in ~w(app_id os target_arch otp_release erts_version elixir_version)
      end)
    )
    |> Map.update("audit_ref", nil, fn value ->
      if is_binary(value) and Regex.match?(~r/\Adevop-\d{1,20}-\d{1,20}\z/, value),
        do: value,
        else: nil
    end)
    |> Enum.reject(fn {_key, value} -> is_nil(value) end)
    |> Map.new()
  end

  defp sanitize_runtime_status(status) when is_map(status) do
    profile = status["runtime_profile"] || %{}

    %{
      "app_version" => safe_text(status["app_version"], 128),
      "app_build_id" =>
        if(valid_digest?(status["app_build_id"]), do: status["app_build_id"], else: nil),
      "runtime_profile" => %{
        "database" =>
          if(profile["database"] in ["none", "sqlite", "postgresql"],
            do: profile["database"],
            else: nil
          ),
        "nifs" => if(profile["nifs"] in ["none", "exqlite"], do: profile["nifs"], else: nil)
      },
      "loaded_module_count" =>
        if(
          is_integer(status["loaded_module_count"]) and
            status["loaded_module_count"] in 0..1_000_000,
          do: status["loaded_module_count"],
          else: nil
        )
    }
  end

  defp sanitize_runtime_status(_), do: nil

  defp sanitize_vm_metrics(value) do
    case RuntimeStatus.normalize_vm_metrics(value) do
      {:ok, metrics} -> metrics
      _ -> nil
    end
  end

  defp safe_text(value, max_bytes)
       when is_binary(value) and byte_size(value) > 0 and byte_size(value) <= max_bytes do
    if String.contains?(value, ["\n", "\r", <<0>>]), do: nil, else: value
  end

  defp safe_text(_, _), do: nil

  defp sanitize_module_hashes(values) when is_map(values) do
    values
    |> Enum.filter(fn {name, digest} -> safe_module_name?(name) and valid_digest?(digest) end)
    |> Enum.sort_by(&elem(&1, 0))
    |> Enum.take(64)
    |> Map.new()
  end

  defp sanitize_module_hashes(_), do: %{}

  defp sanitize_rollback(value) when is_map(value) do
    status = value["status"]
    digest = value["restored_sha256"]

    if status in ["not_needed", "success", "failed"] do
      %{"status" => status}
      |> maybe_put("restored_sha256", if(valid_digest?(digest), do: digest, else: nil))
    else
      %{}
    end
  end

  defp sanitize_rollback(_), do: %{}

  defp valid_module_name?(value) when is_binary(value),
    do:
      byte_size(value) <= 256 and
        Regex.match?(~r/\A[A-Z][A-Za-z0-9_]*(?:\.[A-Z][A-Za-z0-9_]*)*\z/, value)

  defp valid_module_name?(_), do: false

  defp safe_module_name?(value) do
    valid_module_name?(value) and
      not Regex.match?(~r/(token|cookie|secret|credential|authorization|password)/i, value)
  end

  defp maybe_put(map, _key, nil), do: map
  defp maybe_put(map, key, value), do: Map.put(map, key, value)

  defp selected_operation(options) do
    case options[:operation] do
      "status" -> {:ok, :status}
      "reload" -> {:ok, :reload}
      _ -> {:error, "Expected --operation status|reload."}
    end
  end

  defp selected_os(options) do
    case options[:os] do
      "ios" -> {:ok, :ios}
      "android" -> {:ok, :android}
      _ -> {:error, "Expected --os ios|android."}
    end
  end

  defp selected_device(os, options) do
    device = options[:device]

    valid? =
      case os do
        :ios -> is_binary(device) and Regex.match?(@ios_device, device)
        :android -> is_binary(device) and Regex.match?(@android_device, device)
      end

    if valid?, do: {:ok, device}, else: {:error, "A valid explicit target ID is required."}
  end

  defp selected_app_id(options) do
    app_id = options[:app_id]

    if is_binary(app_id) and Regex.match?(@app_id, app_id),
      do: {:ok, app_id},
      else: {:error, "A valid --app-id is required."}
  end

  defp selected_bundle(options, cwd) do
    case options[:bundle] do
      path when is_binary(path) and path != "" -> {:ok, Path.expand(path, cwd)}
      _ -> {:error, "Expected --bundle PATH."}
    end
  end

  defp verified_bundle(path, os, app_id) do
    with {:ok, bundle} <- DevBundle.verify(path),
         identity <- bundle.manifest["identity"],
         true <- identity["os"] == Atom.to_string(os),
         true <- identity["app_id"] == app_id do
      {:ok, bundle}
    else
      false -> {:error, "Bundle OS or app ID does not match the explicit request."}
      {:error, _} -> {:error, "Development bundle failed identity/hash/size verification."}
    end
  end

  defp selected_module(:status, options, _bundle) do
    if is_nil(options[:module]),
      do: {:ok, nil},
      else: {:error, "--module is only valid for reload."}
  end

  defp selected_module(:reload, options, bundle) do
    module = options[:module]
    modules = Enum.map(bundle.manifest["modules"], & &1["name"])

    if is_binary(module) and module in modules,
      do: {:ok, module},
      else: {:error, "Reload requires one module present in the verified bundle allowlist."}
  end

  defp expected_target_build_id(:status, options) do
    if is_nil(options[:expected_target_build_id]),
      do: {:ok, nil},
      else: {:error, "--expected-target-build-id is only valid for reload."}
  end

  defp expected_target_build_id(:reload, options) do
    value = options[:expected_target_build_id]

    if is_binary(value) and valid_digest?(value),
      do: {:ok, value},
      else:
        {:error, "Reload requires --expected-target-build-id from a successful status result."}
  end

  defp timeout_seconds(options) do
    value = Keyword.get(options, :timeout_seconds, @default_timeout_seconds)

    if is_integer(value) and value in 1..@max_timeout_seconds,
      do: {:ok, value},
      else: {:error, "--timeout-seconds must be from 1 to 60."}
  end

  defp valid_arguments(options, positional, invalid) do
    duplicate_options =
      options
      |> Keyword.keys()
      |> Enum.frequencies()
      |> Enum.filter(fn {_key, count} -> count > 1 end)

    cond do
      invalid != [] -> {:error, "Unknown or malformed development-control option."}
      positional != [] -> {:error, "Unexpected positional arguments."}
      duplicate_options != [] -> {:error, "Duplicate development-control option."}
      true -> :ok
    end
  end

  defp target(plan), do: %{"os" => Atom.to_string(plan.os), "device" => plan.device}

  defp module_descriptor(%{module: nil}), do: :null

  defp module_descriptor(plan) do
    entry = Enum.find(plan.bundle.manifest["modules"], &(&1["name"] == plan.module))
    Map.take(entry, ["name", "sha256", "size_bytes"])
  end

  defp artifact_ref(plan) do
    %{
      "path" => plan.bundle_path,
      "bundle_id" => plan.bundle.manifest["bundle_id"],
      "payload_size_bytes" => plan.bundle.manifest["total_payload_bytes"],
      "hash_status" => "verified"
    }
  end

  defp compatibility_identity(identity),
    do: Map.take(identity, ~w(app_id os target_arch otp_release erts_version elixir_version))

  defp safe_reason(reason)
       when reason in [
              "runtime_identity_mismatch",
              "audit_unavailable",
              "target_build_changed",
              "module_requires_restart",
              "authentication_required",
              "authentication_expired",
              "expired_request",
              "reload_failed",
              "invalid_request",
              "module_not_allowlisted_or_payload_invalid"
            ],
       do: reason

  defp safe_reason(_), do: nil

  defp result(status, exit_code, error, plan) do
    now = DateTime.utc_now() |> DateTime.to_iso8601()

    %{
      "schema_version" => 1,
      "operation" => "dev.control",
      "target" => if(plan, do: target(plan), else: :null),
      "started_at" => now,
      "finished_at" => now,
      "duration_ms" => 0,
      "status" => status,
      "exit_code" => exit_code,
      "artifact_ref" => if(plan, do: artifact_ref(plan), else: :null),
      "log_ref" => :null,
      "steps" => [],
      "error" => error || :null
    }
  end

  defp valid_digest?(value), do: is_binary(value) and Regex.match?(~r/\A[0-9a-f]{64}\z/, value)
end
