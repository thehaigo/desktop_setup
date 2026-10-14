defmodule DesktopSetup.Devex.StatusDiagnostic do
  @moduledoc false

  @schema_version 1
  @stage_reasons %{
    preflight:
      ~w(dev_environment_invalid invalid_options host_project_required target_access_not_confirmed bundle_config_invalid target_adapter_unavailable),
    credentials: ~w(generation_failed),
    bundle_build: ~w(build_failed),
    replay_guard: ~w(start_failed),
    host_session: ~w(adapter_failed),
    task: ~w(execution_failed),
    host_listener: ~w(open_failed close_failed accept_failed),
    target_staging:
      ~w(container_unavailable bundle_mismatch status_root_exists unsafe_status_root stage_failed),
    target_launch: ~w(launch_failed),
    target_bootstrap:
      ~w(entrypoint_not_observed entrypoint_started bundle_verified bundle_invalid app_unavailable diagnostic_write_failed),
    target_diagnostic:
      ~w(root_missing ownership_mismatch marker_missing marker_invalid marker_read_failed),
    bootstrap_consumption: ~w(started consumed missing invalid),
    vm_capture: ~w(started complete snapshot_unavailable snapshot_invalid app_unavailable),
    tls_setup: ~w(started ssl_unavailable),
    tls_handshake: ~w(started connection_failed handshake_failed hostname_mismatch complete),
    certificate_pin: ~w(started mismatch verification_failed),
    http_request: ~w(started send_failed request_rejected),
    authentication: ~w(rejected expired),
    response_validation:
      ~w(started complete timeout http_rejected invalid_headers invalid_document response_send_failed),
    response_identity: ~w(matched mismatch target_mismatch runtime_mismatch build_mismatch),
    timeout: ~w(target_request_timeout response_timeout),
    cleanup:
      ~w(listener_unconfirmed target_files_unconfirmed replay_guard_unconfirmed credentials_unconfirmed status_root_unconfirmed owned_parent_unconfirmed)
  }

  @observations ~w(marker_read marker_missing marker_invalid marker_read_failed root_missing ownership_mismatch write_failed)

  @doc "Creates a bounded diagnostic from a fixed stage and reason vocabulary."
  def new(stage, reason, source \\ :host)

  def new(stage, reason, source) when is_atom(stage) and is_atom(reason) and is_atom(source) do
    stage_name = Atom.to_string(stage)
    reason_name = Atom.to_string(reason)

    if reason_name in Map.get(@stage_reasons, stage, []) and source in [:host, :target, :task] do
      %{
        "schema_version" => @schema_version,
        "stage" => stage_name,
        "reason" => reason_name,
        "source" => Atom.to_string(source)
      }
    else
      new(:preflight, :invalid_options, :task)
    end
  end

  def new(_, _, _), do: new(:preflight, :invalid_options, :task)

  @doc "Adds one fixed observation about how a diagnostic marker was handled."
  def with_observation(diagnostic, observation) when is_atom(observation) do
    case {validate(diagnostic), Atom.to_string(observation)} do
      {{:ok, valid}, observation} when observation in @observations ->
        {:ok, Map.put(valid, "observation", observation)}

      _ ->
        {:error, :invalid_status_diagnostic}
    end
  rescue
    _ -> {:error, :invalid_status_diagnostic}
  end

  def with_observation(_, _), do: {:error, :invalid_status_diagnostic}

  @doc "Validates a diagnostic document without evaluating or inspecting arbitrary values."
  def validate(document) when is_map(document) do
    base_keys = ["schema_version", "stage", "reason", "source"]
    keys = Enum.sort(Map.keys(document))

    with true <- keys in [Enum.sort(base_keys), Enum.sort(base_keys ++ ["observation"])],
         true <- document["schema_version"] == @schema_version,
         {stage, reasons} <-
           Enum.find(@stage_reasons, fn {stage, _} ->
             Atom.to_string(stage) == document["stage"]
           end),
         true <- document["reason"] in reasons,
         true <- document["source"] in ~w(host target task),
         true <-
           not Map.has_key?(document, "observation") or
             document["observation"] in @observations do
      valid =
        %{
          "schema_version" => @schema_version,
          "stage" => Atom.to_string(stage),
          "reason" => document["reason"],
          "source" => document["source"]
        }

      valid =
        if Map.has_key?(document, "observation"),
          do: Map.put(valid, "observation", document["observation"]),
          else: valid

      {:ok, valid}
    else
      _ -> {:error, :invalid_status_diagnostic}
    end
  rescue
    _ -> {:error, :invalid_status_diagnostic}
  end

  def validate(_), do: {:error, :invalid_status_diagnostic}

  def max_bytes, do: 512
end
