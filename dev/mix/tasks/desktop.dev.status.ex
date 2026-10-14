defmodule Mix.Tasks.Desktop.Dev.Status do
  @moduledoc "Runs one explicitly confirmed, status-only development exchange with an installed target."
  use Mix.Task

  @requirements ["app.config"]
  @shortdoc "Fetch an allowlisted live BEAM status from one exact dev target."

  @test_adapter_key :desktop_setup_status_task_test_adapters
  @test_adapter_env "DESKTOP_SETUP_STATUS_TEST_ADAPTERS"
  @library_project_file Path.expand("../../../mix.exs", __DIR__)
  @task_source_path Path.expand(__ENV__.file)

  @failure_codes ~w(
    bundle_build_failed
    cleanup_unconfirmed
    credentials_generation_failed
    dev_environment_invalid
    execution_failed
    host_project_required
    host_session_adapter_failed
    replay_guard_start_failed
    status_exchange_failed
    target_access_not_confirmed
    target_adapter_unavailable
    unclassified_failure
  )

  @field_provenance %{
    "selected_target" => ["target.os", "target.device", "runtime_identity.os"],
    "dev_config_matched_to_selected_target" => ["runtime_identity.app_id"],
    "dev_config_not_native_attestation" => [
      "runtime_identity.target_arch",
      "target_build_id",
      "candidate_bundle_id_label",
      "runtime_status.app_build_id",
      "runtime_status.runtime_profile",
      "allowed_modules"
    ],
    "live_target_vm" => [
      "runtime_identity.otp_release",
      "runtime_identity.erts_version",
      "runtime_identity.elixir_version",
      "runtime_status.app_version",
      "runtime_status.loaded_module_count",
      "vm_metrics.memory_bytes.total",
      "vm_metrics.memory_bytes.processes",
      "vm_metrics.process_count",
      "vm_metrics.process_limit",
      "vm_metrics.schedulers.normal_total",
      "vm_metrics.schedulers.normal_online",
      "vm_metrics.schedulers.dirty_cpu_total",
      "vm_metrics.schedulers.dirty_cpu_online",
      "vm_metrics.schedulers.dirty_io_total",
      "vm_metrics.capture_duration_us",
      "loaded_module_hashes"
    ],
    "host_request" => ["request_id", "audit_ref"],
    "app_build_id_is_independently_attested" => false
  }

  alias DesktopSetup.Devex.{
    ReplayGuard,
    StatusDiagnostic,
    StatusCredentials,
    StatusHostSession,
    StatusTargetAdapter
  }

  @impl Mix.Task
  def run(args) do
    test_adapters_active? = test_adapter_hook_active?()
    adapter_candidate = Process.delete(@test_adapter_key)

    adapters =
      if test_adapters_active? do
        adapter_candidate
      else
        %{}
      end

    trace_task_step(adapters, :task_run_entered)

    case execute(args, adapters) do
      {:ok, result} ->
        encode(result)

      {:error, message} ->
        details = failure_details(message)

        encode(%{
          "schema_version" => 1,
          "operation" => "dev.status",
          "status" => "blocked",
          "exit_code" => 2,
          "target" => details.target,
          "launcher" => launcher_provenance(),
          "result" => :null,
          "diagnostic" => details.diagnostic,
          "failure_code" => details.failure_code,
          "cleanup" => details.cleanup,
          "error" => details.error
        })

        Mix.raise("desktop.dev.status blocked (exit code 2).")
    end
  end

  @doc false
  def execute(args) when is_list(args), do: execute(args, %{})
  def execute(_), do: {:error, "Invalid status arguments."}

  @doc false
  def execute(args, adapters) when is_list(args) and is_map(adapters) do
    trace_task_step(adapters, :execute_entered)

    build_bundle = Map.get(adapters, :build_bundle, &Mix.Tasks.Desktop.Dev.Status.Bundle.build/1)
    build_callbacks = Map.get(adapters, :target_callbacks, &StatusTargetAdapter.callbacks/1)
    generate_credentials = Map.get(adapters, :generate_credentials, &StatusCredentials.generate/0)

    with :ok <- trace_success(dev_environment(), adapters, :dev_environment_valid),
         {:ok, host_config} <-
           trace_success(host_status_config(), adapters, :host_project_verified),
         {:ok, options} <- trace_success(parse_options(args), adapters, :options_parsed),
         :ok <- host_config_matches_options(host_config, options),
         {:ok, result} <-
           run_status_or_plan(
             options,
             host_config,
             adapters,
             build_bundle,
             build_callbacks,
             generate_credentials
           ) do
      {:ok, result}
    else
      {:error, :target_access_not_confirmed} ->
        {:error,
         {:status_failure,
          task_failure(
            :target_access_not_confirmed,
            StatusDiagnostic.new(:preflight, :target_access_not_confirmed, :task),
            :not_started
          )}}

      {:error, {:status_failure, _outcome}} = error ->
        error

      {:error, :dev_environment_required} ->
        {:error,
         {:status_failure,
          task_failure(
            :dev_environment_invalid,
            StatusDiagnostic.new(:preflight, :dev_environment_invalid, :task),
            :not_started
          )}}

      {:error, :host_project_required} ->
        {:error,
         {:status_failure,
          task_failure(
            :host_project_required,
            StatusDiagnostic.new(:preflight, :host_project_required, :task),
            :not_started
          )}}

      {:error, :invalid_status_options} ->
        {:error,
         {:status_failure,
          task_failure(
            :unclassified_failure,
            StatusDiagnostic.new(:preflight, :invalid_options, :task),
            :not_started
          )}}

      {:error, _reason} ->
        {:error,
         {:status_failure,
          task_failure(
            :execution_failed,
            StatusDiagnostic.new(:task, :execution_failed, :task),
            :unconfirmed
          )}}
    end
  rescue
    _ ->
      {:error,
       {:status_failure,
        task_failure(
          :execution_failed,
          StatusDiagnostic.new(:task, :execution_failed, :task),
          :unconfirmed
        )}}
  catch
    _, _ ->
      {:error,
       {:status_failure,
        task_failure(
          :execution_failed,
          StatusDiagnostic.new(:task, :execution_failed, :task),
          :unconfirmed
        )}}
  end

  def execute(args, _adapters) when is_list(args),
    do: {:error, "Invalid status adapters."}

  @doc false
  def field_provenance, do: @field_provenance

  @doc false
  # The separate-process test must opt in explicitly when it runs the dev task.
  def test_adapter_hook_active?,
    do:
      is_map(Process.get(@test_adapter_key)) and
        (Mix.env() == :test or System.get_env(@test_adapter_env) == "1")

  @doc false
  def failure_message(:target_cleanup_unconfirmed),
    do: "Target cleanup did not complete; status files may remain in the app container."

  def failure_message(:host_listener_cleanup_unconfirmed),
    do: "Host listener close was not confirmed."

  def failure_message(:host_and_target_cleanup_unconfirmed),
    do: "Host listener close and target cleanup were not confirmed."

  def failure_message(:credential_cleanup_unconfirmed),
    do: "Temporary credential cleanup failed; a private temp directory may remain."

  def failure_message(:host_cleanup_unconfirmed),
    do: "Host-side cleanup was not confirmed."

  def failure_message(:status_exchange_failed),
    do: "No valid status response was verified; the host and target cleanup completed."

  def failure_message(:target_access_not_confirmed),
    do: "Pass --confirm-target-access with one exact installed development target."

  def failure_message(:bundle_build_failed),
    do: "The status-only bundle could not be built or verified."

  def failure_message(:target_adapter_unavailable),
    do: "The exact target adapter is unavailable or invalid."

  def failure_message(:credentials_generation_failed),
    do: "Temporary status credentials could not be created safely."

  def failure_message(:dev_environment_invalid),
    do: "The status task is available only in the development environment."

  def failure_message(:host_project_required),
    do:
      "Run this task from a Phoenix host project with a valid :desktop_devex_status app configuration and app_build_id."

  def failure_message(:execution_failed),
    do: "The status task failed safely; cleanup results are included."

  def failure_message(:replay_guard_start_failed),
    do: "Status replay protection could not be started."

  def failure_message(:host_session_adapter_failed),
    do: "The host status session failed safely."

  def failure_message(:cleanup_unconfirmed),
    do: "Status exchange did not complete cleanly; cleanup results are included."

  def failure_message({:status_failure, %{failure_code: failure_code}}),
    do: failure_message(failure_code)

  def failure_message({:status_exchange_failed, diagnostic}) do
    case StatusDiagnostic.validate(diagnostic) do
      {:ok, %{"stage" => stage, "reason" => reason}} ->
        "Status exchange failed at #{stage}/#{reason}; the host and target cleanup completed."

      _ ->
        "No valid status response was verified; the host and target cleanup completed."
    end
  end

  def failure_message({:cleanup_unconfirmed, cleanup_scopes, :status_replay_guard_unavailable})
      when is_list(cleanup_scopes) do
    "Status replay protection was unavailable and cleanup was not confirmed for #{cleanup_scope_text(cleanup_scopes)}."
  end

  def failure_message({:cleanup_unconfirmed, cleanup_scopes, _status_reason})
      when is_list(cleanup_scopes) do
    "Status cleanup was not confirmed for #{cleanup_scope_text(cleanup_scopes)}."
  end

  def failure_message(_),
    do: "Status exchange failed; cleanup completion could not be confirmed."

  @doc false
  def run_session(target, bundle_path, credentials, callbacks, adapters \\ %{})

  def run_session(target, bundle_path, credentials, callbacks, adapters)
      when is_map(adapters) do
    start_guard = Map.get(adapters, :start_replay_guard, &ReplayGuard.start_link/0)
    stop_guard = Map.get(adapters, :stop_replay_guard, &safe_stop/1)
    run_status_session = Map.get(adapters, :run_status_session, &StatusHostSession.run/1)
    cleanup_credentials = Map.get(adapters, :cleanup_credentials, &StatusCredentials.cleanup/1)

    trace_task_step(adapters, :replay_guard_start_attempted)

    case safe_adapter_call(start_guard, []) do
      {:ok, replay_guard} ->
        trace_task_step(adapters, :replay_guard_started)

        options = %{
          confirmed_target_access: true,
          target: target,
          bundle_path: bundle_path,
          certificate_der: credentials.certificate_der,
          capability: credentials.capability,
          ssl_options: credentials.ssl_options,
          replay_guard: replay_guard,
          audit: &audit_event/1,
          stage: callbacks.stage,
          launch: callbacks.launch,
          cleanup: callbacks.cleanup
        }

        options =
          case Map.get(adapters, :listener_module) do
            module when is_atom(module) and not is_nil(module) ->
              Map.put(options, :listener_module, module)

            _ ->
              options
          end

        options =
          case Map.get(callbacks, :diagnostic) do
            callback when is_function(callback, 1) -> Map.put(options, :diagnostic, callback)
            _ -> options
          end

        session_result = safe_adapter_call(run_status_session, [options])
        trace_task_step(adapters, :host_session_returned)
        guard_result = safe_adapter_call(stop_guard, [replay_guard])

        trace_task_step(
          adapters,
          if(guard_result == :ok, do: :replay_guard_cleaned, else: :replay_guard_cleanup_failed)
        )

        credential_result = safe_adapter_call(cleanup_credentials, [credentials])

        trace_task_step(
          adapters,
          if(credential_result == :ok,
            do: :credentials_cleaned,
            else: :credentials_cleanup_failed
          )
        )

        combine_session_cleanup(target, session_result, guard_result, credential_result)

      _ ->
        trace_task_step(adapters, :replay_guard_start_failed)
        credential_result = safe_adapter_call(cleanup_credentials, [credentials])

        trace_task_step(
          adapters,
          if(credential_result == :ok,
            do: :credentials_cleaned,
            else: :credentials_cleanup_failed
          )
        )

        cleanup = %{
          host_listener: :not_started,
          target_files: :not_started,
          replay_guard: :not_started,
          credentials: cleanup_state(credential_result)
        }

        failure_code =
          if credential_result == :ok,
            do: :replay_guard_start_failed,
            else: :cleanup_unconfirmed

        outcome = %{
          failure_code: failure_code,
          diagnostic: StatusDiagnostic.new(:replay_guard, :start_failed),
          cleanup: cleanup,
          target: target
        }

        {:error, {:status_failure, outcome}}
    end
  end

  def run_session(_target, _bundle_path, _credentials, _callbacks, _adapters),
    do: {:error, :status_exchange_failed}

  defp combine_session_cleanup(target, session_result, guard_result, credential_result) do
    {session_failure_code, diagnostic, session_cleanup} = normalize_session_result(session_result)

    cleanup =
      Map.merge(session_cleanup, %{
        replay_guard: cleanup_state(guard_result),
        credentials: cleanup_state(credential_result)
      })

    cond do
      match?({:ok, _}, session_result) and all_cleanup_complete?(cleanup) ->
        session_result

      true ->
        failure_code =
          if all_cleanup_resolved?(cleanup), do: session_failure_code, else: :cleanup_unconfirmed

        outcome = %{
          failure_code: failure_code || :host_session_adapter_failed,
          diagnostic: diagnostic || StatusDiagnostic.new(:host_session, :adapter_failed),
          cleanup: cleanup,
          target: target
        }

        {:error, {:status_failure, outcome}}
    end
  end

  defp normalize_session_result({:ok, _status}) do
    {nil, nil, %{host_listener: :complete, target_files: :complete}}
  end

  defp normalize_session_result({:error, {:status_exchange_failed, diagnostic}}) do
    {:status_exchange_failed, validate_diagnostic(diagnostic),
     %{host_listener: :complete, target_files: :complete}}
  end

  defp normalize_session_result({:error, diagnostic}) when is_map(diagnostic) do
    case validate_diagnostic(diagnostic) do
      %{"stage" => "preflight"} = valid_diagnostic ->
        {:status_exchange_failed, valid_diagnostic,
         %{host_listener: :not_started, target_files: :not_started}}

      %{"stage" => "host_listener", "reason" => "open_failed"} = valid_diagnostic ->
        {:cleanup_unconfirmed, valid_diagnostic,
         %{host_listener: :unconfirmed, target_files: :not_started}}

      _ ->
        {:host_session_adapter_failed, nil,
         %{host_listener: :unconfirmed, target_files: :unconfirmed}}
    end
  end

  defp normalize_session_result({:error, {:status_session_failure, outcome}})
       when is_map(outcome) do
    cleanup =
      Map.get(outcome, :cleanup, %{})
      |> normalize_session_cleanup()

    {Map.get(outcome, :failure_code, :status_exchange_failed),
     validate_diagnostic(Map.get(outcome, :diagnostic)), cleanup}
  end

  defp normalize_session_result({:error, :target_cleanup_unconfirmed}) do
    {:cleanup_unconfirmed, nil, %{host_listener: :complete, target_files: :unconfirmed}}
  end

  defp normalize_session_result({:error, :host_listener_cleanup_unconfirmed}) do
    {:cleanup_unconfirmed, nil, %{host_listener: :unconfirmed, target_files: :complete}}
  end

  defp normalize_session_result({:error, :host_and_target_cleanup_unconfirmed}) do
    {:cleanup_unconfirmed, nil, %{host_listener: :unconfirmed, target_files: :unconfirmed}}
  end

  defp normalize_session_result({:error, :adapter_failed}) do
    {:host_session_adapter_failed, StatusDiagnostic.new(:host_session, :adapter_failed),
     %{host_listener: :unconfirmed, target_files: :unconfirmed}}
  end

  defp normalize_session_result(_),
    do:
      {:host_session_adapter_failed, nil,
       %{host_listener: :unconfirmed, target_files: :unconfirmed}}

  defp normalize_session_cleanup(cleanup) do
    %{
      host_listener: normalize_cleanup_state(Map.get(cleanup, :host_listener)),
      target_files: normalize_cleanup_state(Map.get(cleanup, :target_files))
    }
  end

  defp cleanup_state(:ok), do: :complete
  defp cleanup_state(_), do: :unconfirmed

  defp normalize_cleanup_state(value) when value in [:complete, :not_started, :unconfirmed],
    do: value

  defp normalize_cleanup_state(_), do: :unconfirmed

  defp all_cleanup_complete?(cleanup),
    do: Enum.all?(cleanup, fn {_key, state} -> state == :complete end)

  defp all_cleanup_resolved?(cleanup),
    do: Enum.all?(cleanup, fn {_key, state} -> state in [:complete, :not_started] end)

  defp cleanup_scope_text(scopes) do
    scopes
    |> Enum.map(fn
      :target -> "target files (which may remain)"
      :host_listener -> "the host listener"
      :replay_guard -> "the replay guard"
      :credentials -> "temporary credentials (a private temp directory may remain)"
      _ -> "an unknown cleanup scope"
    end)
    |> Enum.join(", ")
  end

  defp validate_diagnostic(diagnostic) do
    case StatusDiagnostic.validate(diagnostic) do
      {:ok, valid} -> valid
      _ -> nil
    end
  end

  defp confirm_target_access(options, adapters) do
    if options[:confirm_target_access] == true do
      trace_task_step(adapters, :target_access_confirmed)
      {:ok, options}
    else
      {:error, :target_access_not_confirmed}
    end
  end

  defp trace_success(result, adapters, event) do
    case result do
      :ok ->
        trace_task_step(adapters, event)

      {:ok, _value} ->
        trace_task_step(adapters, event)

      _ ->
        :ok
    end

    result
  end

  defp trace_task_step(adapters, event) when is_map(adapters) do
    case Map.get(adapters, :trace) do
      trace when is_function(trace, 1) ->
        _ = safe_adapter_call(trace, [event])
        :ok

      _ ->
        :ok
    end
  end

  defp trace_task_step(_, _), do: :ok

  defp build_bundle_result(builder, args) do
    case safe_adapter_call(builder, [args]) do
      {:ok, %{"target" => target, "artifact_ref" => %{"path" => path}} = result}
      when is_map(target) and is_binary(path) ->
        {:ok, result}

      _ ->
        {:error,
         {:status_failure,
          task_failure(
            :bundle_build_failed,
            StatusDiagnostic.new(:bundle_build, :build_failed),
            :not_started
          )}}
    end
  end

  defp target_callbacks_result(builder, target) do
    case safe_adapter_call(builder, [target]) do
      callbacks when is_map(callbacks) ->
        if is_function(callbacks[:stage], 3) and is_function(callbacks[:launch], 1) and
             is_function(callbacks[:cleanup], 1) and
             (is_nil(callbacks[:diagnostic]) or is_function(callbacks[:diagnostic], 1)) do
          {:ok, callbacks}
        else
          {:error,
           {:status_failure,
            task_failure(
              :target_adapter_unavailable,
              StatusDiagnostic.new(:preflight, :target_adapter_unavailable),
              :not_started,
              target
            )}}
        end

      _ ->
        {:error,
         {:status_failure,
          task_failure(
            :target_adapter_unavailable,
            StatusDiagnostic.new(:preflight, :target_adapter_unavailable),
            :not_started,
            target
          )}}
    end
  end

  defp session_adapters(adapters, _target) when is_map(adapters), do: {:ok, adapters}

  defp session_adapters(_adapters, target) do
    {:error,
     {:status_failure,
      task_failure(
        :target_adapter_unavailable,
        StatusDiagnostic.new(:preflight, :target_adapter_unavailable),
        :not_started,
        target
      )}}
  end

  defp credentials_result(generator, target) do
    case safe_adapter_call(generator, []) do
      {:ok, %StatusCredentials.Session{} = credentials} ->
        {:ok, credentials}

      _ ->
        {:error,
         {:status_failure,
          task_failure(
            :credentials_generation_failed,
            StatusDiagnostic.new(:credentials, :generation_failed),
            :unconfirmed,
            target
          )}}
    end
  end

  defp task_failure(failure_code, diagnostic, credential_cleanup, target \\ nil) do
    %{
      failure_code: failure_code,
      diagnostic: diagnostic,
      cleanup: %{
        host_listener: :not_started,
        target_files: :not_started,
        replay_guard: :not_started,
        credentials: credential_cleanup
      },
      target: target
    }
  end

  defp safe_adapter_call(function, args) when is_function(function) do
    case apply(function, args) do
      result -> result
    end
  rescue
    _ -> {:error, :adapter_failed}
  catch
    _, _ -> {:error, :adapter_failed}
  end

  defp safe_adapter_call(_, _), do: {:error, :adapter_failed}

  defp audit_event(event) when is_map(event) do
    event
    |> :json.encode()
    |> IO.iodata_to_binary()
    |> then(&IO.write(:stderr, ["desktop.dev.status.audit=", &1, "\n"]))

    :ok
  rescue
    _ -> {:error, :audit_unavailable}
  end

  defp audit_event(_), do: {:error, :audit_unavailable}

  defp safe_stop(replay_guard) do
    case GenServer.stop(replay_guard) do
      :ok -> :ok
      _ -> {:error, :replay_guard_cleanup_failed}
    end
  rescue
    _ -> {:error, :replay_guard_cleanup_failed}
  catch
    _, _ -> {:error, :replay_guard_cleanup_failed}
  end

  defp parse_options(args) do
    {options, positional, invalid} =
      OptionParser.parse(args,
        strict: [
          os: :string,
          device: :string,
          app_id: :string,
          target_arch: :string,
          confirm_target_access: :boolean,
          dry_run: :boolean
        ]
      )

    duplicate =
      Keyword.keys(options) |> Enum.frequencies() |> Enum.any?(fn {_key, count} -> count > 1 end)

    if positional == [] and invalid == [] and not duplicate do
      {:ok, options}
    else
      {:error, :invalid_status_options}
    end
  end

  @doc false
  def bundle_args(options) do
    [:os, :device, :app_id, :target_arch]
    |> Enum.flat_map(fn key ->
      ["--#{String.replace(Atom.to_string(key), "_", "-")}", options[key]]
    end)
  end

  defp dev_environment do
    if Mix.env() == :dev, do: :ok, else: {:error, :dev_environment_required}
  end

  defp host_status_config do
    project_config = Mix.Project.config()
    app = project_config[:app]
    project_file = Mix.Project.project_file()
    config = if is_atom(app), do: Application.get_env(app, :desktop_devex_status)
    config = normalize_config(config)

    if is_atom(app) and is_binary(project_file) and
         Path.expand(project_file) != @library_project_file and
         valid_host_app?(app) and
         valid_host_status_config?(config) do
      {:ok, %{app: app, config: config}}
    else
      {:error, :host_project_required}
    end
  rescue
    _ -> {:error, :host_project_required}
  end

  defp normalize_config(config) when is_list(config), do: Map.new(config)
  defp normalize_config(config), do: config

  defp valid_host_status_config?(config) when is_map(config) do
    map_size(config) == 5 and valid_app_id?(config_field(config, :app_id)) and
      valid_target_arch?(config_field(config, :target_arch)) and
      valid_app_build_id?(config_field(config, :app_build_id)) and
      valid_runtime_profile?(config_field(config, :runtime_profile)) and
      valid_status_module_allowlist?(config_field(config, :status_module_allowlist))
  end

  defp valid_host_status_config?(_), do: false

  defp valid_host_app?(app) do
    app_name = Atom.to_string(app)
    Regex.match?(~r/\A[a-z][a-z0-9_]{0,63}\z/, app_name)
  end

  defp config_field(config, key), do: Map.get(config, key) || Map.get(config, Atom.to_string(key))

  defp valid_app_id?(app_id) when is_binary(app_id),
    do: Regex.match?(~r/\A[A-Za-z0-9-]+(?:\.[A-Za-z0-9-]+)+\z/, app_id)

  defp valid_app_id?(_), do: false

  defp valid_target_arch?(target_arch) when is_binary(target_arch),
    do:
      target_arch in [
        "ios-device-arm64",
        "ios-simulator-arm64",
        "ios-simulator-x86_64",
        "android-arm64-v8a",
        "android-armeabi-v7a",
        "android-x86_64"
      ]

  defp valid_target_arch?(_), do: false

  defp valid_runtime_profile?(profile) when is_list(profile),
    do: valid_runtime_profile?(Map.new(profile))

  defp valid_runtime_profile?(profile) when is_map(profile) and map_size(profile) == 2 do
    database = config_field(profile, :database)
    nifs = config_field(profile, :nifs)

    database in ["none", "sqlite", "postgresql"] and nifs in ["none", "exqlite"]
  end

  defp valid_runtime_profile?(_), do: false

  defp valid_status_module_allowlist?(modules) when is_list(modules) and length(modules) <= 64 do
    names = Enum.map(modules, &status_module_name/1)

    Enum.all?(names, &is_binary/1) and
      Enum.all?(names, &Regex.match?(~r/\A[A-Z][A-Za-z0-9_]*(?:\.[A-Z][A-Za-z0-9_]*)*\z/, &1)) and
      length(Enum.uniq(names)) == length(names)
  rescue
    _ -> false
  end

  defp valid_status_module_allowlist?(_), do: false

  defp status_module_name(module) when is_atom(module),
    do: module |> Atom.to_string() |> status_module_name()

  defp status_module_name("Elixir." <> module), do: module
  defp status_module_name(module) when is_binary(module), do: module
  defp status_module_name(_), do: nil

  defp valid_app_build_id?(app_build_id) when is_binary(app_build_id),
    do: Regex.match?(~r/\A[0-9a-f]{64}\z/, app_build_id)

  defp valid_app_build_id?(_), do: false

  defp host_config_matches_options(%{config: config}, options) do
    config_app_id = config_field(config, :app_id)
    config_target_arch = config_field(config, :target_arch)

    if options[:app_id] == config_app_id and options[:target_arch] == config_target_arch do
      if valid_target_arch_for_os?(options[:os], options[:target_arch]) and
           valid_status_device?(options[:os], options[:device]) do
        :ok
      else
        {:error, :invalid_status_options}
      end
    else
      {:error, :host_project_required}
    end
  end

  defp valid_target_arch_for_os?("ios", arch),
    do: arch in ["ios-device-arm64", "ios-simulator-arm64", "ios-simulator-x86_64"]

  defp valid_target_arch_for_os?("android", arch),
    do: arch in ["android-arm64-v8a", "android-armeabi-v7a", "android-x86_64"]

  defp valid_target_arch_for_os?(_, _), do: false

  defp valid_status_device?("ios", device) when is_binary(device),
    do:
      Regex.match?(
        ~r/\A[0-9A-Fa-f]{8}-[0-9A-Fa-f]{4}-[0-9A-Fa-f]{4}-[0-9A-Fa-f]{4}-[0-9A-Fa-f]{12}\z/,
        device
      )

  defp valid_status_device?("android", device) when is_binary(device),
    do: Regex.match?(~r/\A[A-Za-z0-9][A-Za-z0-9._:-]{0,127}\z/, device)

  defp valid_status_device?(_, _), do: false

  defp run_status_or_plan(
         options,
         host_config,
         adapters,
         build_bundle,
         build_callbacks,
         generate_credentials
       ) do
    if Keyword.get(options, :dry_run, false) do
      planned_status(options, host_config)
    else
      execute_status(options, adapters, build_bundle, build_callbacks, generate_credentials)
    end
  end

  defp planned_status(options, host_config) do
    target = target_from_options(options)
    config = host_config.config

    {:ok,
     %{
       "schema_version" => 1,
       "operation" => "dev.status",
       "status" => "planned",
       "exit_code" => 0,
       "target" => target,
       "host_project" => %{
         "app" => Atom.to_string(host_config.app),
         "project_root" => Mix.Project.project_file() |> Path.dirname() |> Path.expand(),
         "app_id" => config_field(config, :app_id),
         "target_arch" => config_field(config, :target_arch),
         "app_build_id" => config_field(config, :app_build_id)
       },
       "launcher" => launcher_provenance(),
       "result" => :null,
       "plan" => %{
         "bundle" => "not_built",
         "credentials" => "not_started",
         "host_listener" => "not_started",
         "target_access" => "not_started"
       },
       "diagnostic" => :null,
       "error" => :null
     }}
  end

  defp execute_status(options, adapters, build_bundle, build_callbacks, generate_credentials) do
    with {:ok, options} <- confirm_target_access(options, adapters),
         bundle_args <- bundle_args(options),
         {:ok, bundle_result} <-
           trace_success(build_bundle_result(build_bundle, bundle_args), adapters, :bundle_built),
         target <- bundle_result["target"],
         bundle_path <- bundle_result["artifact_ref"]["path"],
         {:ok, callbacks} <-
           trace_success(
             target_callbacks_result(build_callbacks, target),
             adapters,
             :target_callbacks_ready
           ),
         {:ok, session_adapters} <-
           session_adapters(Map.get(adapters, :session_adapters, %{}), target),
         session_adapters <- Map.put(session_adapters, :trace, Map.get(adapters, :trace)),
         {:ok, credentials} <-
           trace_success(
             credentials_result(generate_credentials, target),
             adapters,
             :credentials_generated
           ),
         result <- run_session(target, bundle_path, credentials, callbacks, session_adapters) do
      case result do
        {:ok, status} ->
          {:ok,
           %{
             "schema_version" => 1,
             "operation" => "dev.status",
             "status" => "succeeded",
             "exit_code" => 0,
             "target" => target,
             "launcher" => launcher_provenance(),
             "result" => status,
             "field_provenance" => @field_provenance,
             "diagnostic" => :null,
             "error" => :null
           }}

        {:error, reason} ->
          {:error, reason}
      end
    else
      {:error, :target_access_not_confirmed} ->
        {:error,
         {:status_failure,
          task_failure(
            :target_access_not_confirmed,
            StatusDiagnostic.new(:preflight, :target_access_not_confirmed, :task),
            :not_started
          )}}

      {:error, {:status_failure, _outcome}} = error ->
        error

      {:error, _reason} ->
        {:error,
         {:status_failure,
          task_failure(
            :execution_failed,
            StatusDiagnostic.new(:task, :execution_failed, :task),
            :unconfirmed
          )}}
    end
  end

  defp target_from_options(options) do
    %{
      "os" => options[:os],
      "device" => options[:device],
      "app_id" => options[:app_id]
    }
  end

  defp launcher_provenance do
    {{:file, loaded_beam_path}, {__MODULE__, loaded_beam, object_code_path}} =
      {:code.is_loaded(__MODULE__), :code.get_object_code(__MODULE__)}

    beam_path = loaded_beam_path |> List.to_string() |> Path.expand()
    object_code_path = object_code_path |> List.to_string() |> Path.expand()

    if beam_path != object_code_path do
      raise "loaded launcher BEAM path changed"
    end

    {:ok, {_module, chunks}} =
      :beam_lib.chunks(String.to_charlist(beam_path), [:compile_info])

    compile_source_path =
      chunks
      |> Keyword.fetch!(:compile_info)
      |> Keyword.fetch!(:source)
      |> List.to_string()
      |> Path.expand()

    source_sha256 = sha256_file(@task_source_path)
    compile_metadata_source_sha256 = sha256_file(compile_source_path)
    loaded_beam_sha256 = sha256_binary(loaded_beam)
    beam_file_sha256 = sha256_file(beam_path)

    %{
      "source_path" => @task_source_path,
      "source_sha256" => source_sha256,
      "beam_path" => beam_path,
      "beam_sha256" => beam_file_sha256,
      "loaded_beam_sha256" => loaded_beam_sha256,
      "loaded_beam_matches_file" => loaded_beam_sha256 == beam_file_sha256,
      "compile_metadata_source_path" => compile_source_path,
      "compile_metadata_source_sha256" => compile_metadata_source_sha256,
      "compile_metadata_source_matches_current_file" =>
        compile_source_path == @task_source_path and
          compile_metadata_source_sha256 == source_sha256
    }
  end

  defp sha256_file(path) do
    path |> File.read!() |> then(&:crypto.hash(:sha256, &1)) |> Base.encode16(case: :lower)
  end

  defp sha256_binary(binary), do: :crypto.hash(:sha256, binary) |> Base.encode16(case: :lower)

  defp encode(result), do: result |> :json.encode() |> IO.iodata_to_binary() |> IO.puts()

  defp diagnostic_from_reason({:status_exchange_failed, diagnostic}) do
    case StatusDiagnostic.validate(diagnostic) do
      {:ok, valid} -> valid
      _ -> :null
    end
  end

  defp diagnostic_from_reason({:status_failure, %{diagnostic: diagnostic}}) do
    case StatusDiagnostic.validate(diagnostic) do
      {:ok, valid} -> valid
      _ -> :null
    end
  end

  defp diagnostic_from_reason(_), do: :null

  defp failure_text(message) when is_binary(message), do: message
  defp failure_text(reason), do: failure_message(reason)

  defp failure_details({:status_failure, outcome}) when is_map(outcome) do
    %{
      target: Map.get(outcome, :target) || :null,
      diagnostic: diagnostic_from_reason({:status_failure, outcome}),
      failure_code:
        outcome |> Map.get(:failure_code, :unclassified_failure) |> normalize_failure_code(),
      cleanup: cleanup_json(Map.get(outcome, :cleanup, %{})),
      error: failure_text({:status_failure, outcome})
    }
  end

  defp failure_details(reason) do
    %{
      target: :null,
      diagnostic: diagnostic_from_reason(reason),
      failure_code: "unclassified_failure",
      cleanup: %{
        "host_listener" => "not_started",
        "target_files" => "not_started",
        "replay_guard" => "not_started",
        "credentials" => "not_started"
      },
      error: failure_text(reason)
    }
  end

  defp normalize_failure_code(code) when is_atom(code) do
    code_name = Atom.to_string(code)
    if code_name in @failure_codes, do: code_name, else: "unclassified_failure"
  end

  defp normalize_failure_code(_), do: "unclassified_failure"

  defp cleanup_json(cleanup) when is_map(cleanup) do
    Map.new([:host_listener, :target_files, :replay_guard, :credentials], fn key ->
      {Atom.to_string(key),
       cleanup |> Map.get(key) |> normalize_cleanup_state() |> Atom.to_string()}
    end)
  end

  defp cleanup_json(_), do: %{}
end
