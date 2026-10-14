defmodule DesktopSetup.Devex.IexControl do
  @moduledoc "Plans and runs one explicitly authorized target IEx session."

  alias DesktopSetup.Devex.{
    IexBootstrap,
    IexCredentials,
    IexDevBundle,
    IexHostSession,
    IexSession,
    IexTLSHostListener,
    StatusTargetAdapter
  }

  @library_project_file Path.expand("../../../mix.exs", __DIR__)
  @target_arches ~w(ios-simulator-arm64 ios-simulator-x86_64 android-arm64-v8a android-armeabi-v7a android-x86_64)
  @sha256 ~r/\A[0-9a-f]{64}\z/
  @safe_failure_details ~w(peer_closed not_owner not_connected timeout tls_alert transport_error send_exception invalid_return frame_too_large invalid_frame invalid_arguments)a
  @iex_failure_codes [
    :host_channel_invalid,
    :host_close_request_invalid,
    :host_request_invalid,
    :host_session_open_failed,
    :host_session_outcome_invalid,
    :iex_bootstrap_invalid,
    :iex_session_failed_safely,
    :session_idle_timeout,
    :target_authentication_failed,
    :target_bootstrap_stage_failed,
    :target_close_response_failed,
    :target_close_response_invalid,
    :target_close_send_failed,
    :target_close_timeout,
    :target_connection_failed,
    :target_connection_timeout,
    :target_disconnected,
    :target_disconnected_or_response_invalid,
    :target_hello_invalid,
    :target_hello_timeout,
    :target_launch_failed,
    :target_request_send_failed,
    :target_ready_invalid,
    :target_ready_timeout,
    :target_response_invalid,
    :target_response_mismatch,
    :target_response_timeout,
    :target_welcome_send_failed,
    :terminal_input_failed,
    :terminal_output_failed
  ]

  @doc "Validates an exact target and returns a no-side-effect plan."
  def plan(args, cwd \\ File.cwd!(), host \\ current_host())

  def plan(args, cwd, host) when is_list(args) and is_binary(cwd) and is_map(host) do
    {options, positional, invalid} =
      OptionParser.parse(args,
        strict: [
          os: :string,
          device: :string,
          app_id: :string,
          target_arch: :string,
          plan: :boolean,
          confirm_target_access: :boolean,
          confirm_code_execution: :boolean,
          confirm_app_restart: :boolean
        ]
      )

    with :ok <- valid_options(options, positional, invalid),
         {:ok, app, config} <- valid_host(host),
         {:ok, target} <- selected_target(options, config),
         {:ok, bundle_id} <- IexDevBundle.bundle_id(target, app) do
      {:ok,
       %{
         app: app,
         cwd: Path.expand(cwd),
         target: target,
         bundle_id: bundle_id,
         plan_only: Keyword.get(options, :plan, false),
         confirm_target_access: Keyword.get(options, :confirm_target_access, false),
         confirm_code_execution: Keyword.get(options, :confirm_code_execution, false),
         confirm_app_restart: Keyword.get(options, :confirm_app_restart, false)
       }}
    else
      {:error, _reason} = error -> error
      _ -> {:error, :invalid_iex_options}
    end
  rescue
    _ -> {:error, :invalid_iex_options}
  catch
    _, _ -> {:error, :invalid_iex_options}
  end

  def plan(_, _, _), do: {:error, :invalid_iex_options}

  @doc "Serializes a validated plan without building files or opening a connection."
  def planned_result(plan) when is_map(plan) do
    %{
      "schema_version" => 1,
      "operation" => "dev.iex",
      "status" => "planned",
      "exit_code" => 0,
      "target" => plan.target,
      "host_app" => Atom.to_string(plan.app),
      "support_bundle_id" => plan.bundle_id,
      "app_restart_required" => true,
      "privilege_model" => "arbitrary Elixir runs with full target BEAM privileges",
      "target_build_id_is_independently_attested" => false,
      "plan" => %{
        "support_bundle" => "not_built",
        "credentials" => "not_started",
        "host_listener" => "not_started",
        "target_access" => "not_started",
        "code_execution" => "not_started",
        "app_restart" => "not_started"
      }
    }
  end

  @doc "Executes a plan only after target, code-execution, and app-restart confirmations."
  def run(%{confirm_target_access: false} = plan, _adapters),
    do: result("blocked", 2, "target access confirmation is required", plan)

  def run(%{confirm_code_execution: false} = plan, _adapters),
    do: result("blocked", 2, "code execution confirmation is required", plan)

  def run(%{confirm_app_restart: false} = plan, _adapters),
    do: result("blocked", 2, "app restart confirmation is required", plan)

  def run(%{target: target, app: app} = plan, adapters) when is_map(adapters) do
    build_bundle = Map.get(adapters, :build_bundle, &IexDevBundle.build/3)
    target_callbacks = Map.get(adapters, :target_callbacks, &iex_target_callbacks/1)
    generate_credentials = Map.get(adapters, :generate_credentials, &IexCredentials.generate/0)

    with {:ok, bundle_path} <- bundle_path(plan),
         {:ok, bundle} <- safe_apply(build_bundle, [bundle_path, target, app]),
         {:ok, callbacks} <- safe_apply(target_callbacks, [target]),
         :ok <- valid_callbacks(callbacks) do
      run_with_credentials(plan, bundle, callbacks, generate_credentials, adapters)
    else
      _ -> result("failed", 1, "IEx preparation failed safely", plan)
    end
  rescue
    _ -> result("failed", 1, "IEx preparation failed safely", plan)
  catch
    _, _ -> result("failed", 1, "IEx preparation failed safely", plan)
  end

  def run(_, _), do: result("blocked", 2, "invalid IEx plan", nil)

  @doc false
  def execute(args, host \\ current_host(), adapters \\ %{})

  def execute(args, host, adapters) when is_list(args) and is_map(host) and is_map(adapters) do
    case plan(args, File.cwd!(), host) do
      {:ok, %{plan_only: true} = plan} -> {:ok, planned_result(plan)}
      {:ok, plan} -> {:ok, run(plan, adapters)}
      {:error, reason} -> {:ok, result("blocked", 2, safe_reason(reason), nil)}
    end
  end

  def execute(_, _, _), do: {:ok, result("blocked", 2, "invalid IEx options", nil)}

  defp run_with_credentials(plan, bundle, callbacks, generate_credentials, adapters) do
    case safe_apply(generate_credentials, []) do
      {:ok, credentials} ->
        result =
          try do
            run_with_listener(plan, bundle, callbacks, credentials, adapters)
          rescue
            _ -> result("failed", 1, "IEx session failed safely", plan)
          catch
            _, _ -> result("failed", 1, "IEx session failed safely", plan)
          end

        credential_cleanup =
          safe_apply(Map.get(adapters, :cleanup_credentials, &IexCredentials.cleanup/1), [
            credentials
          ])

        credential_state =
          if credential_cleanup == :ok, do: "generated_and_removed", else: "removal_unconfirmed"

        result
        |> attach_cleanup(:credentials, credential_cleanup)
        |> progress(%{"credentials" => credential_state})
        |> finalize_cleanup()

      _ ->
        result("failed", 1, "temporary IEx credentials could not be created", plan)
        |> progress(%{
          "support_bundle" => "built_and_verified",
          "credentials" => "generation_failed"
        })
    end
  end

  defp run_with_listener(plan, bundle, callbacks, credentials, adapters) do
    open_listener = Map.get(adapters, :open_listener, &IexTLSHostListener.open/1)

    case safe_apply(open_listener, [credentials.ssl_options]) do
      {:ok, listener} ->
        {exchange_result, target_cleanup} =
          try do
            exchange_result = exchange(plan, bundle, callbacks, credentials, listener, adapters)
            cleanup_result = cleanup_target(callbacks, plan.target)
            {exchange_result, cleanup_result}
          rescue
            _ ->
              cleanup_result = cleanup_target(callbacks, plan.target)
              {result("failed", 1, "IEx session failed safely", plan), cleanup_result}
          catch
            _, _ ->
              cleanup_result = cleanup_target(callbacks, plan.target)
              {result("failed", 1, "IEx session failed safely", plan), cleanup_result}
          end

        listener_cleanup =
          safe_apply(Map.get(adapters, :close_listener, &IexTLSHostListener.close/1), [listener])

        progress = %{
          "target_access" =>
            if(target_cleanup == :ok, do: "staged_and_cleaned", else: "cleanup_unconfirmed"),
          "host_listener" => if(listener_cleanup == :ok, do: "closed", else: "close_unconfirmed")
        }

        exchange_result
        |> attach_cleanup(:target_files, target_cleanup)
        |> attach_cleanup(:host_listener, listener_cleanup)
        |> progress(progress)

      _ ->
        result("failed", 1, "loopback IEx listener could not be opened", plan)
        |> progress(%{
          "support_bundle" => "built_and_verified",
          "credentials" => "created",
          "host_listener" => "open_failed"
        })
    end
  end

  defp exchange(plan, bundle, callbacks, credentials, listener, adapters) do
    case Base.url_decode64(credentials.capability, padding: false) do
      {:ok, raw_capability} when byte_size(raw_capability) == 32 ->
        exchange_with_capability(
          plan,
          bundle,
          callbacks,
          credentials,
          listener,
          adapters,
          raw_capability
        )

      _ ->
        result("failed", 1, "IEx capability could not be validated", plan)
    end
  end

  defp exchange_with_capability(
         plan,
         bundle,
         callbacks,
         credentials,
         listener,
         adapters,
         raw_capability
       ) do
    target = plan.target
    now = DateTime.utc_now()
    route = transport(target, listener.port)
    session_id = "iex-" <> (:crypto.strong_rand_bytes(16) |> Base.encode16(case: :lower))

    bootstrap = %{
      "schema_version" => 1,
      "operation" => "iex",
      "build_configuration" => "debug",
      "target_identity_verified" => true,
      "target_access_confirmed" => true,
      "code_execution_confirmed" => true,
      "session_id" => session_id,
      "target" => target,
      "endpoint" => %{
        "scheme" => "tls",
        "host" => "127.0.0.1",
        "port" => listener.port,
        "path" => "/v1/iex"
      },
      "transport" => route,
      "server_certificate_sha256" => credentials.certificate_sha256,
      "capability" => credentials.capability,
      "issued_at" => DateTime.to_iso8601(now),
      "expires_at" =>
        DateTime.add(now, IexBootstrap.max_lifetime_seconds(), :second)
        |> DateTime.to_iso8601(),
      "idle_timeout_seconds" => IexSession.max_idle_seconds(),
      "max_evaluations" => IexSession.max_evaluations()
    }

    with {:ok, grant} <-
           stage_result(:bootstrap, IexBootstrap.validate(bootstrap, target, now)),
         :ok <-
           stage_result(
             :target_stage,
             safe_callback(callbacks.stage, [bundle.path, bootstrap, target])
           ),
         :ok <- stage_result(:target_launch, safe_callback(callbacks.launch, [target])),
         {:ok, channel} <-
           stage_result(
             :target_connect,
             accept_target(listener, grant.transport, grant.expires_at, adapters)
           ),
         {:ok, session} <-
           stage_result(:host_session_open, open_host_session(target, raw_capability, grant)),
         {:ok, outcome} <- run_host_session(session, raw_capability, channel, adapters),
         {:ok, outcome} <- normalize_session_outcome(outcome) do
      %{
        "schema_version" => 1,
        "operation" => "dev.iex",
        "status" => "succeeded",
        "exit_code" => 0,
        "target" => target,
        "app_restart_required" => true,
        "plan" => %{
          "support_bundle" => "built_and_verified",
          "credentials" => "generated",
          "host_listener" => "opened",
          "target_access" => "selected_target_staged",
          "code_execution" => "session_closed",
          "app_restart" => "terminated_and_relaunched"
        },
        "session" => outcome,
        "privilege_model" => "arbitrary Elixir ran with full target BEAM privileges",
        "target_build_id_is_independently_attested" => false,
        "error" => :null
      }
    else
      {:error, {:iex_failure, code, detail}}
      when code in @iex_failure_codes and detail in @safe_failure_details ->
        classified_failure(plan, code)
        |> Map.put("failure_detail", Atom.to_string(detail))

      {:error, code} when code in @iex_failure_codes ->
        classified_failure(plan, code)

      {:error, :invalid_session_outcome} ->
        classified_failure(plan, :host_session_outcome_invalid)

      _ ->
        classified_failure(plan, :iex_session_failed_safely)
    end
  end

  defp stage_result(_stage, :ok), do: :ok
  defp stage_result(_stage, {:ok, _value} = result), do: result

  defp stage_result(:target_connect, {:error, reason})
       when reason in [:timeout, :bootstrap_expired],
       do: {:error, {:iex_failure, :target_connection_timeout}}

  defp stage_result(:target_connect, _result),
    do: {:error, {:iex_failure, :target_connection_failed}}

  defp stage_result(:bootstrap, _result), do: {:error, {:iex_failure, :iex_bootstrap_invalid}}

  defp stage_result(:target_stage, _result),
    do: {:error, {:iex_failure, :target_bootstrap_stage_failed}}

  defp stage_result(:target_launch, _result),
    do: {:error, {:iex_failure, :target_launch_failed}}

  defp stage_result(:host_session_open, _result),
    do: {:error, {:iex_failure, :host_session_open_failed}}

  defp classified_failure(plan, code) when code in @iex_failure_codes do
    result("failed", 1, "IEx session failed safely", plan)
    |> Map.put("error_code", Atom.to_string(code))
  end

  defp accept_target(listener, transport, expires_at, adapters) do
    timeout_ms = remaining_bootstrap_ms(expires_at, DateTime.utc_now())

    if timeout_ms > 0 do
      accept =
        Map.get(adapters, :accept_target, fn listener, transport, timeout ->
          IexTLSHostListener.accept(listener, transport, timeout)
        end)

      safe_apply(accept, [listener, transport, timeout_ms])
    else
      {:error, :bootstrap_expired}
    end
  end

  defp remaining_bootstrap_ms(expires_at, now) do
    case DateTime.from_iso8601(expires_at) do
      {:ok, expires, _offset} -> max(DateTime.diff(expires, now, :millisecond), 0)
      _ -> 0
    end
  end

  defp open_host_session(target, capability, grant) do
    now = DateTime.utc_now()
    options = IexBootstrap.session_options(grant, now)

    case IexSession.open(target, capability, options, now) do
      {:ok, session} -> {:ok, session}
      {:error, _reason} = error -> error
    end
  end

  defp run_host_session(session, capability, channel, adapters) do
    run_session = Map.get(adapters, :run_host_session, &IexHostSession.run/5)
    input = Map.get(adapters, :input_fun, &console_input/0)
    output = Map.get(adapters, :output_fun, &console_output/1)
    safe_apply(run_session, [session, capability, channel, input, output])
  end

  defp normalize_session_outcome(%{evaluations: evaluations, status: "closed"})
       when is_integer(evaluations) and evaluations in 0..64 do
    {:ok, %{"evaluations" => evaluations, "status" => "closed"}}
  end

  defp normalize_session_outcome(_), do: {:error, :invalid_session_outcome}

  defp console_input do
    case IO.gets("target iex> ") do
      nil -> :eof
      line -> line
    end
  end

  defp console_output({:output, output}) when is_binary(output), do: IO.puts(output)

  defp console_output({:error, reason}) when is_atom(reason),
    do: IO.puts(:stderr, "target IEx error: #{reason}")

  defp console_output(_), do: {:error, :invalid_output}

  defp cleanup_target(callbacks, target), do: safe_callback(callbacks.cleanup, [target])

  defp attach_cleanup(result, key, :ok),
    do:
      Map.update(result, "cleanup", %{Atom.to_string(key) => "complete"}, fn cleanup ->
        Map.put(cleanup, Atom.to_string(key), "complete")
      end)

  defp attach_cleanup(result, key, _),
    do:
      Map.update(result, "cleanup", %{Atom.to_string(key) => "unconfirmed"}, fn cleanup ->
        Map.put(cleanup, Atom.to_string(key), "unconfirmed")
      end)

  defp finalize_cleanup(%{"status" => "succeeded", "cleanup" => cleanup} = result) do
    if Enum.any?(cleanup, fn {_scope, state} -> state != "complete" end) do
      result
      |> Map.put("status", "failed")
      |> Map.put("exit_code", 1)
      |> Map.put("error", "IEx session completed but cleanup could not be confirmed")
    else
      result
    end
  end

  defp finalize_cleanup(result), do: result

  defp progress(result, updates) do
    Map.update(result, "plan", updates, &Map.merge(&1, updates))
  end

  defp transport(%{"os" => "ios"}, port) do
    %{"kind" => "ios_simulator_loopback", "host_ip" => "127.0.0.1", "host_port" => port}
  end

  defp transport(%{"os" => "android", "device" => serial}, port) do
    %{
      "kind" => "android_adb_reverse",
      "host_bind_ip" => "127.0.0.1",
      "device_connect_ip" => "127.0.0.1",
      "host_port" => port,
      "device_port" => port,
      "adb_serial" => serial
    }
  end

  defp valid_callbacks(%{stage: stage, launch: launch, cleanup: cleanup})
       when is_function(stage, 3) and is_function(launch, 1) and is_function(cleanup, 1),
       do: :ok

  defp valid_callbacks(_), do: {:error, :invalid_target_adapter}

  defp safe_callback(function, args) do
    case safe_apply(function, args) do
      :ok -> :ok
      _ -> {:error, :adapter_failed}
    end
  end

  defp safe_apply(function, args) when is_function(function), do: apply(function, args)
  defp safe_apply(_, _), do: {:error, :adapter_failed}

  defp iex_target_callbacks(target) do
    case StatusTargetAdapter.callbacks(target, operation: :iex) do
      %{stage: _stage, launch: _launch, cleanup: _cleanup} = callbacks -> {:ok, callbacks}
      {:error, _reason} = error -> error
    end
  end

  @doc false
  def ensure_bundle_path(build_path, bundle_id)
      when is_binary(build_path) and is_binary(bundle_id) do
    build_path = Path.expand(build_path)

    with true <- Regex.match?(@sha256, bundle_id),
         {:ok, %File.Stat{type: :directory}} <- File.lstat(build_path),
         :ok <- ensure_private_child_directory(build_path, "desktop_devex"),
         devex_path <- Path.join(build_path, "desktop_devex"),
         :ok <- ensure_private_child_directory(devex_path, "iex") do
      {:ok, Path.join([devex_path, "iex", bundle_id])}
    else
      _ -> {:error, :unsafe_iex_bundle_parent}
    end
  rescue
    _ -> {:error, :unsafe_iex_bundle_parent}
  catch
    _, _ -> {:error, :unsafe_iex_bundle_parent}
  end

  def ensure_bundle_path(_, _), do: {:error, :unsafe_iex_bundle_parent}

  defp bundle_path(plan),
    do: ensure_bundle_path(Mix.Project.build_path(), plan.bundle_id)

  defp ensure_private_child_directory(parent, name) do
    path = Path.join(parent, name)

    case File.lstat(path) do
      {:ok, %File.Stat{type: :directory} = stat} ->
        secure_directory(path, stat)

      {:error, :enoent} ->
        with :ok <- File.mkdir(path),
             {:ok, %File.Stat{type: :directory} = stat} <- File.lstat(path) do
          secure_directory(path, stat)
        else
          _ -> {:error, :unsafe_iex_bundle_parent}
        end

      _ ->
        {:error, :unsafe_iex_bundle_parent}
    end
  rescue
    _ -> {:error, :unsafe_iex_bundle_parent}
  catch
    _, _ -> {:error, :unsafe_iex_bundle_parent}
  end

  defp secure_directory(path, original) do
    with :ok <- File.chmod(path, 0o700),
         {:ok, %File.Stat{type: :directory} = current} <- File.lstat(path),
         true <- same_directory?(original, current) do
      :ok
    else
      _ -> {:error, :unsafe_iex_bundle_parent}
    end
  end

  defp same_directory?(left, right),
    do:
      {left.major_device, left.minor_device, left.inode} ==
        {right.major_device, right.minor_device, right.inode}

  defp valid_options(options, positional, invalid) do
    duplicates =
      Keyword.keys(options) |> Enum.frequencies() |> Enum.any?(fn {_key, count} -> count > 1 end)

    if positional == [] and invalid == [] and not duplicates do
      :ok
    else
      {:error, :invalid_iex_options}
    end
  end

  defp valid_host(%{app: app, project_file: project_file, config: config})
       when is_atom(app) and is_binary(project_file) do
    config = normalize_config(config)

    if Path.expand(project_file) != @library_project_file and valid_app?(app) and
         valid_config?(config) do
      {:ok, app, config}
    else
      {:error, :host_project_required}
    end
  end

  defp valid_host(_), do: {:error, :host_project_required}

  defp valid_config?(config) when is_map(config) do
    case Map.keys(config) |> Enum.map(&to_string/1) |> Enum.sort() do
      ~w(app_build_id app_id target_arch) ->
        valid_app_id?(field(config, :app_id)) and valid_arch?(field(config, :target_arch)) and
          valid_build_id?(field(config, :app_build_id))

      ["targets"] ->
        valid_target_config?(field(config, :targets))

      _ ->
        false
    end
  rescue
    _ -> false
  end

  defp valid_config?(_), do: false

  defp selected_target(options, config) do
    os = Keyword.get(options, :os)
    device = Keyword.get(options, :device)
    app_id = Keyword.get(options, :app_id)
    arch = Keyword.get(options, :target_arch)
    {configured_app_id, build_id} = configured_target(config, arch)

    target = %{
      "os" => os,
      "device" => device,
      "app_id" => app_id,
      "target_arch" => arch,
      "app_build_id" => build_id,
      "elixir_version" => System.version(),
      "erts_version" => List.to_string(:erlang.system_info(:version)),
      "otp_release" => System.otp_release()
    }

    if app_id == configured_app_id and valid_build_id?(build_id) and
         valid_os_device?(os, device) and valid_os_arch?(os, arch) do
      {:ok, target}
    else
      {:error, :target_does_not_match_host_configuration}
    end
  end

  defp valid_app?(app), do: Regex.match?(~r/\A[a-z][a-z0-9_]{0,63}\z/, Atom.to_string(app))

  defp valid_app_id?(id) when is_binary(id),
    do: Regex.match?(~r/\A[A-Za-z0-9-]+(?:\.[A-Za-z0-9-]+)+\z/, id)

  defp valid_app_id?(_), do: false
  defp valid_arch?(arch), do: arch in @target_arches
  defp valid_build_id?(id), do: is_binary(id) and Regex.match?(~r/\A[0-9a-f]{64}\z/, id)

  defp valid_target_config?(targets) when is_map(targets) and map_size(targets) in 1..5 do
    Enum.all?(targets, fn {arch, identity} ->
      valid_arch?(arch) and is_map(identity) and
        Map.keys(identity) |> Enum.map(&to_string/1) |> Enum.sort() ==
          ~w(app_build_id app_id) and
        valid_app_id?(field(identity, :app_id)) and
        valid_build_id?(field(identity, :app_build_id))
    end)
  end

  defp valid_target_config?(_), do: false

  defp configured_target(config, arch) do
    case {field(config, :target_arch), field(config, :app_build_id), field(config, :app_id)} do
      {^arch, build_id, app_id} -> {app_id, build_id}
      _ -> configured_target_identity(field(config, :targets), arch)
    end
  end

  defp configured_target_identity(targets, arch) when is_map(targets) do
    case Map.get(targets, arch) do
      identity when is_map(identity) ->
        {field(identity, :app_id), field(identity, :app_build_id)}

      _ ->
        {nil, nil}
    end
  end

  defp configured_target_identity(_, _), do: {nil, nil}

  defp field(config, key), do: Map.get(config, key) || Map.get(config, Atom.to_string(key))
  defp normalize_config(config) when is_list(config), do: Map.new(config)
  defp normalize_config(config) when is_map(config), do: config
  defp normalize_config(_), do: nil

  defp valid_os_device?("ios", device),
    do:
      is_binary(device) and
        Regex.match?(
          ~r/\A[0-9A-Fa-f]{8}-[0-9A-Fa-f]{4}-[0-9A-Fa-f]{4}-[0-9A-Fa-f]{4}-[0-9A-Fa-f]{12}\z/,
          device
        )

  defp valid_os_device?("android", device),
    do: is_binary(device) and Regex.match?(~r/\A[A-Za-z0-9][A-Za-z0-9._:-]{0,127}\z/, device)

  defp valid_os_device?(_, _), do: false
  defp valid_os_arch?("ios", "ios-simulator-" <> _ = arch), do: arch in @target_arches
  defp valid_os_arch?("android", "android-" <> _ = arch), do: arch in @target_arches
  defp valid_os_arch?(_, _), do: false

  defp current_host do
    app = Mix.Project.config()[:app]

    %{
      app: app,
      project_file: Mix.Project.project_file(),
      config: if(is_atom(app), do: Application.get_env(app, :desktop_devex_iex))
    }
  rescue
    _ -> %{}
  end

  defp safe_reason(:host_project_required),
    do: "host project needs a valid :desktop_devex_iex configuration"

  defp safe_reason(:target_does_not_match_host_configuration),
    do: "target app ID or architecture does not match the host configuration"

  defp safe_reason(_), do: "invalid IEx options"

  defp result(status, exit_code, error, plan) do
    unknown_state = if status == "blocked", do: "not_started", else: "unknown"
    cleanup_state = if status == "blocked", do: "not_started", else: "not_confirmed"

    %{
      "schema_version" => 1,
      "operation" => "dev.iex",
      "status" => status,
      "exit_code" => exit_code,
      "target" => if(is_map(plan), do: Map.get(plan, :target, :null), else: :null),
      "app_restart_required" => true,
      "privilege_model" => "arbitrary Elixir runs with full target BEAM privileges",
      "target_build_id_is_independently_attested" => false,
      "plan" => %{
        "support_bundle" => unknown_state,
        "credentials" => unknown_state,
        "host_listener" => unknown_state,
        "target_access" => unknown_state,
        "code_execution" => unknown_state,
        "app_restart" => unknown_state
      },
      "cleanup" => %{
        "target_files" => cleanup_state,
        "credentials" => cleanup_state,
        "host_listener" => cleanup_state
      },
      "error" => error
    }
  end
end
