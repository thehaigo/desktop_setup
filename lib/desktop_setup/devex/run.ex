defmodule DesktopSetup.Devex.Run do
  @moduledoc """
  Installs an explicitly selected native artifact and optionally launches it.

  Planning is local and read-only. Execution verifies the application identity
  embedded in the artifact and verifies the selected target before install.
  Physical iOS installation is intentionally unsupported.
  """

  alias DesktopSetup.Devex.{CommandRunner, NativeArtifact}

  @default_timeout_seconds 60
  @max_timeout_seconds 3600
  @android_serial ~r/\A[A-Za-z0-9][A-Za-z0-9._:-]{0,127}\z/
  @ios_simulator_udid ~r/\A[0-9A-Fa-f]{8}-[0-9A-Fa-f]{4}-[0-9A-Fa-f]{4}-[0-9A-Fa-f]{4}-[0-9A-Fa-f]{12}\z/
  @android_package ~r/\A[A-Za-z0-9_]+(?:\.[A-Za-z0-9_]+)+\z/
  @android_activity ~r/\A(?:\.[A-Za-z_$][A-Za-z0-9_.$]*|[A-Za-z_$][A-Za-z0-9_.$]*)\z/
  @bundle_id ~r/\A[A-Za-z0-9-]+(?:\.[A-Za-z0-9-]+)+\z/

  def plan(args, cwd \\ File.cwd!(), executable_lookup \\ &System.find_executable/1)

  def plan(args, cwd, executable_lookup)
      when is_list(args) and is_binary(cwd) and is_function(executable_lookup, 1) do
    {options, positional, invalid} =
      OptionParser.parse(args,
        strict: [
          os: :string,
          device: :string,
          artifact: :string,
          app_id: :string,
          timeout_seconds: :integer,
          plan: :boolean,
          install_only: :boolean,
          install_staging_mode: :string
        ]
      )

    with :ok <- validate_options(args, options, positional, invalid),
         {:ok, os} <- selected_os(options),
         {:ok, device} <- selected_device(os, options),
         {:ok, app_id} <- selected_app_id(os, options),
         {:ok, artifact} <- selected_artifact(os, options, Path.expand(cwd)),
         {:ok, artifact_identity} <- artifact_identity(os, artifact),
         {:ok, staging_mode} <- selected_staging_mode(os, options),
         {:ok, artifact_mode_identity} <- artifact_mode_identity(artifact, staging_mode),
         {:ok, timeout_seconds} <- timeout_seconds(options),
         {:ok, commands} <-
           commands(os, device, app_id, artifact, Path.expand(cwd), executable_lookup) do
      {:ok,
       %{
         operation: :run,
         os: os,
         device: device,
         app_id: app_id,
         artifact: artifact,
         artifact_identity: artifact_identity,
         timeout_seconds: timeout_seconds,
         plan_only: Keyword.get(options, :plan, false),
         install_only: Keyword.get(options, :install_only, false),
         staging_mode: staging_mode,
         artifact_mode_identity: artifact_mode_identity,
         preflight: commands.preflight,
         operations:
           if(Keyword.get(options, :install_only, false),
             do: Enum.take_while(commands.operations, &(&1.name == "install")),
             else: commands.operations
           )
       }}
    end
  end

  def plan(_, _, _),
    do: {:error, "Expected --os ios|android, --device ID, --artifact PATH, and --app-id ID."}

  def planned_result(%{operation: :run} = plan) do
    now = DateTime.utc_now() |> DateTime.to_iso8601()

    %{
      "schema_version" => 1,
      "operation" => "run",
      "target" => target(plan),
      "started_at" => now,
      "finished_at" => now,
      "duration_ms" => 0,
      "timeout_seconds" => plan.timeout_seconds,
      "status" => "planned",
      "exit_code" => 0,
      "artifact_ref" => planned_artifact_ref(plan),
      "install_only" => plan.install_only,
      "install_staging_mode" => staging_mode_name(plan.staging_mode),
      "log_ref" => :null,
      "commands" => all_commands(plan),
      "steps" => []
    }
  end

  def run(plan, runner \\ &CommandRunner.run/2, capture_runner \\ &CommandRunner.run_capture/2)

  def run(%{operation: :run} = plan, runner, capture_runner)
      when is_function(runner, 2) and is_function(capture_runner, 2),
      do:
        run(plan, runner, capture_runner, fn source, identity ->
          NativeArtifact.stage_ios(
            source,
            identity,
            plan.staging_mode,
            plan.artifact_mode_identity
          )
        end)

  @doc false
  def run(%{operation: :run} = plan, runner, capture_runner, stage_ios_fun)
      when is_function(runner, 2) and is_function(capture_runner, 2) and
             is_function(stage_ios_fun, 2) do
    started_at = DateTime.utc_now()
    started_mono = System.monotonic_time(:millisecond)

    {execution_plan, stage, status, exit_code, error, steps} =
      case prepare_execution(plan, stage_ios_fun) do
        {:ok, execution_plan, stage} ->
          {status, exit_code, error, steps} =
            execute(execution_plan, plan, stage, runner, capture_runner)

          {status, exit_code, error, steps, cleanup} =
            finish_stage(stage, status, exit_code, error, steps)

          {Map.put(execution_plan, :stage_cleanup, cleanup), stage, status, exit_code, error,
           steps}

        {:error, failure_step} ->
          cleanup =
            case failure_step["stage_cleanup"] do
              "removed" -> :removed
              "unverified" -> :unverified
              "failed" -> :failed
              _ -> :not_created
            end

          execution_plan =
            plan
            |> Map.put(:stage_cleanup, cleanup)
            |> Map.put(:stage_root, failure_step["stage_root"])

          {execution_plan, nil, "failed", 1, failure_step["error"], [failure_step]}
      end

    %{
      "schema_version" => 1,
      "operation" => "run",
      "target" => target(plan),
      "started_at" => DateTime.to_iso8601(started_at),
      "finished_at" => DateTime.utc_now() |> DateTime.to_iso8601(),
      "duration_ms" => max(System.monotonic_time(:millisecond) - started_mono, 0),
      "timeout_seconds" => plan.timeout_seconds,
      "status" => status,
      "exit_code" => exit_code,
      "artifact_ref" => run_artifact_ref(plan, stage, execution_plan, steps),
      "install_only" => plan.install_only,
      "install_staging_mode" => staging_mode_name(plan.staging_mode),
      "log_ref" => :null,
      "commands" => all_commands(execution_plan),
      "steps" => steps,
      "error" => error || :null
    }
  end

  defp execute(execution_plan, selected_plan, stage, runner, capture_runner) do
    case run_preflight(
           execution_plan.preflight,
           execution_plan,
           capture_runner,
           execution_plan.timeout_seconds,
           []
         ) do
      {:ok, preflight_steps} ->
        case verify_install_artifact(selected_plan, stage) do
          :ok ->
            integrity_steps =
              if stage, do: [local_step("artifact_integrity", "succeeded", 0, nil)], else: []

            case run_operations(
                   execution_plan.operations,
                   runner,
                   execution_plan.timeout_seconds,
                   preflight_steps ++ integrity_steps,
                   selected_plan,
                   stage
                 ) do
              {:ok, operation_steps} ->
                {"succeeded", 0, nil, operation_steps}

              {:error, failed_step, operation_steps} ->
                {failed_step["status"], failed_step["exit_code"], failed_step["error"],
                 operation_steps}
            end

          {:error, reason} ->
            error = artifact_integrity_error(reason)
            step = local_step("artifact_integrity", "failed", 1, error)
            {"failed", 1, error, preflight_steps ++ [step]}
        end

      {:error, failed_step, preflight_steps} ->
        {failed_step["status"], failed_step["exit_code"], failed_step["error"], preflight_steps}
    end
  end

  defp prepare_execution(%{os: :ios} = plan, stage_ios_fun) do
    case stage_ios_fun.(plan.artifact, plan.artifact_identity) do
      {:ok, stage} ->
        execution_plan =
          plan
          |> Map.put(:artifact, stage.path)
          |> Map.put(:selected_artifact, plan.artifact)
          |> rewrite_artifact_commands(plan.artifact, stage.path)

        {:ok, execution_plan, stage}

      {:error, :identity_changed} ->
        {:error,
         local_step(
           "artifact_stage",
           "failed",
           1,
           "The selected iOS artifact changed after planning."
         )}

      {:error, :stage_cleanup_unverified} ->
        failure_step =
          local_step(
            "artifact_stage",
            "failed",
            1,
            "The private iOS artifact staging directory could not be verified and was left untouched."
          )

        {:error, Map.put(failure_step, "stage_cleanup", "unverified")}

      {:error, :stage_cleanup_failed} ->
        failure_step =
          local_step(
            "artifact_stage",
            "failed",
            1,
            "The private iOS artifact staging directory could not be removed."
          )

        {:error, Map.put(failure_step, "stage_cleanup", "failed")}

      {:error, {:stage_error, reason, cleanup_status, stage_root}}
      when cleanup_status in [:removed, :unverified, :failed] ->
        failure_step =
          local_step(
            "artifact_stage",
            "failed",
            1,
            stage_failure_message(reason, cleanup_status, stage_root)
          )
          |> Map.put("stage_cleanup", Atom.to_string(cleanup_status))
          |> Map.put("stage_root", stage_root)

        {:error, failure_step}

      _ ->
        {:error,
         local_step(
           "artifact_stage",
           "failed",
           1,
           "The selected iOS artifact could not be staged safely."
         )}
    end
  end

  defp prepare_execution(plan, _stage_ios_fun), do: {:ok, plan, nil}

  defp stage_failure_message(reason, cleanup_status, stage_root) do
    failure =
      if reason == :identity_changed do
        "The selected iOS artifact changed while it was being staged."
      else
        "The selected iOS artifact could not be staged safely."
      end

    cleanup =
      case cleanup_status do
        :removed ->
          "The temporary staging directory was removed at #{stage_root}."

        :unverified ->
          "The staging directory could not be verified and was left untouched at #{stage_root}."

        :failed ->
          "The staging directory could not be removed at #{stage_root}."
      end

    failure <> " " <> cleanup
  end

  defp rewrite_artifact_commands(plan, source, destination) do
    source_plist = Path.join(source, "Info.plist")
    destination_plist = Path.join(destination, "Info.plist")

    rewrite = fn steps ->
      Enum.map(steps, fn step ->
        update_in(step.command.args, fn args ->
          Enum.map(args, fn
            ^source -> destination
            ^source_plist -> destination_plist
            value -> value
          end)
        end)
      end)
    end

    plan
    |> Map.update!(:preflight, rewrite)
    |> Map.update!(:operations, rewrite)
  end

  defp verify_install_artifact(_plan, nil), do: :ok

  defp verify_install_artifact(plan, stage) do
    cond do
      not NativeArtifact.matches?(plan.artifact, plan.artifact_identity) ->
        {:error, :selected_artifact_changed}

      not NativeArtifact.matches?(stage.path, plan.artifact_identity) ->
        {:error, :staged_artifact_changed}

      plan.staging_mode == :product_compatible and
          not NativeArtifact.matches_product_modes?(plan.artifact, plan.artifact_mode_identity) ->
        {:error, :selected_artifact_modes_changed}

      plan.staging_mode == :product_compatible and
          not NativeArtifact.matches_product_modes?(stage.path, plan.artifact_mode_identity) ->
        {:error, :staged_artifact_modes_changed}

      true ->
        :ok
    end
  end

  defp finish_stage(nil, status, exit_code, error, steps),
    do: {status, exit_code, error, steps, :not_applicable}

  defp finish_stage(stage, status, exit_code, error, steps) do
    case NativeArtifact.remove_stage(stage) do
      :ok ->
        {status, exit_code, error, steps, :removed}

      {:error, :stage_cleanup_unverified} ->
        cleanup_error =
          "The private iOS artifact staging directory could not be verified and was left untouched."

        {"failed", 1, error || cleanup_error, steps, :unverified}

      {:error, _reason} ->
        cleanup_error = "The private iOS artifact staging directory could not be removed."
        {"failed", 1, error || cleanup_error, steps, :failed}
    end
  end

  defp local_step(name, status, exit_code, error) do
    now = DateTime.utc_now() |> DateTime.to_iso8601()

    %{
      "name" => name,
      "command" => [],
      "started_at" => now,
      "finished_at" => now,
      "duration_ms" => 0,
      "timeout_seconds" => 0,
      "status" => status,
      "exit_code" => exit_code,
      "error" => error || :null
    }
  end

  defp artifact_integrity_error(:selected_artifact_changed),
    do: "The selected iOS artifact changed before installation."

  defp artifact_integrity_error(:staged_artifact_changed),
    do: "The staged iOS artifact changed before installation."

  defp artifact_integrity_error(:selected_artifact_modes_changed),
    do: "The selected iOS artifact file modes changed before installation."

  defp artifact_integrity_error(:staged_artifact_modes_changed),
    do: "The staged iOS artifact file modes changed before installation."

  def error_result(message) when is_binary(message) do
    now = DateTime.utc_now() |> DateTime.to_iso8601()

    %{
      "schema_version" => 1,
      "operation" => "run",
      "target" => :null,
      "started_at" => now,
      "finished_at" => now,
      "duration_ms" => 0,
      "timeout_seconds" => :null,
      "status" => "failed",
      "exit_code" => 2,
      "artifact_ref" => :null,
      "log_ref" => :null,
      "commands" => [],
      "steps" => [],
      "error" => message
    }
  end

  defp run_preflight([], _plan, _runner, _timeout, steps), do: {:ok, steps}

  defp run_preflight([step | rest], plan, runner, timeout, steps) do
    started_at = DateTime.utc_now()
    started_mono = System.monotonic_time(:millisecond)
    {result, output} = invoke_capture(runner, step.command, timeout)

    {status, exit_code, error} = command_outcome(result, "#{step.name} command")

    {status, exit_code, error} =
      if status == "succeeded" do
        case validate_preflight(step.name, output, plan) do
          :ok -> {status, exit_code, error}
          {:error, message} -> {"failed", 1, message}
        end
      else
        {status, exit_code, error}
      end

    step_result = step_result(step, timeout, status, exit_code, error, started_at, started_mono)
    steps = steps ++ [step_result]

    if status == "succeeded" do
      run_preflight(rest, plan, runner, timeout, steps)
    else
      {:error, step_result, steps}
    end
  end

  defp run_operations([], _runner, _timeout, steps, _plan, _stage), do: {:ok, steps}

  defp run_operations([step | rest], runner, timeout, steps, plan, stage) do
    started_at = DateTime.utc_now()
    started_mono = System.monotonic_time(:millisecond)

    {status, exit_code, error} =
      command_outcome(invoke(runner, step.command, timeout), "#{step.name} command")

    step_result = step_result(step, timeout, status, exit_code, error, started_at, started_mono)
    steps = steps ++ [step_result]

    case post_install_integrity(step, plan, stage) do
      :not_applicable ->
        if status == "succeeded" do
          run_operations(rest, runner, timeout, steps, plan, stage)
        else
          {:error, step_result, steps}
        end

      {:ok, integrity_step} ->
        steps = steps ++ [integrity_step]

        if status == "succeeded" do
          run_operations(rest, runner, timeout, steps, plan, stage)
        else
          {:error, step_result, steps}
        end

      {:error, _reason, integrity_step} ->
        {:error, integrity_step, steps ++ [integrity_step]}
    end
  end

  defp post_install_integrity(%{name: "install"}, %{os: :ios} = plan, stage)
       when is_map(stage) do
    case verify_install_artifact(plan, stage) do
      :ok ->
        {:ok, local_step("artifact_integrity_after_install", "succeeded", 0, nil)}

      {:error, reason} ->
        error =
          "The iOS artifact changed during installation (#{integrity_reason(reason)}); launch was stopped."

        {:error, reason, local_step("artifact_integrity_after_install", "failed", 1, error)}
    end
  end

  defp post_install_integrity(_step, _plan, _stage), do: :not_applicable

  defp integrity_reason(:selected_artifact_changed), do: "selected artifact content or paths"
  defp integrity_reason(:staged_artifact_changed), do: "staged artifact content or paths"
  defp integrity_reason(:selected_artifact_modes_changed), do: "selected artifact modes"
  defp integrity_reason(:staged_artifact_modes_changed), do: "staged artifact modes"

  defp step_result(step, timeout, status, exit_code, error, started_at, started_mono) do
    %{
      "name" => step.name,
      "command" => command_argv(step.command),
      "started_at" => DateTime.to_iso8601(started_at),
      "finished_at" => DateTime.utc_now() |> DateTime.to_iso8601(),
      "duration_ms" => max(System.monotonic_time(:millisecond) - started_mono, 0),
      "timeout_seconds" => timeout,
      "status" => status,
      "exit_code" => exit_code,
      "error" => error || :null
    }
  end

  defp command_outcome({:ok, 0}, _label), do: {"succeeded", 0, nil}
  defp command_outcome({:ok, 0, output}, _label) when is_binary(output), do: {"succeeded", 0, nil}

  defp command_outcome({:ok, code}, label) when is_integer(code),
    do: {"failed", code, "#{label} failed"}

  defp command_outcome({:ok, code, _output}, label) when is_integer(code),
    do: {"failed", code, "#{label} failed"}

  defp command_outcome({:error, :timeout}, label),
    do: {"timed_out", 124, "#{label} exceeded its timeout"}

  defp command_outcome({:error, :unsupported}, _label),
    do: {"unsupported", 1, "required command is unavailable"}

  defp command_outcome({:error, _reason}, label),
    do: {"failed", 1, "#{label} could not be started"}

  defp command_outcome(_, label), do: {"failed", 1, "#{label} returned an invalid result"}

  defp invoke(runner, command, timeout) do
    runner.(command, timeout)
  rescue
    _ -> {:error, :runner_failed}
  catch
    _, _ -> {:error, :runner_failed}
  end

  defp invoke_capture(runner, command, timeout) do
    case runner.(command, timeout) do
      {:ok, status, output} when is_integer(status) and is_binary(output) ->
        {{:ok, status, output}, output}

      {:ok, status} when is_integer(status) ->
        {{:ok, status}, ""}

      {:error, _reason} = error ->
        {error, ""}

      other ->
        {other, ""}
    end
  rescue
    _ -> {{:error, :runner_failed}, ""}
  catch
    _, _ -> {{:error, :runner_failed}, ""}
  end

  defp validate_preflight("artifact_identity", output, %{os: :ios, app_id: app_id}) do
    if String.trim(output) == app_id do
      :ok
    else
      {:error, "The selected .app bundle identifier does not match --app-id."}
    end
  end

  defp validate_preflight("artifact_identity", output, %{os: :android, app_id: app_id}) do
    with [package_id] <-
           Regex.run(~r/^package:.*?\bname='([^']+)'/m, output, capture: :all_but_first),
         [activity] <-
           Regex.run(~r/^launchable-activity:.*?\bname='([^']+)'/m, output,
             capture: :all_but_first
           ),
         [expected_package, expected_activity] <- String.split(app_id, "/", parts: 2),
         true <- package_id == expected_package,
         true <-
           normalize_activity(expected_package, activity) ==
             normalize_activity(expected_package, expected_activity) do
      :ok
    else
      _ -> {:error, "The selected APK package or launch activity does not match --app-id."}
    end
  end

  defp validate_preflight("device", output, %{os: :android, device: device}) do
    case android_device_state(output, device) do
      {:ok, "device"} ->
        :ok

      {:ok, state} ->
        {:error, "Selected Android device is #{state}; it must be in the device state."}

      {:error, :ambiguous} ->
        {:error, "Selected Android device ID is ambiguous in adb output."}

      {:error, :missing} ->
        {:error, "Selected Android device was not found by adb."}
    end
  end

  defp validate_preflight("device", output, %{os: :ios, device: device}) do
    case ios_simulator_state(output, device) do
      {:ok, "Booted"} ->
        :ok

      {:ok, "Shutdown"} ->
        {:error, "Selected iOS Simulator must already be booted; desktop.run will not boot it."}

      {:ok, state} ->
        {:error, "Selected iOS Simulator is #{state} and cannot be launched."}

      {:error, :ambiguous} ->
        {:error, "Selected iOS Simulator ID is ambiguous in simctl output."}

      {:error, :missing} ->
        {:error,
         "Selected ID is not an available iOS Simulator. Physical iOS installation is unsupported and requires signing and provisioning."}

      {:error, :invalid} ->
        {:error, "Could not parse the iOS Simulator device inventory."}
    end
  end

  defp android_device_state(output, device) do
    matches =
      output
      |> String.split(~r/\R/)
      |> Enum.map(&String.split/1)
      |> Enum.filter(fn
        [serial, _state | _] -> serial == device
        _ -> false
      end)

    case matches do
      [[_serial, state | _]] -> {:ok, state}
      [] -> {:error, :missing}
      _ -> {:error, :ambiguous}
    end
  end

  defp ios_simulator_state(output, device) do
    with decoded when is_map(decoded) <- :json.decode(output),
         devices when is_map(devices) <- Map.get(decoded, "devices") do
      matches =
        devices
        |> Map.values()
        |> List.flatten()
        |> Enum.filter(fn
          %{"udid" => udid} when is_binary(udid) -> String.upcase(udid) == device
          _ -> false
        end)

      case matches do
        [%{"state" => state, "isAvailable" => true}] -> {:ok, state}
        [%{"isAvailable" => false}] -> {:ok, "Unavailable"}
        [] -> {:error, :missing}
        [_single] -> {:error, :invalid}
        _ -> {:error, :ambiguous}
      end
    else
      _ -> {:error, :invalid}
    end
  rescue
    _ -> {:error, :invalid}
  end

  defp validate_options(args, options, positional, invalid) do
    duplicate_options = [
      "--os",
      "--device",
      "--artifact",
      "--app-id",
      "--timeout-seconds",
      "--plan",
      "--install-only",
      "--install-staging-mode"
    ]

    cond do
      invalid != [] ->
        {:error,
         "Unsupported desktop.run option. Use --os ios|android --device ID --artifact PATH --app-id ID [--plan] [--install-only] [--install-staging-mode readonly|product-compatible]."}

      positional != [] ->
        {:error, "desktop.run does not accept positional arguments."}

      Enum.any?(duplicate_options, &duplicate_option?(args, &1)) ->
        {:error, "Specify each desktop.run option at most once."}

      Enum.any?([:os, :device, :artifact, :app_id], &(not Keyword.has_key?(options, &1))) ->
        {:error, "Specify --os, --device, --artifact, and --app-id explicitly."}

      true ->
        :ok
    end
  end

  defp duplicate_option?(args, option) do
    Enum.count(args, fn arg -> arg == option or String.starts_with?(arg, option <> "=") end) > 1
  end

  defp selected_os(options) do
    case Keyword.fetch!(options, :os) do
      "ios" -> {:ok, :ios}
      "android" -> {:ok, :android}
      _ -> {:error, "Unsupported OS. Choose ios or android."}
    end
  end

  defp selected_device(:android, options) do
    device = Keyword.fetch!(options, :device)

    if Regex.match?(@android_serial, device) do
      {:ok, device}
    else
      {:error, "Android --device must be a serial without whitespace or shell punctuation."}
    end
  end

  defp selected_device(:ios, options) do
    device = Keyword.fetch!(options, :device)

    if Regex.match?(@ios_simulator_udid, device) do
      {:ok, String.upcase(device)}
    else
      {:error, "iOS --device must be a Simulator UDID in UUID form."}
    end
  end

  defp selected_app_id(:ios, options) do
    app_id = Keyword.fetch!(options, :app_id)

    if Regex.match?(@bundle_id, app_id) do
      {:ok, app_id}
    else
      {:error, "iOS --app-id must be a bundle identifier such as com.example.app."}
    end
  end

  defp selected_app_id(:android, options) do
    app_id = Keyword.fetch!(options, :app_id)

    case String.split(app_id, "/", parts: 2) do
      [package, activity] ->
        if Regex.match?(@android_package, package) and Regex.match?(@android_activity, activity) do
          {:ok, app_id}
        else
          {:error,
           "Android --app-id must be package/activity, for example com.example.app/.MainActivity."}
        end

      _ ->
        {:error,
         "Android --app-id must be package/activity, for example com.example.app/.MainActivity."}
    end
  end

  defp selected_artifact(os, options, cwd) do
    artifact = options |> Keyword.fetch!(:artifact) |> Path.expand(cwd)

    case {os, Path.extname(artifact), File.lstat(artifact)} do
      {:android, ".apk", {:ok, %{type: :regular, size: size}}} when size > 0 ->
        {:ok, artifact}

      {:android, ".apk", {:ok, _}} ->
        {:error, "Android artifact must be a non-empty regular APK file, not a symlink."}

      {:ios, ".app", {:ok, %{type: :directory}}} ->
        info_plist = Path.join(artifact, "Info.plist")

        case File.lstat(info_plist) do
          {:ok, %{type: :regular}} ->
            {:ok, artifact}

          _ ->
            {:error, "iOS artifact must be an existing .app directory with a regular Info.plist."}
        end

      {_, _, {:error, :enoent}} ->
        {:error, "The explicitly selected artifact does not exist."}

      {:ios, _, _} ->
        {:error, "iOS Simulator run requires an existing .app bundle directory."}

      {:android, _, _} ->
        {:error, "Android run requires an existing .apk file."}
    end
  end

  defp artifact_identity(:ios, artifact), do: NativeArtifact.capture_ios(artifact)
  defp artifact_identity(:android, _artifact), do: {:ok, nil}

  defp timeout_seconds(options) do
    seconds = Keyword.get(options, :timeout_seconds, @default_timeout_seconds)

    if seconds in 1..@max_timeout_seconds do
      {:ok, seconds}
    else
      {:error, "--timeout-seconds must be between 1 and #{@max_timeout_seconds}."}
    end
  end

  defp selected_staging_mode(:android, options) do
    if Keyword.has_key?(options, :install_staging_mode) do
      {:error, "--install-staging-mode applies only to iOS Simulator artifacts."}
    else
      {:ok, :not_applicable}
    end
  end

  defp selected_staging_mode(:ios, options) do
    case Keyword.get(options, :install_staging_mode, "readonly") do
      "readonly" -> {:ok, :read_only}
      "product-compatible" -> {:ok, :product_compatible}
      _ -> {:error, "--install-staging-mode must be readonly or product-compatible."}
    end
  end

  defp artifact_mode_identity(_artifact, :read_only), do: {:ok, nil}
  defp artifact_mode_identity(_artifact, :not_applicable), do: {:ok, nil}

  defp artifact_mode_identity(artifact, :product_compatible),
    do: NativeArtifact.capture_product_modes(artifact)

  defp staging_mode_name(:read_only), do: "readonly"
  defp staging_mode_name(:product_compatible), do: "product-compatible"
  defp staging_mode_name(:not_applicable), do: "not_applicable"

  defp commands(:android, device, app_id, artifact, cwd, executable_lookup) do
    with {:ok, adb} <- find_executable(executable_lookup, "adb"),
         {:ok, aapt} <- find_aapt(executable_lookup),
         {:ok, app_package} <- android_package(app_id),
         {:ok, activity} <- android_activity(app_id),
         {:ok, app_component} <- full_component(app_package, activity) do
      {:ok,
       %{
         preflight: [
           %{
             name: "artifact_identity",
             command: command(aapt, ["dump", "badging", artifact], cwd)
           },
           %{name: "device", command: command(adb, ["devices", "-l"], cwd)}
         ],
         operations: [
           %{
             name: "install",
             command: command(adb, ["-s", device, "install", "-r", artifact], cwd)
           },
           %{
             name: "launch",
             command:
               command(adb, ["-s", device, "shell", "am", "start", "-n", app_component], cwd)
           }
         ]
       }}
    end
  end

  defp commands(:ios, device, app_id, artifact, cwd, executable_lookup) do
    with {:ok, xcrun} <- find_executable(executable_lookup, "xcrun"),
         {:ok, plutil} <- find_executable(executable_lookup, "plutil") do
      {:ok,
       %{
         preflight: [
           %{
             name: "artifact_identity",
             command:
               command(
                 plutil,
                 [
                   "-extract",
                   "CFBundleIdentifier",
                   "raw",
                   "-o",
                   "-",
                   Path.join(artifact, "Info.plist")
                 ],
                 cwd
               )
           },
           %{
             name: "device",
             command: command(xcrun, ["simctl", "list", "devices", "--json"], cwd)
           }
         ],
         operations: [
           %{
             name: "install",
             command: command(xcrun, ["simctl", "install", device, artifact], cwd)
           },
           %{name: "launch", command: command(xcrun, ["simctl", "launch", device, app_id], cwd)}
         ]
       }}
    end
  end

  defp command(executable, args, cwd), do: %{executable: executable, args: args, cwd: cwd}

  defp find_executable(executable_lookup, name) do
    case executable_lookup.(name) do
      executable when is_binary(executable) -> {:ok, executable}
      _ -> {:error, "Required local command is unavailable: #{name}."}
    end
  end

  defp find_aapt(executable_lookup) do
    case executable_lookup.("aapt") do
      executable when is_binary(executable) ->
        {:ok, executable}

      _ ->
        path =
          Enum.find_value(sdk_roots(), fn sdk_root ->
            case aapt_in_sdk(sdk_root) do
              {:ok, path} -> path
              :error -> nil
            end
          end)

        case path do
          path when is_binary(path) ->
            {:ok, path}

          nil ->
            {:error, "Android SDK build-tools aapt was not found. Install Android build-tools."}
        end
    end
  end

  defp sdk_roots do
    [
      System.get_env("ANDROID_SDK_ROOT"),
      System.get_env("ANDROID_HOME"),
      Path.expand("~/Library/Android/sdk"),
      Path.expand("~/Android/Sdk")
    ]
    |> Enum.reject(&is_nil/1)
    |> Enum.map(&Path.expand/1)
    |> Enum.uniq()
  end

  defp aapt_in_sdk(sdk_root) do
    sdk_root
    |> Path.join("build-tools")
    |> safe_ls()
    |> Enum.filter(&Regex.match?(~r/\A\d+(?:\.\d+){1,2}\z/, &1))
    |> Enum.sort_by(&version_key/1, :desc)
    |> Enum.find_value(:error, fn version ->
      path = Path.join([sdk_root, "build-tools", version, "aapt"])
      if File.regular?(path), do: {:ok, path}, else: nil
    end)
  end

  defp safe_ls(path) do
    case File.ls(path) do
      {:ok, entries} -> entries
      _ -> []
    end
  end

  defp version_key(version), do: version |> String.split(".") |> Enum.map(&String.to_integer/1)

  defp android_package(app_id),
    do: app_id |> String.split("/", parts: 2) |> List.first() |> then(&{:ok, &1})

  defp android_activity(app_id),
    do: app_id |> String.split("/", parts: 2) |> List.last() |> then(&{:ok, &1})

  defp full_component(package, activity) do
    activity = normalize_activity(package, activity)

    if String.starts_with?(activity, package <> ".") do
      {:ok, package <> "/" <> activity}
    else
      {:error, "Android activity must belong to the selected --app-id package."}
    end
  end

  defp normalize_activity(package, "." <> rest), do: package <> "." <> rest
  defp normalize_activity(_package, activity), do: activity

  defp target(plan), do: %{"os" => Atom.to_string(plan.os), "device" => plan.device}

  defp planned_artifact_ref(%{os: :ios} = plan) do
    %{
      "path" => plan.artifact,
      "selected_identity" => NativeArtifact.identity_ref(plan.artifact_identity),
      "expected_install_identity" => NativeArtifact.identity_ref(plan.artifact_identity),
      "install_path" => nil,
      "identity_status" => "pinned_at_plan",
      "install_staging_mode" => staging_mode_name(plan.staging_mode)
    }
  end

  defp planned_artifact_ref(plan), do: %{"path" => plan.artifact}

  defp run_artifact_ref(plan, nil, execution_plan, _steps) do
    if plan.os == :ios do
      %{
        "path" => plan.artifact,
        "selected_identity" => NativeArtifact.identity_ref(plan.artifact_identity),
        "install_identity" => nil,
        "staged_identity" => nil,
        "install_path" => nil,
        "identity_status" => "staging_failed",
        "install_staging_mode" => staging_mode_name(plan.staging_mode),
        "install_integrity_status" => "not_checked",
        "stage_root" => Map.get(execution_plan, :stage_root),
        "stage_cleanup" =>
          execution_plan
          |> Map.get(:stage_cleanup, :not_created)
          |> Atom.to_string()
      }
    else
      %{"path" => plan.artifact}
    end
  end

  defp run_artifact_ref(plan, stage, execution_plan, steps) do
    install_attempted? = Enum.any?(steps, &(&1["name"] == "install"))
    integrity_step = Enum.find(steps, &(&1["name"] == "artifact_integrity"))

    install_integrity_step =
      Enum.find(steps, &(&1["name"] == "artifact_integrity_after_install"))

    identity_status =
      case {install_attempted?, integrity_step && integrity_step["status"]} do
        {true, "succeeded"} -> "verified_before_install"
        {_, "failed"} -> "changed_before_install"
        _ -> "not_checked"
      end

    %{
      "path" => plan.artifact,
      "selected_identity" => NativeArtifact.identity_ref(plan.artifact_identity),
      "staged_identity" => NativeArtifact.identity_ref(stage.identity),
      "install_identity" =>
        if(install_attempted?, do: NativeArtifact.identity_ref(stage.identity), else: nil),
      "install_path" => if(install_attempted?, do: stage.path, else: nil),
      "stage_root" => stage.root,
      "install_attempted" => install_attempted?,
      "identity_status" => identity_status,
      "install_staging_mode" => staging_mode_name(plan.staging_mode),
      "install_integrity_status" =>
        case install_integrity_step && install_integrity_step["status"] do
          "succeeded" -> "verified_after_install"
          "failed" -> "changed_during_install"
          _ -> "not_checked"
        end,
      "stage_cleanup" => Atom.to_string(execution_plan.stage_cleanup)
    }
  end

  defp all_commands(plan) do
    (plan.preflight ++ plan.operations)
    |> Enum.map(fn step -> %{"name" => step.name, "argv" => command_argv(step.command)} end)
  end

  defp command_argv(command), do: [command.executable | command.args]
end
