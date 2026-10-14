defmodule DesktopSetup.Devex.AndroidBaseline do
  @moduledoc """
  Runs a bounded Android baseline against one explicitly selected ADB target.

  The workflow only installs an absent package and removes it when this run
  installed it successfully. Device-side commands always name the selected
  serial with `adb -s SERIAL`.
  """

  alias DesktopSetup.Devex.{CommandRunner, Observation}

  @device_id ~r/\A[A-Za-z0-9][A-Za-z0-9._:-]{0,127}\z/
  @package ~r/\A[A-Za-z0-9_]+(?:\.[A-Za-z0-9_]+)+\z/
  @activity ~r/\A[A-Za-z_$][A-Za-z0-9_.$]*\z/
  @label ~r/\A[A-Za-z0-9][A-Za-z0-9 ._-]{0,99}\z/
  @response ~r/\A[0-9]{1,8}\z/
  @revision ~r/\A(?:[A-Fa-f0-9]{7,40}|uncommitted)\z/
  @events ~w(
    beam_listener_ready beam_start_returned endpoint_url_received webview_bound
    webview_load_requested bridge_connection_accepted liveview_channel_joined
    liveview_reconnect_timeout liveview_reconnect_script_error
    http_endpoint_ready http_endpoint_readiness_timeout long_background_http_ready
    foreground_reinit short_background_reconnect long_background_webview_recreate
    runtime_config_loaded runtime_config_rejected webview_recovery_navigation_retry
    webview_recovery_navigation_timeout webview_recovery_failed
  )
  @runtime_config_keys ~w(
    defaults normal_schedulers dirty_cpu_schedulers normal_busywait dirty_cpu_busywait
  )
  @command_timeout 30
  @app_cleanup_budget_ms 30_000
  @cleanup_command_timeout 10
  @hierarchy_cleanup_budget_ms 5_000
  @ui_timeout_ms 20_000
  @poll_interval_ms 250
  @max_lines 100_000
  @max_bytes 262_144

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
          build_mode: :string,
          source_revision: :string,
          samples: :integer,
          order: :string,
          output_dir: :string,
          ready_label: :string,
          action_label: :string,
          response_before: :string,
          response_after: :string,
          state_semantics: :string,
          timeout_seconds: :integer,
          plan: :boolean
        ]
      )

    with :ok <- validate_options(args, options, positional, invalid),
         "android" <- Keyword.fetch!(options, :os),
         {:ok, device} <- device_id(Keyword.fetch!(options, :device)),
         {:ok, app_id} <- package_id(Keyword.fetch!(options, :app_id)),
         {:ok, artifact} <- artifact_path(Keyword.fetch!(options, :artifact), cwd),
         {:ok, output_dir} <- output_path(Keyword.fetch!(options, :output_dir), cwd),
         {:ok, build_mode} <- enum_option(options, :build_mode, ~w(debug release)),
         {:ok, source_revision} <- source_revision(options),
         {:ok, sample_count} <- sample_count(options),
         {:ok, :initial_then_relaunch} <- enum_option(options, :order, ["initial-then-relaunch"]),
         {:ok, ready_label} <- label_option(options, :ready_label),
         {:ok, action_label} <- label_option(options, :action_label),
         {:ok, response_before} <- response_option(options, :response_before),
         {:ok, response_after} <- response_option(options, :response_after),
         :ok <- distinct_response_labels(response_before, response_after),
         {:ok, state_semantics} <-
           enum_option(options, :state_semantics, ~w(reset_on_launch not_measured)),
         {:ok, timeout_seconds} <- timeout_seconds(options),
         {:ok, executables} <- executables(executable_lookup) do
      {:ok,
       %{
         operation: :baseline,
         os: :android,
         device: device,
         app_id: app_id,
         artifact: artifact,
         output_dir: output_dir,
         build_mode: build_mode,
         source_revision: source_revision,
         sample_count: sample_count,
         order: :initial_then_relaunch,
         ready_label: ready_label,
         action_label: action_label,
         response_before: response_before,
         response_after: response_after,
         state_semantics: state_semantics,
         timeout_seconds: timeout_seconds,
         plan_only: Keyword.get(options, :plan, false),
         cwd: Path.expand(cwd),
         executables: executables
       }}
    else
      {:error, _message} = error -> error
      _ -> {:error, "desktop.baseline requires --os android and every documented explicit input."}
    end
  end

  def plan(_, _, _), do: {:error, "Expected explicit Android baseline options."}

  def planned_result(%{operation: :baseline, os: :android} = plan) do
    now = now()

    result(
      plan,
      "planned",
      0,
      now,
      now,
      0,
      [],
      missing_samples(plan),
      empty_memory(),
      empty_logs(),
      %{},
      nil,
      %{
        "launch_to_visible" => "not_run",
        "liveview_event_round_trip" => "not_run",
        "app_rss" => "not_run",
        "webkit_attributed_rss" => "not_run",
        "unknown_process_rss" => "not_run",
        "static_logs" => "not_run"
      }
    )
  end

  def run(plan, runner \\ &default_runner/4)

  def run(%{operation: :baseline, os: :android} = plan, runner) when is_function(runner, 4) do
    run_with_cleanup_clock(plan, runner, &monotonic_ms/0)
  end

  def run(_, _), do: {:error, "Expected a validated Android baseline plan and command runner."}

  @doc false
  def run_with_cleanup_clock(%{operation: :baseline, os: :android} = plan, runner, cleanup_clock)
      when is_function(runner, 4) and is_function(cleanup_clock, 0) do
    started_at = DateTime.utc_now()
    started_mono = System.monotonic_time(:millisecond)

    case File.mkdir(plan.output_dir) do
      :ok ->
        Process.delete(:android_baseline_owned)
        Process.delete(:android_baseline_launched)

        {status, error, steps, samples, memory, logs, log_ref, environment, owned?, launched?} =
          execute(plan, runner, started_mono)

        cleanup_steps =
          if owned?,
            do: cleanup_owned_app(plan, runner, started_mono, launched?, cleanup_clock),
            else: []

        cleanup_failed? = Enum.any?(cleanup_steps, &(&1["status"] != "succeeded"))

        {status, error} =
          if cleanup_failed? do
            {"failed", append_error(error, "Run-owned app cleanup did not complete safely.")}
          else
            {status, error}
          end

        finished_at = DateTime.utc_now()
        duration_ms = max(System.monotonic_time(:millisecond) - started_mono, 0)
        steps = steps ++ cleanup_steps

        verification = verification(status, samples, memory, logs)

        result =
          result(
            plan,
            status,
            if(status == "succeeded", do: 0, else: 1),
            DateTime.to_iso8601(started_at),
            DateTime.to_iso8601(finished_at),
            duration_ms,
            steps,
            samples,
            memory,
            logs,
            environment,
            log_ref,
            verification
          )
          |> Map.put("error", error)
          |> Observation.attach(
            artifact_refs: [%{"path" => plan.artifact}],
            verification_evidence: observation_evidence(verification)
          )

        write_result(plan.output_dir, result)
        Process.delete(:android_baseline_owned)
        Process.delete(:android_baseline_launched)
        result

      {:error, :eexist} ->
        error_result(plan, "Output directory already exists; it was left untouched.")

      {:error, reason} ->
        error_result(plan, "Output directory cannot be created safely (#{inspect(reason)}).")
    end
  rescue
    _ -> error_result(plan, "The Android baseline could not complete safely.")
  end

  def run_with_cleanup_clock(_, _, _),
    do: {:error, "Expected a validated Android baseline plan, command runner, and cleanup clock."}

  def parse_hierarchy(xml) when is_binary(xml) do
    nodes =
      Regex.scan(~r/<node\b[^>]*>/, xml)
      |> Enum.map(fn [tag] ->
        attrs =
          Regex.scan(~r/([A-Za-z][A-Za-z0-9_-]*)="([^"]*)"/, tag, capture: :all_but_first)
          |> Map.new(fn [key, value] -> {key, unescape_xml(value)} end)

        %{
          "text" => attrs["text"] || "",
          "content_desc" => attrs["content-desc"] || "",
          "clickable" => attrs["clickable"] == "true",
          "bounds" => attrs["bounds"]
        }
      end)

    {:ok, nodes}
  rescue
    _ -> {:error, :invalid_hierarchy}
  end

  def parse_hierarchy(_), do: {:error, :invalid_hierarchy}

  def sanitize_lifecycle_logs(output, expected_pid)
      when is_binary(output) and is_integer(expected_pid) and expected_pid > 0 do
    output
    |> String.split(~r/\R/)
    |> Enum.flat_map(fn line ->
      case Regex.run(
             ~r/^(\d{4}-\d{2}-\d{2}\s+\d{2}:\d{2}:\d{2}\.\d{3})\s+(\d+)\s+\d+\s+[VDIWEF]\s+BridgeLifecycle:\s+event=([a-z0-9_]+)(?:\s+config_keys=([a-z0-9_,]+))?/,
             line,
             capture: :all_but_first
           ) do
        [timestamp, pid, event] ->
          if safe_pid(pid) == expected_pid and event in @events do
            [%{"timestamp" => timestamp, "pid" => expected_pid, "event" => event}]
          else
            []
          end

        [timestamp, pid, "runtime_config_loaded", raw_keys] ->
          keys = String.split(raw_keys, ",")

          if safe_pid(pid) == expected_pid and keys != [] and
               Enum.all?(keys, &(&1 in @runtime_config_keys)) and
               length(Enum.uniq(keys)) == length(keys) do
            [
              %{
                "timestamp" => timestamp,
                "pid" => expected_pid,
                "event" => "runtime_config_loaded",
                "config_keys" => keys
              }
            ]
          else
            []
          end

        [timestamp, pid, event, ""] ->
          if safe_pid(pid) == expected_pid and event in @events do
            [%{"timestamp" => timestamp, "pid" => expected_pid, "event" => event}]
          else
            []
          end

        _ ->
          []
      end
    end)
  end

  def sanitize_lifecycle_logs(_, _), do: []

  defp execute(plan, runner, started_mono) do
    Process.put(:android_baseline_owned, false)
    Process.put(:android_baseline_launched, false)

    empty =
      {"failed", "Android baseline preflight failed.", [], missing_samples(plan), empty_memory(),
       empty_logs(), nil, %{}, false, false}

    case preflight(plan, runner, started_mono) do
      {:blocked, error, steps} ->
        put_elem(empty, 1, error) |> put_elem(0, "blocked") |> put_elem(2, steps)

      {:failed, error, steps} ->
        put_elem(empty, 1, error) |> put_elem(2, steps)

      {:ok, context, steps} ->
        case install(plan, runner, started_mono, steps) do
          {:error, status, error, steps} ->
            {status, error, steps, missing_samples(plan), empty_memory(), empty_logs(), nil,
             context.environment, false, false}

          {:ok, install_step} ->
            run_samples(plan, runner, started_mono, context, steps ++ [install_step])
        end
    end
  rescue
    _ ->
      {"failed", "Android baseline stopped after an internal error.", [], missing_samples(plan),
       empty_memory(), empty_logs(), nil, %{}, Process.get(:android_baseline_owned, false),
       Process.get(:android_baseline_launched, false)}
  end

  defp preflight(plan, runner, started_mono) do
    package_command = cmd(plan.executables.aapt, ["dump", "badging", plan.artifact], plan.cwd)
    inventory_command = cmd(plan.executables.adb, ["devices", "-l"], plan.cwd)

    with {:ok, badging, package_step} <-
           expect_call(
             runner,
             plan,
             started_mono,
             "artifact_identity",
             package_command,
             "Could not inspect APK identity."
           ),
         {:ok, identity} <- badging_identity(badging),
         :ok <- package_matches(identity, plan, package_step),
         {:ok, inventory, inventory_step} <-
           expect_call(
             runner,
             plan,
             started_mono,
             "adb_target_inventory",
             inventory_command,
             "Could not query ADB target inventory."
           ),
         :ok <- selected_device(inventory, plan.device, inventory_step),
         {:ok, install_state, install_check_step} <- check_installed(plan, runner, started_mono),
         :ok <- require_absent(install_state, install_check_step),
         {:ok, artifact_hash} <- file_hash(plan.artifact) do
      {:ok,
       %{
         activity: identity.activity,
         artifact_hash: artifact_hash,
         environment: %{
           "artifact_sha256" => artifact_hash,
           "adb_path" => plan.executables.adb,
           "aapt_path" => plan.executables.aapt,
           "target_serial" => plan.device
         }
       }, [package_step, inventory_step, install_check_step]}
    else
      {:blocked, message, steps} ->
        {:blocked, message, steps}

      {:error, :installed, step} ->
        {:blocked, "The exact package is already installed; refusing to replace or remove it.",
         [step]}

      {:error, :target_missing, step} ->
        {:blocked, "The explicit ADB target was not found; no other target was selected.", [step]}

      {:error, :target_ambiguous, step} ->
        {:blocked, "The explicit ADB serial appears more than once; no target was selected.",
         [step]}

      {:error, :target_unavailable, step} ->
        {:blocked, "The explicit ADB target is not in the device state.", [step]}

      {:error, :unknown_install_state, step} ->
        {:blocked, "Could not establish whether the exact package is installed.", [step]}

      {:error, error, steps} when is_list(steps) ->
        {:failed, error, steps}

      {:error, error} ->
        {:failed, error, []}
    end
  end

  defp expect_call(runner, plan, started_mono, name, command, message) do
    case call(runner, plan, started_mono, name, command) do
      {:ok, output, step} -> {:ok, output, step}
      {_status, step} -> {:error, message, [step]}
    end
  end

  defp package_matches(%{package: package}, plan, _step) when package == plan.app_id, do: :ok

  defp package_matches(_identity, _plan, step) do
    {:blocked, "The APK package does not match --app-id; no device change was made.", [step]}
  end

  defp require_absent(:absent, _step), do: :ok
  defp require_absent(:installed, step), do: {:error, :installed, step}

  defp check_installed(plan, runner, started_mono) do
    command = adb_cmd(plan, ["shell", "pm", "list", "packages", plan.app_id])

    case call(runner, plan, started_mono, "target_package_preflight", command) do
      {:ok, output, step} ->
        lines =
          output |> String.split(~r/\R/) |> Enum.map(&String.trim/1) |> Enum.reject(&(&1 == ""))

        cond do
          lines == [] ->
            {:ok, :absent, step}

          lines == ["package:" <> plan.app_id] ->
            {:ok, :installed, Map.put(step, "observed_state", "installed")}

          true ->
            {:error, :unknown_install_state, step}
        end

      {:failed, step} ->
        {:error, :unknown_install_state, step}

      {:timeout, step} ->
        {:error, :unknown_install_state, step}

      {:unsupported, step} ->
        {:error, :unknown_install_state, step}
    end
  end

  defp install(plan, runner, started_mono, steps) do
    # adb install without -r refuses an existing package if it appeared after preflight.
    command = adb_cmd(plan, ["install", plan.artifact])

    case call(runner, plan, started_mono, "install_without_replace", command) do
      {:ok, _output, step} ->
        Process.put(:android_baseline_owned, true)
        {:ok, step}

      {:failed, step} ->
        {:error, "failed", "APK installation failed; no replacement or cleanup was attempted.",
         steps ++ [step]}

      {:timeout, step} ->
        {:error, "failed",
         "APK install timed out with unknown outcome; no app was terminated or removed.",
         steps ++ [step]}

      {:unknown_outcome, step} ->
        {:error, "failed",
         "APK install output was truncated, so its outcome is unknown; no app was terminated or removed.",
         steps ++ [step]}

      {:unsupported, step} ->
        {:error, "failed", "ADB install command is unavailable.", steps ++ [step]}
    end
  end

  defp run_samples(plan, runner, started_mono, context, steps) do
    samples = missing_samples(plan)
    loop_samples(plan, runner, started_mono, context, steps, samples, 1, false)
  end

  defp loop_samples(plan, runner, started_mono, context, steps, samples, index, launched?)
       when index > plan.sample_count do
    {steps, samples, launched?, logs, log_ref} =
      collect_logs(plan, runner, started_mono, steps, samples, launched?)

    memory = summarize_memory(samples)
    status = if complete_samples?(samples), do: "succeeded", else: "failed"

    error =
      if status == "succeeded", do: nil, else: "One or more Android UI samples did not complete."

    {status, error, steps, samples, memory, logs, log_ref, context.environment, true, launched?}
  end

  defp loop_samples(plan, runner, started_mono, context, steps, samples, index, launched?) do
    launch_kind = if index == 1, do: "initial_after_install", else: "relaunch_same_install"
    sample = Map.put(Enum.at(samples, index - 1), "launch_kind", launch_kind)

    {steps, sample, launched?} =
      if index == 1 do
        launch_sample(plan, runner, started_mono, context.activity, steps, sample, launched?)
      else
        relaunch_sample(plan, runner, started_mono, context.activity, steps, sample, launched?)
      end

    {steps, sample} =
      if sample["launch_to_visible"]["status"] == "success" do
        event_sample(plan, runner, started_mono, steps, sample)
      else
        {steps, sample}
      end

    {steps, sample} = measure_rss(plan, runner, started_mono, steps, sample)
    samples = List.replace_at(samples, index - 1, sample)

    if sample["launch_to_visible"]["status"] == "success" and
         sample["liveview_event_round_trip"]["status"] == "success" do
      loop_samples(plan, runner, started_mono, context, steps, samples, index + 1, launched?)
    else
      {steps, samples, launched?, logs, log_ref} =
        collect_logs(plan, runner, started_mono, steps, samples, launched?)

      memory = summarize_memory(samples)

      {"failed", "Android UI did not produce the configured ready and response labels.", steps,
       samples, memory, logs, log_ref, context.environment, true, launched?}
    end
  end

  defp launch_sample(plan, runner, started_mono, activity, steps, sample, _launched?) do
    started = monotonic_ms()
    component = plan.app_id <> "/" <> activity
    # Once a run-owned package is asked to start, force-stop is safe even if the
    # start command times out before its result reaches the host.
    Process.put(:android_baseline_launched, true)

    case call(
           runner,
           plan,
           started_mono,
           "launch_#{sample["sample_index"]}",
           adb_cmd(plan, ["shell", "am", "start", "-W", "-n", component])
         ) do
      {:ok, output, step} ->
        steps = steps ++ [step]

        if Regex.match?(~r/\bStatus:\s*ok\b/, output) and
             not Regex.match?(~r/\b(?:Error|Exception):/i, output) do
          Process.put(:android_baseline_launched, true)

          case wait_for_label(plan, runner, started_mono, plan.ready_label, nil) do
            {:ok, nodes, visible_at, dump_steps} ->
              metric = %{"status" => "success", "duration_ms" => max(visible_at - started, 0)}
              sample = Map.put(sample, "launch_to_visible", metric)
              before_visible? = visible_label?(nodes, plan.response_before)
              state_behavior = state_behavior(plan, sample["sample_index"], before_visible?)
              sample = Map.put(sample, "state_behavior", state_behavior)
              {steps ++ dump_steps, sample, true}

            {:error, error, dump_steps} ->
              sample = Map.put(sample, "launch_to_visible", not_run_metric())
              {steps ++ dump_steps, Map.put(sample, "failure", error), true}
          end
        else
          {steps,
           Map.put(sample, "failure", "Activity manager did not confirm a successful launch."),
           true}
        end

      {_kind, step} ->
        {steps ++ [step], Map.put(sample, "failure", "Launch command failed."), true}
    end
  end

  defp relaunch_sample(plan, runner, started_mono, activity, steps, sample, launched?) do
    case call(
           runner,
           plan,
           started_mono,
           "force_stop_#{sample["sample_index"]}",
           adb_cmd(plan, ["shell", "am", "force-stop", plan.app_id])
         ) do
      {:ok, _output, stop_step} ->
        launch_sample(
          plan,
          runner,
          started_mono,
          activity,
          steps ++ [stop_step],
          sample,
          launched?
        )

      {_kind, step} ->
        {steps ++ [step], Map.put(sample, "failure", "Could not relaunch the run-owned app."),
         launched?}
    end
  end

  defp event_sample(plan, runner, started_mono, steps, sample) do
    case current_hierarchy(plan, runner, started_mono) do
      {:ok, nodes, hierarchy_steps} ->
        cond do
          not visible_label?(nodes, plan.response_before) ->
            {steps ++ hierarchy_steps,
             Map.put(sample, "failure", "The configured response-before label was not visible.")}

          visible_label?(nodes, plan.response_after) ->
            {steps ++ hierarchy_steps,
             Map.put(
               sample,
               "failure",
               "The configured response-after label was already visible before the action tap."
             )}

          true ->
            case action_point(nodes, plan.action_label) do
              {:ok, {x, y}} ->
                started = monotonic_ms()

                tap_command =
                  adb_cmd(plan, [
                    "shell",
                    "input",
                    "tap",
                    Integer.to_string(x),
                    Integer.to_string(y)
                  ])

                case call(
                       runner,
                       plan,
                       started_mono,
                       "tap_action_#{sample["sample_index"]}",
                       tap_command
                     ) do
                  {:ok, _output, tap_step} ->
                    case wait_for_label(plan, runner, started_mono, plan.response_after, nil) do
                      {:ok, _after_nodes, visible_at, dump_steps} ->
                        metric = %{
                          "status" => "success",
                          "duration_ms" => max(visible_at - started, 0)
                        }

                        {steps ++ hierarchy_steps ++ [tap_step] ++ dump_steps,
                         sample
                         |> Map.put("liveview_event_round_trip", metric)
                         |> Map.put(
                           "state_behavior",
                           state_behavior(plan, sample["sample_index"], true)
                         )}

                      {:error, error, dump_steps} ->
                        {steps ++ hierarchy_steps ++ [tap_step] ++ dump_steps,
                         sample
                         |> Map.put("failure", error)
                         |> Map.put("liveview_event_round_trip", not_run_metric())}
                    end

                  {_kind, tap_step} ->
                    {steps ++ hierarchy_steps ++ [tap_step],
                     Map.put(sample, "failure", "The configured action tap failed.")}
                end

              {:error, _reason} ->
                {steps ++ hierarchy_steps,
                 Map.put(sample, "failure", "The configured accessible action was not found.")}
            end
        end

      {:error, error, hierarchy_steps} ->
        {steps ++ hierarchy_steps, Map.put(sample, "failure", error)}
    end
  end

  defp wait_for_label(plan, runner, started_mono, label, deadline) do
    deadline = deadline || monotonic_ms() + min(@ui_timeout_ms, remaining_ms(plan, started_mono))
    wait_for_label_loop(plan, runner, started_mono, label, deadline, [])
  end

  defp wait_for_label_loop(plan, runner, started_mono, label, deadline, steps) do
    case hierarchy(plan, runner, started_mono) do
      {:ok, nodes, hierarchy_steps} ->
        steps = steps ++ List.wrap(hierarchy_steps)

        if visible_label?(nodes, label) do
          {:ok, nodes, monotonic_ms(), steps}
        else
          if monotonic_ms() >= deadline do
            {:error, "Timed out waiting for the configured visible accessibility label.", steps}
          else
            Process.sleep(@poll_interval_ms)
            wait_for_label_loop(plan, runner, started_mono, label, deadline, steps)
          end
        end

      {:failed, hierarchy_steps} ->
        steps = steps ++ List.wrap(hierarchy_steps)

        if monotonic_ms() >= deadline do
          {:error, "Could not retrieve the selected app's UI hierarchy.", steps}
        else
          Process.sleep(@poll_interval_ms)
          wait_for_label_loop(plan, runner, started_mono, label, deadline, steps)
        end
    end
  end

  defp current_hierarchy(plan, runner, started_mono) do
    deadline = monotonic_ms() + min(@ui_timeout_ms, remaining_ms(plan, started_mono))
    current_hierarchy_loop(plan, runner, started_mono, deadline, [])
  end

  defp current_hierarchy_loop(plan, runner, started_mono, deadline, steps) do
    case hierarchy(plan, runner, started_mono) do
      {:ok, nodes, hierarchy_steps} ->
        {:ok, nodes, steps ++ List.wrap(hierarchy_steps)}

      {:failed, hierarchy_steps} ->
        steps = steps ++ List.wrap(hierarchy_steps)

        if monotonic_ms() >= deadline do
          {:error, "Could not retrieve the current UI hierarchy.", steps}
        else
          Process.sleep(@poll_interval_ms)
          current_hierarchy_loop(plan, runner, started_mono, deadline, steps)
        end
    end
  end

  defp hierarchy(plan, runner, started_mono) do
    path =
      "/sdcard/desktop-baseline-#{Base.encode16(:crypto.strong_rand_bytes(6), case: :lower)}.xml"

    dump = adb_cmd(plan, ["shell", "uiautomator", "dump", "--compressed", path])
    cat = adb_cmd(plan, ["shell", "cat", path])
    remove = adb_cmd(plan, ["shell", "rm", "-f", path])

    case call(runner, plan, started_mono, "ui_hierarchy_dump", dump) do
      {:ok, _output, dump_step} ->
        cat_result = call(runner, plan, started_mono, "ui_hierarchy_read", cat)

        cleanup_result =
          hierarchy_cleanup_call(
            runner,
            plan,
            started_mono,
            remove
          )

        case {cat_result, cleanup_result} do
          {{:ok, xml, cat_step}, {:ok, _removed, remove_step}} ->
            case parse_hierarchy(xml) do
              {:ok, nodes} ->
                {:ok, nodes, [dump_step, cat_step, remove_step]}

              _ ->
                {:failed,
                 merge_steps(
                   "ui_hierarchy",
                   [dump_step, cat_step, remove_step],
                   "Invalid UI hierarchy XML."
                 )}
            end

          {{:ok, _xml, cat_step}, {_kind, remove_step}} ->
            {:failed,
             merge_steps(
               "ui_hierarchy",
               [dump_step, cat_step, remove_step],
               "Could not remove the temporary UI hierarchy file."
             )}

          {{_kind, cat_step}, {:ok, _removed, remove_step}} ->
            {:failed,
             merge_steps(
               "ui_hierarchy",
               [dump_step, cat_step, remove_step],
               "Could not read the temporary UI hierarchy file."
             )}

          {{_cat_kind, cat_step}, {_remove_kind, remove_step}} ->
            {:failed,
             merge_steps(
               "ui_hierarchy",
               [dump_step, cat_step, remove_step],
               "UI hierarchy retrieval and cleanup failed."
             )}
        end

      {_kind, step} ->
        cleanup_result =
          hierarchy_cleanup_call(
            runner,
            plan,
            started_mono,
            remove
          )

        case cleanup_result do
          {:ok, _output, remove_step} -> {:failed, [step, remove_step]}
          {_cleanup_kind, remove_step} -> {:failed, [step, remove_step]}
        end
    end
  end

  defp measure_rss(plan, runner, started_mono, steps, sample) do
    process_command = adb_cmd(plan, ["shell", "ps", "-A", "-o", "PID,NAME"])

    case call(
           runner,
           plan,
           started_mono,
           "app_process_lookup_#{sample["sample_index"]}",
           process_command
         ) do
      {:ok, processes, ps_step} ->
        case exact_process_pid(processes, plan.app_id) do
          {:ok, pid} ->
            status_command = adb_cmd(plan, ["shell", "cat", "/proc/#{pid}/status"])

            case call(
                   runner,
                   plan,
                   started_mono,
                   "app_rss_#{sample["sample_index"]}",
                   status_command
                 ) do
              {:ok, status, rss_step} ->
                case vmrss_bytes(status) do
                  {:ok, rss_bytes} ->
                    {steps ++ [ps_step, rss_step],
                     sample
                     |> Map.put("app_pid", pid)
                     |> Map.put("app_rss_bytes", rss_bytes)
                     |> Map.put("app_rss_status", "success")}

                  _ ->
                    {steps ++ [ps_step, rss_step], Map.put(sample, "app_rss_status", "not_run")}
                end

              {_kind, rss_step} ->
                {steps ++ [ps_step, rss_step], Map.put(sample, "app_rss_status", "not_run")}
            end

          _ ->
            {steps ++ [ps_step], Map.put(sample, "app_rss_status", "not_run")}
        end

      {_kind, ps_step} ->
        {steps ++ [ps_step], Map.put(sample, "app_rss_status", "not_run")}
    end
  end

  defp collect_logs(plan, runner, started_mono, steps, samples, launched?) do
    pid = samples |> Enum.reverse() |> Enum.find_value(& &1["app_pid"])

    if launched? and is_integer(pid) do
      command =
        adb_cmd(plan, [
          "logcat",
          "-d",
          "-v",
          "year",
          "--pid",
          Integer.to_string(pid),
          "-t",
          "1000"
        ])

      case call(runner, plan, started_mono, "static_bridge_logs", command, 25) do
        {:ok, output, step} ->
          events = sanitize_lifecycle_logs(output, pid)
          path = Path.join(plan.output_dir, "bridge-lifecycle.json")

          content =
            :json.encode(%{
              "schema_version" => 1,
              "source" => "android.logcat",
              "events" => events
            })
            |> IO.iodata_to_binary()
            |> Kernel.<>("\n")

          :ok = File.write(path, content, [:binary, :exclusive])
          digest = :crypto.hash(:sha256, content) |> Base.encode16(case: :lower)

          ref = %{
            "path" => path,
            "source" => "android.logcat",
            "sha256" => digest,
            "hash_algorithm" => "sha256"
          }

          logs = %{"status" => "success", "events" => length(events), "path" => path}
          {steps ++ [step], samples, launched?, logs, ref}

        {_kind, step} ->
          {steps ++ [step], samples, launched?, empty_logs(), nil}
      end
    else
      {steps, samples, launched?, empty_logs(), nil}
    end
  end

  defp cleanup_owned_app(plan, runner, started_mono, launched?, cleanup_clock) do
    cleanup_deadline = cleanup_clock.() + @app_cleanup_budget_ms

    stop_steps =
      if launched? or Process.get(:android_baseline_launched, false) do
        case cleanup_call(
               runner,
               plan,
               started_mono,
               "cleanup_force_stop_run_owned_app",
               adb_cmd(plan, ["shell", "am", "force-stop", plan.app_id]),
               cleanup_deadline,
               cleanup_clock
             ) do
          {:ok, _output, step} -> [step]
          {_kind, step} -> [step]
        end
      else
        []
      end

    uninstall_steps =
      case cleanup_call(
             runner,
             plan,
             started_mono,
             "cleanup_uninstall_run_owned_app",
             adb_cmd(plan, ["uninstall", plan.app_id]),
             cleanup_deadline,
             cleanup_clock
           ) do
        {:ok, _output, step} -> [step]
        {_kind, step} -> [step]
      end

    stop_steps ++ uninstall_steps
  end

  defp call(
         runner,
         plan,
         started_mono,
         name,
         command,
         requested_timeout \\ @command_timeout,
         enforce_deadline? \\ true
       ) do
    deadline =
      if enforce_deadline?,
        do: started_mono + plan.timeout_seconds * 1000,
        else: monotonic_ms() + requested_timeout * 1000

    call_until(runner, plan, name, command, requested_timeout, deadline)
  end

  defp call_until(
         runner,
         _plan,
         name,
         command,
         requested_timeout,
         deadline,
         deadline_clock \\ &monotonic_ms/0
       ) do
    remaining = deadline - deadline_clock.()

    if remaining < 1_000 do
      step =
        synthetic_step(
          name,
          command,
          requested_timeout,
          "timed_out",
          "The command deadline was reached or less than one second remained."
        )

      {:timeout, step}
    else
      timeout = min(requested_timeout, div(remaining, 1_000))

      step_started = monotonic_ms()
      started_at = now()

      outcome =
        try do
          runner.(command, timeout, @max_lines, @max_bytes)
        rescue
          _ -> {:error, :runner_failed}
        catch
          _, _ -> {:error, :runner_failed}
        end

      {kind, code, output, error} =
        case outcome do
          {:ok, 0, output, %{"truncated" => true}} when is_binary(output) ->
            {:unknown_outcome, 1, "", "command output exceeded its capture limit"}

          {:ok, 0, output, _summary} when is_binary(output) ->
            {:ok, 0, output, nil}

          {:ok, 0, output} when is_binary(output) ->
            {:ok, 0, output, nil}

          {:ok, code, _output, _summary} when is_integer(code) ->
            {:failed, code, "", "command failed"}

          {:ok, code, _output} when is_integer(code) ->
            {:failed, code, "", "command failed"}

          {:error, :timeout, _output, _summary} ->
            {:timeout, 1, "", "command timed out"}

          {:error, :timeout} ->
            {:timeout, 1, "", "command timed out"}

          {:error, :unsupported} ->
            {:unsupported, 1, "", "command is unavailable"}

          _ ->
            {:failed, 1, "", "command runner failed"}
        end

      step = %{
        "name" => name,
        "command" => [command.executable | command.args],
        "started_at" => started_at,
        "finished_at" => now(),
        "duration_ms" => max(monotonic_ms() - step_started, 0),
        "timeout_seconds" => timeout,
        "status" =>
          case kind do
            :ok -> "succeeded"
            :timeout -> "timed_out"
            :unsupported -> "unsupported"
            :unknown_outcome -> "unknown_outcome"
            _ -> "failed"
          end,
        "exit_code" => code,
        "error" => error
      }

      case kind do
        :ok -> {:ok, output, step}
        :failed -> {:failed, step}
        :unknown_outcome -> {:unknown_outcome, step}
        :timeout -> {:timeout, step}
        :unsupported -> {:unsupported, step}
      end
    end
  end

  defp hierarchy_cleanup_call(runner, plan, started_mono, command) do
    deadline =
      started_mono + plan.timeout_seconds * 1000 + @hierarchy_cleanup_budget_ms

    call_until(
      runner,
      plan,
      "ui_hierarchy_cleanup",
      command,
      div(@hierarchy_cleanup_budget_ms + 999, 1000),
      deadline
    )
  end

  defp cleanup_call(
         runner,
         plan,
         _started_mono,
         name,
         command,
         cleanup_deadline,
         cleanup_clock
       ) do
    remaining = cleanup_deadline - cleanup_clock.()

    if remaining <= 0 do
      {:timeout,
       synthetic_step(
         name,
         command,
         @cleanup_command_timeout,
         "timed_out",
         "The bounded app cleanup budget was exhausted."
       )}
    else
      timeout = min(@cleanup_command_timeout, max(div(remaining + 999, 1000), 1))
      call_until(runner, plan, name, command, timeout, cleanup_deadline, cleanup_clock)
    end
  end

  defp selected_device(output, device, step) do
    matches =
      output
      |> String.split(~r/\R/)
      |> Enum.map(&String.split/1)
      |> Enum.filter(fn
        [serial, _state | _] -> serial == device
        _ -> false
      end)

    case matches do
      [[_serial, "device" | _]] ->
        :ok

      [[_serial, "device" | _], [_same_serial, "device" | _] | _] ->
        {:error, :target_ambiguous, step}

      [[_serial, state | _]] ->
        {:error, :target_unavailable, Map.put(step, "observed_state", state)}

      [] ->
        {:error, :target_missing, step}

      _ ->
        {:error, :target_ambiguous, step}
    end
  end

  defp badging_identity(output) do
    package = Regex.run(~r/^package: name='([^']+)'/m, output, capture: :all_but_first)

    activity =
      Regex.run(~r/^launchable-activity: name='([^']+)'/m, output, capture: :all_but_first)

    case {package, activity} do
      {[package], [activity]} ->
        activity = normalize_activity(package, activity)

        if Regex.match?(@package, package) and Regex.match?(@activity, activity) and
             String.starts_with?(activity, package <> ".") do
          {:ok, %{package: package, activity: activity}}
        else
          {:error, "Could not verify APK package and launcher activity from aapt output."}
        end

      _ ->
        {:error, "Could not verify APK package and launcher activity from aapt output."}
    end
  end

  defp normalize_activity(package, "." <> rest), do: package <> "." <> rest
  defp normalize_activity(_package, activity), do: activity

  defp visible_label?(nodes, label), do: Enum.any?(nodes, &(label_value(&1) == label))

  defp action_point(nodes, label) do
    case Enum.find(nodes, &(&1["clickable"] and label_value(&1) == label)) do
      nil -> {:error, :action_missing}
      node -> parse_bounds(node["bounds"])
    end
  end

  defp label_value(node) do
    cond do
      node["text"] != "" -> node["text"]
      true -> node["content_desc"] || ""
    end
  end

  defp parse_bounds("[" <> rest) do
    case Regex.run(~r/^(\d+),(\d+)\]\[(\d+),(\d+)\]$/, rest, capture: :all_but_first) do
      [x1, y1, x2, y2] ->
        [x1, y1, x2, y2] = Enum.map([x1, y1, x2, y2], &String.to_integer/1)

        if x2 > x1 and y2 > y1,
          do: {:ok, {div(x1 + x2, 2), div(y1 + y2, 2)}},
          else: {:error, :bounds}

      _ ->
        {:error, :bounds}
    end
  end

  defp parse_bounds(_), do: {:error, :bounds}

  defp exact_process_pid(output, package) do
    matches =
      output
      |> String.split(~r/\R/)
      |> Enum.flat_map(fn line ->
        case String.split(String.trim(line), ~r/\s+/, parts: 2) do
          [pid, ^package] ->
            case Integer.parse(pid) do
              {value, ""} when value > 0 -> [value]
              _ -> []
            end

          _ ->
            []
        end
      end)

    case matches do
      [pid] -> {:ok, pid}
      _ -> {:error, :process_missing_or_ambiguous}
    end
  end

  defp vmrss_bytes(output) do
    case Regex.run(~r/^VmRSS:\s+(\d+)\s+kB\s*$/m, output, capture: :all_but_first) do
      [kilobytes] -> {:ok, String.to_integer(kilobytes) * 1024}
      _ -> {:error, :rss_unavailable}
    end
  end

  defp summarize_memory(samples) do
    captured = Enum.filter(samples, &is_integer(&1["app_rss_bytes"]))
    last = List.last(captured)

    %{
      "app" => %{
        "status" => if(captured == [], do: "not_run", else: "success"),
        "pid" => if(last, do: last["app_pid"], else: nil),
        "rss_bytes" => if(last, do: last["app_rss_bytes"], else: nil),
        "sample_count" => length(captured),
        "scope" =>
          "Primary app process only (ps NAME equals package); excludes package:service processes and WebView renderer."
      },
      "webkit_attributed" => %{"status" => "not_run", "rss_bytes" => nil},
      "unknown_processes" => %{"status" => "not_run", "rss_bytes" => nil},
      "accounting_note" => "RSS categories are independent; no process RSS values are summed."
    }
  end

  defp verification(status, samples, memory, logs) do
    sample_status =
      cond do
        Enum.all?(
          samples,
          &(&1["launch_to_visible"]["status"] == "not_run" and
                &1["liveview_event_round_trip"]["status"] == "not_run")
        ) ->
          "not_run"

        status == "succeeded" and complete_samples?(samples) ->
          "success"

        true ->
          "failure"
      end

    %{
      "launch_to_visible" => sample_status,
      "liveview_event_round_trip" => sample_status,
      "app_rss" => memory["app"]["status"],
      "webkit_attributed_rss" => "not_run",
      "unknown_process_rss" => "not_run",
      "static_logs" => logs["status"],
      "app_install_ownership" => if(status == "succeeded", do: "success", else: "not_run")
    }
  end

  defp observation_evidence(verification) do
    Enum.map(verification, fn {name, status} ->
      layer =
        case name do
          "launch_to_visible" -> "native_launch_readiness"
          "liveview_event_round_trip" -> "liveview_event"
          "app_rss" -> "native_memory"
          "webkit_attributed_rss" -> "webkit_memory"
          "unknown_process_rss" -> "unattributed_memory"
          "static_logs" -> "native_logs"
          _ -> "native_app"
        end

      %{"name" => name, "layer" => layer, "status" => status, "ref" => nil}
    end)
  end

  defp complete_samples?(samples) do
    samples != [] and
      Enum.all?(samples, fn sample ->
        sample["launch_to_visible"]["status"] == "success" and
          sample["liveview_event_round_trip"]["status"] == "success"
      end)
  end

  defp state_behavior(%{state_semantics: :reset_on_launch}, 1, true), do: "initial_value"
  defp state_behavior(%{state_semantics: :reset_on_launch}, _index, true), do: "reset_on_launch"
  defp state_behavior(%{state_semantics: :not_measured}, _index, _visible), do: "not_measured"
  defp state_behavior(_plan, _index, _visible), do: "not_run"

  defp result(
         plan,
         status,
         exit_code,
         started_at,
         finished_at,
         duration_ms,
         steps,
         samples,
         memory,
         logs,
         environment,
         log_ref,
         verification
       ) do
    %{
      "schema_version" => 1,
      "operation" => "baseline",
      "target" => %{"os" => "android", "device" => plan.device},
      "started_at" => started_at,
      "finished_at" => finished_at,
      "duration_ms" => duration_ms,
      "status" => status,
      "exit_code" => exit_code,
      "artifact_ref" => %{"path" => plan.artifact},
      "log_ref" => log_ref,
      "steps" => steps,
      "baseline" => %{
        "configuration" => %{
          "build_mode" => Atom.to_string(plan.build_mode),
          "build_mode_source" => "declared_by_operator; not inferred from the APK binary",
          "source_revision" => plan.source_revision,
          "sample_count" => plan.sample_count,
          "trial_order" => "initial-then-relaunch",
          "measurement_contract_sha256" => contract_hash(plan),
          "command_budgets_ms" => %{
            "measurement_deadline" => plan.timeout_seconds * 1_000,
            "ui_hierarchy_file_removal_grace_after_measurement" => @hierarchy_cleanup_budget_ms,
            "run_owned_app_cleanup_total" => @app_cleanup_budget_ms,
            "run_owned_app_cleanup_command_max" => @cleanup_command_timeout * 1_000
          },
          "state_semantics" => Atom.to_string(plan.state_semantics),
          "metric_contract" =>
            "launch_to_visible and liveview_event_round_trip are independent timings.",
          "ui_readiness_contract" =>
            "Exact ready label exists in the selected app accessibility hierarchy.",
          "memory_accounting" => memory["accounting_note"]
        },
        "samples" => samples,
        "environment_fingerprint" => environment,
        "memory_rss" => memory,
        "static_logs" => logs,
        "verification" => verification,
        "ownership" => %{
          "retained_by_tool" => false,
          "app_id" => plan.app_id,
          "device" => plan.device,
          "note" => "The app is removed only after this run successfully installed it."
        }
      },
      "error" => nil
    }
  end

  defp missing_samples(plan) do
    Enum.map(1..plan.sample_count, fn index ->
      %{
        "sample_index" => index,
        "launch_kind" =>
          if(index == 1, do: "initial_after_install", else: "relaunch_same_install"),
        "launch_to_visible" => not_run_metric(),
        "liveview_event_round_trip" => not_run_metric(),
        "state_behavior" => "not_run"
      }
    end)
  end

  defp not_run_metric, do: %{"status" => "not_run", "duration_ms" => nil}

  defp empty_memory do
    %{
      "app" => %{
        "status" => "not_run",
        "pid" => nil,
        "rss_bytes" => nil,
        "sample_count" => 0,
        "scope" =>
          "Primary app process only (ps NAME equals package); excludes package:service processes and WebView renderer."
      },
      "webkit_attributed" => %{"status" => "not_run", "rss_bytes" => nil},
      "unknown_processes" => %{"status" => "not_run", "rss_bytes" => nil},
      "accounting_note" => "RSS categories are independent; no process RSS values are summed."
    }
  end

  defp empty_logs, do: %{"status" => "not_run", "events" => 0, "path" => nil}

  defp merge_steps(name, steps, error) do
    Enum.map(steps, &Map.put(&1, "group", name))
    |> case do
      [] -> []
      [first | rest] -> [Map.put(first, "error", error) | rest]
    end
  end

  defp synthetic_step(name, command, timeout, status, error) do
    %{
      "name" => name,
      "command" => [command.executable | command.args],
      "started_at" => now(),
      "finished_at" => now(),
      "duration_ms" => 0,
      "timeout_seconds" => timeout,
      "status" => status,
      "exit_code" => 1,
      "error" => error
    }
  end

  defp adb_cmd(plan, args), do: cmd(plan.executables.adb, ["-s", plan.device | args], plan.cwd)
  defp cmd(executable, args, cwd), do: %{executable: executable, args: args, cwd: cwd}

  defp default_runner(command, timeout, max_lines, max_bytes),
    do: CommandRunner.run_capture_bounded(command, timeout, max_lines, max_bytes)

  defp file_hash(path) do
    case File.read(path) do
      {:ok, contents} -> {:ok, :crypto.hash(:sha256, contents) |> Base.encode16(case: :lower)}
      _ -> {:error, "Could not hash the APK artifact."}
    end
  end

  defp write_result(output_dir, result) do
    encoded = :json.encode(result) |> IO.iodata_to_binary()
    File.write!(Path.join(output_dir, "baseline.json"), encoded <> "\n", [:binary, :exclusive])
  end

  defp error_result(plan, message) do
    now = now()

    %{
      "schema_version" => 1,
      "operation" => "baseline",
      "target" => %{"os" => "android", "device" => plan.device},
      "started_at" => now,
      "finished_at" => now,
      "duration_ms" => 0,
      "status" => "failed",
      "exit_code" => 2,
      "artifact_ref" => nil,
      "log_ref" => nil,
      "steps" => [],
      "baseline" => %{},
      "error" => message
    }
    |> Observation.attach()
  end

  defp validate_options(args, options, positional, invalid) do
    known = [
      :os,
      :device,
      :artifact,
      :app_id,
      :build_mode,
      :source_revision,
      :samples,
      :order,
      :output_dir,
      :ready_label,
      :action_label,
      :response_before,
      :response_after,
      :state_semantics,
      :timeout_seconds
    ]

    required = [
      :os,
      :device,
      :artifact,
      :app_id,
      :build_mode,
      :source_revision,
      :samples,
      :order,
      :output_dir,
      :ready_label,
      :action_label,
      :response_before,
      :response_after,
      :state_semantics
    ]

    cond do
      invalid != [] ->
        {:error, "Unsupported desktop.baseline option."}

      positional != [] ->
        {:error, "desktop.baseline does not accept positional arguments."}

      Enum.any?(known, &duplicate_option?(args, &1)) ->
        {:error, "Specify each desktop.baseline option at most once."}

      Enum.any?(required, &(not Keyword.has_key?(options, &1))) ->
        {:error, "desktop.baseline requires all measurement inputs explicitly."}

      true ->
        :ok
    end
  end

  defp duplicate_option?(args, option) do
    flag = "--" <> String.replace(Atom.to_string(option), "_", "-")
    Enum.count(args, &(&1 == flag or String.starts_with?(&1, flag <> "="))) > 1
  end

  defp device_id(value),
    do:
      if(Regex.match?(@device_id, value),
        do: {:ok, value},
        else: {:error, "--device must be one explicit ADB serial."}
      )

  defp package_id(value),
    do:
      if(Regex.match?(@package, value),
        do: {:ok, value},
        else: {:error, "Android --app-id must be a dotted package name."}
      )

  defp artifact_path(value, cwd) do
    path = Path.expand(value, cwd)

    with {:ok, stat} <- File.lstat(path),
         true <- String.ends_with?(path, ".apk") and stat.type == :regular and stat.size > 0 do
      {:ok, path}
    else
      _ -> {:error, "--artifact must be a non-empty regular APK file, not a symlink."}
    end
  end

  defp output_path(value, cwd) do
    path = Path.expand(value, cwd)

    cond do
      Path.dirname(path) == path ->
        {:error, "--output-dir must name a new child directory."}

      not File.dir?(Path.dirname(path)) ->
        {:error, "The --output-dir parent directory must already exist."}

      File.exists?(path) ->
        {:error, "The --output-dir path already exists."}

      true ->
        {:ok, path}
    end
  end

  defp enum_option(options, key, allowed) do
    value = Keyword.fetch!(options, key)

    if value in allowed,
      do: {:ok, String.to_atom(String.replace(value, "-", "_"))},
      else:
        {:error,
         "--#{String.replace(Atom.to_string(key), "_", "-")} must be one of #{Enum.join(allowed, ", ")}."}
  end

  defp source_revision(options) do
    value = Keyword.fetch!(options, :source_revision)

    if Regex.match?(@revision, value),
      do: {:ok, value},
      else: {:error, "--source-revision must be a short/full commit hash or uncommitted."}
  end

  defp sample_count(options) do
    case Keyword.fetch!(options, :samples) do
      count when is_integer(count) and count in 2..20 -> {:ok, count}
      _ -> {:error, "--samples must be between 2 and 20."}
    end
  end

  defp label_option(options, key) do
    value = Keyword.fetch!(options, key)

    if Regex.match?(@label, value),
      do: {:ok, value},
      else:
        {:error, "--#{String.replace(Atom.to_string(key), "_", "-")} has unsupported characters."}
  end

  defp response_option(options, key) do
    value = Keyword.fetch!(options, key)

    if Regex.match?(@response, value),
      do: {:ok, value},
      else:
        {:error,
         "--#{String.replace(Atom.to_string(key), "_", "-")} must be a numeric visible label."}
  end

  defp distinct_response_labels(response_before, response_after)
       when response_before != response_after,
       do: :ok

  defp distinct_response_labels(_response_before, _response_after),
    do: {:error, "--response-before and --response-after must be different visible labels."}

  defp timeout_seconds(options) do
    case Keyword.get(options, :timeout_seconds, 420) do
      timeout when is_integer(timeout) and timeout in 30..1800 -> {:ok, timeout}
      _ -> {:error, "--timeout-seconds must be between 30 and 1800."}
    end
  end

  defp executables(lookup) do
    adb = lookup.("adb") || adb_from_sdk()
    aapt = lookup.("aapt") || aapt_from_sdk()

    if is_binary(adb) and is_binary(aapt),
      do: {:ok, %{adb: adb, aapt: aapt}},
      else: {:error, "Android baseline requires local adb and aapt executables."}
  end

  defp adb_from_sdk do
    sdk_roots()
    |> Enum.map(&Path.join([&1, "platform-tools", "adb"]))
    |> Enum.find(&File.regular?/1)
  end

  defp aapt_from_sdk do
    sdk_roots()
    |> Enum.find_value(fn root ->
      root
      |> Path.join("build-tools")
      |> safe_ls()
      |> Enum.filter(&Regex.match?(~r/^\d+(?:\.\d+){1,2}$/, &1))
      |> Enum.sort_by(&version_key/1, :desc)
      |> Enum.find_value(fn version ->
        path = Path.join([root, "build-tools", version, "aapt"])
        if File.regular?(path), do: path
      end)
    end)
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

  defp safe_ls(path) do
    case File.ls(path) do
      {:ok, entries} -> entries
      _ -> []
    end
  end

  defp version_key(version), do: version |> String.split(".") |> Enum.map(&String.to_integer/1)

  defp remaining_ms(plan, started_mono),
    do: plan.timeout_seconds * 1000 - (monotonic_ms() - started_mono)

  defp monotonic_ms, do: System.monotonic_time(:millisecond)
  defp now, do: DateTime.utc_now() |> DateTime.to_iso8601()

  defp safe_pid(pid) do
    case Integer.parse(pid) do
      {value, ""} -> value
      _ -> nil
    end
  end

  defp unescape_xml(value),
    do:
      value
      |> String.replace("&quot;", "\"")
      |> String.replace("&apos;", "'")
      |> String.replace("&lt;", "<")
      |> String.replace("&gt;", ">")
      |> String.replace("&amp;", "&")

  defp contract_hash(plan) do
    %{
      sample_count: plan.sample_count,
      trial_order: "initial-then-relaunch",
      ready_label: plan.ready_label,
      action_label: plan.action_label,
      response_before: plan.response_before,
      response_after: plan.response_after,
      state_semantics: Atom.to_string(plan.state_semantics)
    }
    |> :erlang.term_to_binary([:deterministic])
    |> then(&:crypto.hash(:sha256, &1))
    |> Base.encode16(case: :lower)
  end

  defp append_error(nil, message), do: message
  defp append_error(error, message), do: error <> " " <> message
end
