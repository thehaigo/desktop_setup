defmodule DesktopSetup.Devex.Baseline do
  @moduledoc """
  Runs a bounded, explicit iOS Simulator baseline against an existing .app.

  The baseline separates launch readiness from a LiveView event round trip.
  It refuses an installed bundle by default. A kept installation may be reused
  only with a prior baseline receipt and matching source/installed artifact
  tree hashes.
  """

  alias DesktopSetup.Devex.{AndroidBaseline, CommandRunner, Logs, Observation}

  @bundle_id ~r/\A[A-Za-z0-9-]+(?:\.[A-Za-z0-9-]+)+\z/
  @udid ~r/\A[0-9A-Fa-f]{8}-[0-9A-Fa-f]{4}-[0-9A-Fa-f]{4}-[0-9A-Fa-f]{4}-[0-9A-Fa-f]{12}\z/
  @revision ~r/\A(?:[A-Fa-f0-9]{7,40}|uncommitted)\z/
  @label ~r/\A[A-Za-z0-9][A-Za-z0-9 ._-]{0,99}\z/
  @response_value ~r/\A[0-9]{1,8}\z/
  @events ~w(
    beam_listener_ready listener_ready_main_handler beam_start_returned endpoint_url_received webview_bound
    webview_load_requested bridge_connection_accepted liveview_channel_joined
    liveview_reconnect_timeout liveview_reconnect_script_error
    http_endpoint_ready http_endpoint_readiness_timeout
    native_app_entry swiftui_root_appeared beam_start_requested
    webview_navigation_finished
    bridge_initialization_started bridge_initialization_completed
    app_extraction_dispatch_requested app_extraction_worker_started
    app_extraction_cache_miss app_extraction_version_mismatch app_extraction_cache_hit
    app_unzip_started app_unzip_completed app_extraction_worker_completed
    listener_setup_dispatched listener_setup_started nw_listener_start_called
    nw_listener_ready_callback webview_controller_construction_started
    webview_controller_constructed
    long_background_http_ready
    foreground_reinit short_background_reconnect long_background_webview_recreate
    runtime_config_loaded runtime_config_rejected
    webview_recovery_navigation_retry webview_recovery_navigation_timeout
    webview_recovery_failed
  )
  @runtime_config_keys ~w(
    defaults normal_schedulers dirty_cpu_schedulers normal_busywait dirty_cpu_busywait
  )
  @timing_events ~w(
    native_app_entry swiftui_root_appeared beam_listener_ready listener_ready_main_handler beam_start_requested
    endpoint_url_received http_endpoint_ready webview_navigation_finished liveview_channel_joined
    bridge_initialization_started bridge_initialization_completed
    app_extraction_dispatch_requested app_extraction_worker_started
    app_extraction_cache_miss app_extraction_version_mismatch app_extraction_cache_hit
    app_unzip_started app_unzip_completed app_extraction_worker_completed
    listener_setup_dispatched listener_setup_started nw_listener_start_called
    nw_listener_ready_callback webview_controller_construction_started
    webview_controller_constructed
  )
  @calibration_delays [100, 250, 500, 1_000]
  @clock_probe_delays [100, 250, 500]
  @clock_probe_repetitions 3
  @max_uptime_ms 9_999_999_999_999
  @max_probe_duration_us 600_000_000
  @default_timeout 420
  @command_timeout 30
  @max_lines 100_000
  @max_bytes 16_777_216

  def plan(args, cwd \\ File.cwd!(), executable_lookup \\ &System.find_executable/1)

  def plan(args, cwd, executable_lookup)
      when is_list(args) and is_binary(cwd) and is_function(executable_lookup, 1) do
    if requested_os(args) == "android" do
      AndroidBaseline.plan(args, cwd, executable_lookup)
    else
      plan_ios(args, cwd, executable_lookup)
    end
  end

  def plan(_, _, _), do: {:error, "Expected explicit iOS Simulator or Android baseline options."}

  defp plan_ios(args, cwd, executable_lookup) do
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
          rss_idle_seconds: :integer,
          order: :string,
          output_dir: :string,
          ready_label: :string,
          action_label: :string,
          response_before: :string,
          response_after: :string,
          state_semantics: :string,
          timeout_seconds: :integer,
          keep_installed: :boolean,
          reuse_from: :string,
          clock_domain_probe: :boolean,
          plan: :boolean
        ]
      )

    with :ok <- validate_options(args, options, positional, invalid),
         "ios" <- Keyword.fetch!(options, :os),
         {:ok, device} <- validate_udid(Keyword.fetch!(options, :device)),
         {:ok, app_id} <- validate_bundle_id(Keyword.fetch!(options, :app_id)),
         {:ok, artifact} <- validate_artifact(Keyword.fetch!(options, :artifact), cwd),
         {:ok, output_dir} <- validate_output_dir(Keyword.fetch!(options, :output_dir), cwd),
         {:ok, build_mode} <- enum_option(options, :build_mode, ~w(debug release)),
         {:ok, source_revision} <- source_revision(options),
         {:ok, sample_count} <- sample_count(options),
         {:ok, clock_domain_probe?} <-
           clock_domain_probe_option(options, sample_count, Keyword.fetch!(options, :build_mode)),
         {:ok, rss_idle_seconds} <- rss_idle_seconds(options),
         {:ok, order} <- enum_option(options, :order, ["initial-then-relaunch"]),
         {:ok, ready_label} <- label_option(options, :ready_label),
         {:ok, action_label} <- label_option(options, :action_label),
         {:ok, response_before} <- response_option(options, :response_before),
         {:ok, response_after} <- response_option(options, :response_after),
         {:ok, state_semantics} <-
           enum_option(options, :state_semantics, ~w(reset_on_launch not_measured)),
         {:ok, timeout_seconds} <- timeout_seconds(options),
         {:ok, mode} <- install_mode(options),
         {:ok, executables} <- executables(executable_lookup) do
      {:ok,
       %{
         operation: :baseline,
         os: :ios,
         device: device,
         app_id: app_id,
         artifact: artifact,
         output_dir: output_dir,
         build_mode: build_mode,
         source_revision: source_revision,
         sample_count: sample_count,
         rss_idle_seconds: rss_idle_seconds,
         order: order,
         ready_label: ready_label,
         action_label: action_label,
         response_before: response_before,
         response_after: response_after,
         state_semantics: state_semantics,
         clock_domain_probe?: clock_domain_probe?,
         timeout_seconds: timeout_seconds,
         keep_installed: mode.keep_installed,
         reuse_from: mode.reuse_from,
         plan_only: Keyword.get(options, :plan, false),
         cwd: Path.expand(cwd),
         executables: executables
       }}
    else
      {:error, _message} = error -> error
      _ -> {:error, "desktop.baseline requires --os ios and every documented explicit input."}
    end
  end

  def planned_result(%{operation: :baseline, os: :android} = plan),
    do: AndroidBaseline.planned_result(plan)

  def planned_result(%{operation: :baseline} = plan) do
    now = now()

    %{
      "schema_version" => 1,
      "operation" => "baseline",
      "target" => target(plan),
      "started_at" => now,
      "finished_at" => now,
      "duration_ms" => 0,
      "status" => "planned",
      "exit_code" => 0,
      "artifact_ref" => %{"path" => plan.artifact},
      "log_ref" => nil,
      "steps" => [],
      "baseline" =>
        baseline_payload(plan, baseline_samples(plan), empty_memory(), empty_logs(), %{}, %{
          "launch_to_visible" => "not_run",
          "liveview_event_round_trip" => "not_run",
          "app_rss" => "not_run",
          "webkit_attributed_rss" => "not_run",
          "unknown_process_rss" => "not_run",
          "static_logs" => "not_run",
          "harness_calibration" => "not_run",
          "liveview_clock_domain_probe" => "not_run"
        }),
      "error" => nil
    }
  end

  def run(plan, runner \\ &default_runner/4)

  def run(%{operation: :baseline, os: :android} = plan, runner),
    do: AndroidBaseline.run(plan, runner)

  def run(%{operation: :baseline} = plan, runner) when is_function(runner, 4) do
    started_at = DateTime.utc_now()
    started_mono = System.monotonic_time(:millisecond)

    case create_output_dir(plan.output_dir) do
      :ok ->
        suffix = unique_suffix()
        temp_root = Path.join(System.tmp_dir!(), "desktop-baseline-#{suffix}")
        File.mkdir!(temp_root)
        ids = generated_ids(suffix)

        {outcome, steps, retained, installed_by_run, harness_started, samples, environment,
         memory, logs, log_ref} =
          execute(plan, runner, temp_root, ids)

        cleanup_steps =
          cleanup_apps(
            plan,
            runner,
            if(harness_started, do: cleanup_ids(ids), else: []),
            if(installed_by_run and not retained, do: plan.app_id, else: nil)
          )

        File.rm_rf!(temp_root)
        steps = steps ++ cleanup_steps

        outcome =
          case {outcome, Enum.any?(cleanup_steps, &(&1["status"] != "succeeded"))} do
            {_result, false} ->
              outcome

            {{"succeeded", _error}, true} ->
              {"failed", "Cleanup of a run-owned Simulator bundle did not complete."}

            {{status, error}, true} ->
              {status, "#{error}; cleanup of a run-owned Simulator bundle did not complete."}
          end

        finish_and_write(
          plan,
          outcome,
          steps,
          retained,
          samples,
          environment,
          memory,
          logs,
          log_ref,
          started_at,
          started_mono
        )

      {:error, :exists} ->
        error_result(plan, "Output directory already exists; it was left untouched.")

      {:error, reason} ->
        error_result(plan, "Output directory cannot be created safely (#{inspect(reason)}).")
    end
  rescue
    _error -> error_result(plan, "The baseline could not complete safely.")
  end

  def run(_, _), do: {:error, "Expected a validated desktop.baseline plan and command runner."}

  defp requested_os(args) do
    args
    |> Enum.with_index()
    |> Enum.find_value(fn
      {"--os", index} -> Enum.at(args, index + 1)
      {"--os=" <> value, _index} -> value
      _ -> nil
    end)
  end

  def error_result(message) when is_binary(message) do
    now = now()

    %{
      "schema_version" => 1,
      "operation" => "baseline",
      "target" => nil,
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
  end

  def parse_samples(output, sample_count) when is_binary(output) and is_integer(sample_count) do
    parsed =
      output
      |> String.split(~r/\R/)
      |> Enum.flat_map(fn line ->
        case String.split(line, "BASELINE_SAMPLE_JSON:", parts: 2) do
          [_, json] when json != "" ->
            case safe_json_decode(json) do
              {:ok, sample} when is_map(sample) -> [normalize_sample(sample)]
              _ -> [%{"sample_index" => nil, "parse_status" => "failure"}]
            end

          _ ->
            []
        end
      end)

    valid =
      Enum.filter(
        parsed,
        &(is_integer(&1["sample_index"]) and &1["sample_index"] in 1..sample_count)
      )

    by_index = Map.new(valid, &{&1["sample_index"], &1})

    samples =
      Enum.map(1..sample_count, fn index ->
        Map.get(by_index, index, missing_sample(index))
      end)

    valid_order? =
      Enum.map(valid, & &1["sample_index"]) == Enum.to_list(1..sample_count) and
        length(valid) == sample_count and
        length(parsed) == sample_count and
        Enum.all?(parsed, &(&1["parse_status"] != "failure"))

    {samples, if(valid_order?, do: "success", else: "not_run")}
  end

  def parse_harness_calibration(output) when is_binary(output) do
    parsed =
      output
      |> String.split(~r/\R/)
      |> Enum.flat_map(fn line ->
        case String.split(line, "BASELINE_CALIBRATION_JSON:", parts: 2) do
          [_, json] when json != "" ->
            case safe_json_decode(json) do
              {:ok, record} when is_map(record) -> [normalize_calibration(record)]
              _ -> [%{"status" => "failure"}]
            end

          _ ->
            []
        end
      end)

    delays = Enum.map(parsed, & &1["requested_delay_ms"])

    successful? =
      delays == @calibration_delays and Enum.all?(parsed, &(&1["status"] == "success"))

    cond do
      parsed == [] ->
        %{
          "status" => "not_run",
          "samples" => [],
          "total_overrun_ms" => %{"median" => nil, "max" => nil}
        }

      successful? ->
        total_overruns = Enum.map(parsed, & &1["total_overrun_ms"])

        %{
          "status" => "success",
          "requested_delays_ms" => @calibration_delays,
          "samples" => parsed,
          "total_overrun_ms" => %{
            "median" => median(total_overruns),
            "max" => Enum.max(total_overruns)
          },
          "scope" =>
            "XCTest tap start to first WKWebView accessibility observation, minus the in-page fixed timer duration"
        }

      true ->
        %{
          "status" => "failure",
          "requested_delays_ms" => @calibration_delays,
          "samples" => parsed,
          "total_overrun_ms" => %{"median" => nil, "max" => nil}
        }
    end
  end

  def parse_liveview_clock_probe(output, sample_count)
      when is_binary(output) and is_integer(sample_count) and sample_count in 3..20 do
    parsed =
      output
      |> String.split(~r/\R/)
      |> Enum.flat_map(fn line ->
        case String.split(line, "BASELINE_LIVEVIEW_PROBE_JSON:", parts: 2) do
          [_, json] when json != "" ->
            case safe_json_decode(json) do
              {:ok, record} when is_map(record) -> [normalize_liveview_probe(record)]
              _ -> [%{"status" => "failure"}]
            end

          _ ->
            []
        end
      end)

    samples = Enum.filter(parsed, &(&1["kind"] == "sample"))
    calibration = Enum.filter(parsed, &(&1["kind"] == "calibration"))

    expected_calibration =
      for delay <- @clock_probe_delays, repetition <- 1..@clock_probe_repetitions do
        {delay, repetition}
      end

    calibration_order = Enum.map(calibration, &{&1["requested_delay_ms"], &1["repetition"]})

    samples_valid? =
      Enum.map(samples, & &1["sample_index"]) == Enum.to_list(1..sample_count) and
        Enum.all?(samples, &(&1["status"] == "success"))

    calibration_valid? =
      calibration_order == expected_calibration and
        Enum.all?(calibration, &(&1["status"] == "success"))

    valid_output? =
      length(parsed) == sample_count + length(expected_calibration) and
        samples_valid? and calibration_valid? and
        Enum.all?(parsed, &(&1["status"] == "success")) and
        Enum.map(parsed, & &1["event_sequence"]) ==
          Enum.to_list(1..(sample_count + length(expected_calibration))) and
        Enum.map(parsed, & &1["server_patch_sequence"]) ==
          Enum.to_list(1..(sample_count + length(expected_calibration)))

    cond do
      parsed == [] ->
        empty_liveview_clock_probe()

      valid_output? ->
        %{
          "status" => "success",
          "clock_domain" => "window.performance.now()",
          "sample_count" => sample_count,
          "samples" => samples,
          "browser_event_to_dom_us" => metric_summary(samples, "browser_event_to_dom_us"),
          "beam_handle_event_us" => metric_summary(samples, "beam_handle_event_us"),
          "calibration" => %{
            "requested_delays_ms" => @clock_probe_delays,
            "repetitions_per_delay" => @clock_probe_repetitions,
            "samples" => calibration,
            "by_delay" =>
              Map.new(@clock_probe_delays, fn delay ->
                records = Enum.filter(calibration, &(&1["requested_delay_ms"] == delay))

                {Integer.to_string(delay),
                 %{
                   "sample_count" => length(records),
                   "browser_event_to_dom_us" =>
                     metric_summary(records, "browser_event_to_dom_us"),
                   "beam_handle_event_us" => metric_summary(records, "beam_handle_event_us")
                 }}
              end)
          },
          "xctest_observation" => %{
            "sample_count" => sample_count,
            "tap_to_dom_observation_ms" => metric_summary(samples, "xctest_tap_to_observation_ms")
          },
          "interpretation" =>
            "Browser event-to-DOM duration uses window.performance.now(). BEAM handle_event duration uses System.monotonic_time() on the BEAM. They are separate intervals from different clock domains and must not be subtracted. The BEAM interval excludes Phoenix rendering and transport. XCTest tap-to-accessibility timing is reported separately and includes automation/observation overhead."
        }

      true ->
        %{
          "status" => "failure",
          "clock_domain" => "window.performance.now()",
          "sample_count" => sample_count,
          "samples" => samples,
          "browser_event_to_dom_us" => metric_summary(samples, "browser_event_to_dom_us"),
          "beam_handle_event_us" => metric_summary(samples, "beam_handle_event_us"),
          "calibration" => %{
            "requested_delays_ms" => @clock_probe_delays,
            "repetitions_per_delay" => @clock_probe_repetitions,
            "samples" => calibration
          },
          "interpretation" =>
            "Clock-domain probe output was incomplete, out of order, invalid, or missing one or more requested samples."
        }
    end
  end

  def parse_liveview_clock_probe(_, _), do: empty_liveview_clock_probe()

  def parse_startup_recovery_check(output) when is_binary(output) do
    records =
      output
      |> String.split(~r/\R/)
      |> Enum.flat_map(fn line ->
        case String.split(line, "BASELINE_RECOVERY_CHECK_JSON:", parts: 2) do
          [_, json] when json != "" ->
            case safe_json_decode(json) do
              {:ok, record} when is_map(record) -> [record]
              _ -> [%{}]
            end

          _ ->
            []
        end
      end)

    case records do
      [record] ->
        server_patch_sequence = bounded_integer(record["server_patch_sequence"])

        success? =
          record["status"] == "success" and record["background_observed"] == true and
            record["foreground_observed"] == true and
            record["liveview_event_status"] == "success" and
            is_integer(server_patch_sequence) and server_patch_sequence > 0

        %{
          "status" => if(success?, do: "success", else: "failure"),
          "background_observed" => record["background_observed"] == true,
          "foreground_observed" => record["foreground_observed"] == true,
          "liveview_event_status" =>
            if(record["liveview_event_status"] == "success", do: "success", else: "failure"),
          "server_patch_sequence" => server_patch_sequence
        }

      [] ->
        empty_startup_recovery_check()

      _ ->
        %{
          "status" => "failure",
          "background_observed" => false,
          "foreground_observed" => false,
          "liveview_event_status" => "failure",
          "server_patch_sequence" => nil
        }
    end
  end

  def parse_startup_recovery_check(_), do: empty_startup_recovery_check()

  defp normalize_liveview_probe(record) do
    kind = record["kind"]
    requested_delay = record["requested_delay_ms"]
    sample_index = bounded_integer(record["sample_index"])
    repetition = bounded_integer(record["repetition"])
    event_sequence = bounded_integer(record["event_sequence"])
    server_patch_sequence = bounded_integer(record["server_patch_sequence"])
    browser_us = bounded_probe_integer(record["browser_event_to_dom_us"])
    beam_us = bounded_probe_integer(record["beam_handle_event_us"])
    tap_started = bounded_integer(record["xctest_tap_started_uptime_ms"])
    tap_returned = bounded_integer(record["xctest_tap_returned_uptime_ms"])
    observed = bounded_integer(record["xctest_dom_observed_uptime_ms"])

    valid_kind? =
      (kind == "sample" and requested_delay == 0 and is_integer(sample_index) and
         sample_index in 1..20 and repetition in [nil, 0]) or
        (kind == "calibration" and requested_delay in @clock_probe_delays and
           repetition in 1..@clock_probe_repetitions)

    valid? =
      record["status"] == "success" and valid_kind? and is_integer(event_sequence) and
        is_integer(server_patch_sequence) and server_patch_sequence > 0 and
        is_integer(browser_us) and is_integer(beam_us) and is_integer(tap_started) and
        is_integer(tap_returned) and is_integer(observed) and tap_started <= tap_returned and
        tap_returned <= observed

    base = %{
      "status" => if(valid?, do: "success", else: "failure"),
      "kind" => if(kind in ["sample", "calibration"], do: kind, else: "invalid"),
      "event_sequence" => event_sequence,
      "server_patch_sequence" => server_patch_sequence,
      "requested_delay_ms" =>
        if(requested_delay in [0 | @clock_probe_delays], do: requested_delay),
      "sample_index" => sample_index,
      "repetition" => repetition,
      "browser_event_to_dom_us" => browser_us,
      "beam_handle_event_us" => beam_us,
      "xctest_tap_started_uptime_ms" => tap_started,
      "xctest_tap_returned_uptime_ms" => tap_returned,
      "xctest_dom_observed_uptime_ms" => observed,
      "xctest_tap_to_observation_ms" =>
        if(is_integer(tap_started) and is_integer(observed) and observed >= tap_started,
          do: observed - tap_started
        )
    }

    base
  end

  defp bounded_probe_integer(value) do
    case bounded_integer(value) do
      integer when is_integer(integer) and integer <= @max_probe_duration_us -> integer
      _ -> nil
    end
  end

  defp metric_summary(records, field) do
    values = records |> Enum.map(& &1[field]) |> Enum.filter(&is_integer/1)

    %{
      "sample_count" => length(values),
      "median" => if(values == [], do: nil, else: median(values)),
      "max" => if(values == [], do: nil, else: Enum.max(values))
    }
  end

  defp empty_liveview_clock_probe do
    %{
      "status" => "not_run",
      "clock_domain" => "window.performance.now()",
      "sample_count" => 0,
      "samples" => [],
      "browser_event_to_dom_us" => %{"sample_count" => 0, "median" => nil, "max" => nil},
      "beam_handle_event_us" => %{"sample_count" => 0, "median" => nil, "max" => nil},
      "background_recovery" => empty_startup_recovery_check(),
      "calibration" => %{
        "requested_delays_ms" => @clock_probe_delays,
        "repetitions_per_delay" => @clock_probe_repetitions,
        "samples" => []
      }
    }
  end

  defp empty_startup_recovery_check do
    %{
      "status" => "not_run",
      "background_observed" => false,
      "foreground_observed" => false,
      "liveview_event_status" => "not_run",
      "server_patch_sequence" => nil
    }
  end

  def build_startup_timeline(samples, lifecycle_events)
      when is_list(samples) and is_list(lifecycle_events) do
    per_sample = Enum.map(samples, &startup_sample_timeline(&1, lifecycle_events))

    stage_names = [
      "launch_to_native_app_entry",
      "native_entry_to_swiftui_root",
      "swiftui_root_to_nwlistener_ready_callback",
      "nwlistener_callback_to_main_state_handler",
      "main_state_handler_to_beam_start_request",
      "beam_request_to_endpoint_url_received",
      "endpoint_url_received_to_webview_finish",
      "webview_finish_to_xctest_ready_observed",
      "event_tap_to_after_value_observed"
    ]

    stage_summary =
      Map.new(stage_names, fn name ->
        durations =
          per_sample
          |> Enum.map(&get_in(&1, ["stages", name, "duration_ms"]))
          |> Enum.filter(&is_integer/1)

        {name,
         %{
           "status" => if(durations == [], do: "not_run", else: "success"),
           "sample_count" => length(durations),
           "median_ms" => if(durations == [], do: nil, else: median(durations)),
           "max_ms" => if(durations == [], do: nil, else: Enum.max(durations))
         }}
      end)

    substage_names = ~w(
      root_to_bridge_initialization_start bridge_initialization_duration
      bridge_initialization_to_extract_dispatch extract_dispatch_to_worker_start
      extract_worker_to_cache_decision app_zip_unzip_duration
      extract_worker_total extract_completion_to_listener_dispatch
      listener_dispatch_to_nw_start nw_start_to_network_ready_callback
      network_ready_callback_to_main_handler webview_controller_construction
    )

    substage_summary =
      Map.new(substage_names, fn name ->
        durations =
          per_sample
          |> Enum.map(&get_in(&1, ["sub_stages", name, "duration_ms"]))
          |> Enum.filter(&is_integer/1)

        {name,
         %{
           "status" => if(durations == [], do: "not_run", else: "success"),
           "sample_count" => length(durations),
           "median_ms" => if(durations == [], do: nil, else: median(durations)),
           "max_ms" => if(durations == [], do: nil, else: Enum.max(durations))
         }}
      end)

    largest_startup_stage =
      stage_names
      |> Enum.reject(&(&1 == "event_tap_to_after_value_observed"))
      |> Enum.map(&{&1, stage_summary[&1]})
      |> Enum.filter(fn {_name, summary} -> is_number(summary["median_ms"]) end)
      |> Enum.max_by(fn {_name, summary} -> summary["median_ms"] end, fn -> nil end)

    largest_startup_stage =
      case largest_startup_stage do
        {name, summary} ->
          %{
            "name" => name,
            "median_ms" => summary["median_ms"],
            "max_ms" => summary["max_ms"],
            "sample_count" => summary["sample_count"]
          }

        nil ->
          %{"status" => "not_run", "name" => nil, "median_ms" => nil, "max_ms" => nil}
      end

    %{
      "status" =>
        if(Enum.any?(per_sample, &(&1["status"] == "success")), do: "success", else: "not_run"),
      "per_sample" => per_sample,
      "stage_summary" => stage_summary,
      "startup_substage_summary" => substage_summary,
      "largest_startup_stage" => largest_startup_stage,
      "missing_stage_count" => Enum.sum(Enum.map(per_sample, & &1["missing_stage_count"])),
      "zero_duration_note" =>
        "Durations are integer millisecond differences from monotonic markers. A reported 0ms is below the stored timestamp resolution or quantized to the same millisecond; it is not evidence of zero work.",
      "interpretation" =>
        "Only the fixed emitted markers are measured. nw_listener_ready_callback is NWListener.State.ready on the Network.framework callback queue; listener_ready_main_handler is the later main-queue state handler and is not BEAM readiness. endpoint_url_received is the first BEAM-to-native URL signal, not Phoenix readiness. http_endpoint_ready and liveview_channel_joined are optional recovery-path markers and are not required for this launch timeline. startup_substage_summary separates app archive extraction, queue handoff, listener start, and WebView construction when their Debug markers are present. XCTest timestamps mark first accessibility observation, not render or server-handler time."
    }
  end

  def build_startup_timeline(_, _),
    do: %{
      "status" => "not_run",
      "per_sample" => [],
      "stage_summary" => %{},
      "startup_substage_summary" => %{},
      "missing_stage_count" => 0
    }

  def sanitize_lifecycle_logs(output) when is_binary(output) do
    output
    |> String.split(~r/\R/)
    |> Enum.flat_map(fn line ->
      case Regex.run(
             ~r/^(\d{4}-\d{2}-\d{2}(?:T|\s+)\S+).*?\[(\d+)(?::[^\]]+)?\].*?event=([a-z0-9_]+)(?:\s+config_keys=([a-z0-9_,]+))?/,
             line,
             capture: :all_but_first
           ) do
        [timestamp, pid, event] when event in @events ->
          case Integer.parse(pid) do
            {pid, ""} -> [lifecycle_record(timestamp, pid, event, line)]
            _ -> []
          end

        [timestamp, pid, event, ""] when event in @events ->
          case Integer.parse(pid) do
            {pid, ""} -> [lifecycle_record(timestamp, pid, event, line)]
            _ -> []
          end

        [timestamp, pid, "runtime_config_loaded", raw_keys] ->
          keys = String.split(raw_keys, ",")

          if keys != [] and Enum.all?(keys, &(&1 in @runtime_config_keys)) and
               length(Enum.uniq(keys)) == length(keys) do
            case Integer.parse(pid) do
              {pid, ""} ->
                [
                  %{
                    "timestamp" => timestamp,
                    "pid" => pid,
                    "event" => "runtime_config_loaded",
                    "config_keys" => keys
                  }
                ]

              _ ->
                []
            end
          else
            []
          end

        _ ->
          []
      end
    end)
  end

  def measurement_contract_hash(plan) when is_map(plan) do
    measurement_contract(plan)
  end

  def reuse_receipt_matches?(receipt, plan, artifact_hash)
      when is_map(receipt) and is_map(plan) and is_binary(artifact_hash) do
    with %{"status" => "succeeded", "baseline" => baseline} <- receipt,
         %{"ownership" => ownership, "configuration" => config} <- baseline do
      ownership["retained_by_tool"] == true and
        ownership["app_id"] == plan.app_id and
        ownership["device"] == plan.device and
        ownership["artifact_sha256"] == artifact_hash and
        config["measurement_contract_sha256"] == measurement_contract(plan) and
        config["source_revision"] == plan.source_revision and
        config["build_mode"] == Atom.to_string(plan.build_mode)
    else
      _ -> false
    end
  end

  def reuse_receipt_matches?(_, _, _), do: false

  defp execute(plan, runner, temp_root, ids) do
    initial = {[], false, [], %{}, empty_memory(), empty_logs(), nil, []}

    case preflight(plan, runner, ids, initial) do
      {:error, error, steps, context} ->
        {{"blocked", error}, steps, false, false, false, [], context, empty_memory(),
         empty_logs(), nil}

      {:ok, context, steps} ->
        case prepare_harness(plan, temp_root, ids, runner, steps) do
          {:error, error, steps} ->
            {{"failed", error}, steps, false, false, false, [], %{}, empty_memory(), empty_logs(),
             nil}

          {:ok, harness_path, steps} ->
            execute_installed(plan, runner, harness_path, context, steps)
        end
    end
  end

  defp preflight(
         plan,
         runner,
         ids,
         {_steps, _installed, _samples, _env, _memory, _logs, _ref, _extra}
       ) do
    app_id_command =
      command(
        plan.executables.plutil,
        [
          "-extract",
          "CFBundleIdentifier",
          "raw",
          "-o",
          "-",
          Path.join(plan.artifact, "Info.plist")
        ],
        plan.cwd
      )

    executable_command =
      command(
        plan.executables.plutil,
        [
          "-extract",
          "CFBundleExecutable",
          "raw",
          "-o",
          "-",
          Path.join(plan.artifact, "Info.plist")
        ],
        plan.cwd
      )

    device_command =
      command(plan.executables.xcrun, ["simctl", "list", "devices", "--json"], plan.cwd)

    with {:ok, app_id_output, step1} <-
           call_step(runner, "artifact_bundle_id", app_id_command, @command_timeout),
         true <- String.trim(app_id_output) == plan.app_id,
         {:ok, executable_output, step2} <-
           call_step(runner, "artifact_executable", executable_command, @command_timeout),
         executable when is_binary(executable) <- String.trim(executable_output),
         true <- Regex.match?(~r/\A[A-Za-z0-9._-]{1,128}\z/, executable),
         {:ok, devices_output, step3} <-
           call_step(runner, "simulator_inventory", device_command, @command_timeout),
         {:ok, device} <- selected_booted_device(devices_output, plan.device),
         {:ok, install_state, step4} <-
           app_container(plan, runner, plan.app_id, "target_app_preflight"),
         :ok <- target_install_state(plan, install_state),
         {:ok, artifact_hash} <- artifact_fingerprint(plan.artifact),
         :ok <- verify_reuse(plan, runner, install_state, artifact_hash, device),
         {:ok, host_state, host_step} <-
           app_container(plan, runner, ids.host, "generated_host_preflight"),
         :ok <- generated_bundle_absent(host_state),
         {:ok, runner_state, runner_step} <-
           app_container(plan, runner, ids.test_runner, "generated_test_runner_preflight"),
         :ok <- generated_bundle_absent(runner_state) do
      target_step =
        if match?({:absent, _}, install_state), do: normalize_absence_step(step4), else: step4

      steps = [
        step1,
        step2,
        step3,
        target_step,
        normalize_absence_step(host_step),
        normalize_absence_step(runner_step)
      ]

      {:ok,
       %{
         executable: executable,
         simulator: device,
         artifact_hash: artifact_hash,
         reuse: not is_nil(plan.reuse_from),
         existing_app_container: install_state,
         measurement_contract: measurement_contract(plan)
       }, steps}
    else
      false -> {:error, "The selected artifact identity does not match --app-id.", [], %{}}
      {:error, message, steps} -> {:error, message, steps, %{}}
      {:error, message} -> {:error, message, [], %{}}
      _ -> {:error, "Simulator preflight could not verify the selected target.", [], %{}}
    end
  rescue
    _ -> {:error, "Simulator preflight failed without changing the selected app.", [], %{}}
  end

  defp app_container(plan, runner, app_id, step_name) do
    command =
      command(
        plan.executables.xcrun,
        ["simctl", "get_app_container", plan.device, app_id, "app"],
        plan.cwd
      )

    case call_step(runner, step_name, command, @command_timeout) do
      {:ok, container, step} when container != "" ->
        {:ok, {:installed, String.trim(container)}, step}

      {:failed, _reason, output, step} ->
        if known_app_absent?(output),
          do: {:ok, {:absent, output}, step},
          else: {:error, "Could not safely determine whether the exact app is installed.", [step]}

      {:timeout, step} ->
        {:error, "Could not establish whether the target app is installed.", [step]}

      {:unsupported, step} ->
        {:error, "Simulator app-container inspection is unavailable.", [step]}
    end
  end

  defp target_install_state(plan, {:absent, output}) do
    if known_app_absent?(output) and is_nil(plan.reuse_from) do
      :ok
    else
      if known_app_absent?(output) and plan.reuse_from do
        {:error, "The owned app receipt was supplied, but its app is not installed."}
      else
        {:error, "Could not safely determine whether the exact target app is already installed."}
      end
    end
  end

  defp target_install_state(plan, {:installed, container})
       when is_binary(container) and container != "" do
    if plan.reuse_from do
      :ok
    else
      {:error,
       "The target bundle is already installed; refusing to replace it. Use --reuse-from with a verified kept baseline receipt."}
    end
  end

  defp target_install_state(_plan, _state),
    do: {:error, "Could not safely determine whether the exact target app is already installed."}

  defp generated_bundle_absent({:absent, _output}), do: :ok

  defp generated_bundle_absent({:installed, _path}),
    do:
      {:error, "A generated baseline app id is already installed; refusing to interact with it."}

  defp normalize_absence_step(step) do
    step
    |> Map.put("name", String.replace(step["name"], "preflight", "absence_check"))
    |> Map.put("status", "succeeded")
    |> Map.put("exit_code", 0)
    |> Map.put("error", nil)
    |> Map.put("observed_state", "not_installed")
  end

  defp verify_reuse(%{reuse_from: nil}, _runner, _state, _artifact_hash, _device), do: :ok

  defp verify_reuse(plan, runner, {:installed, container}, artifact_hash, _device) do
    with {:ok, receipt} <- read_receipt(plan.reuse_from),
         true <- reuse_receipt_matches?(receipt, plan, artifact_hash),
         {:ok, installed_hash} <- artifact_fingerprint(container),
         true <- installed_hash == artifact_hash,
         {:ok, identity, _step} <-
           call_step(
             runner,
             "verify_reused_app_identity",
             command(
               plan.executables.plutil,
               [
                 "-extract",
                 "CFBundleIdentifier",
                 "raw",
                 "-o",
                 "-",
                 Path.join(container, "Info.plist")
               ],
               plan.cwd
             ),
             @command_timeout
           ),
         true <- String.trim(identity) == plan.app_id do
      :ok
    else
      _ ->
        {:error,
         "Reuse receipt, source artifact, installed app, device, or build metadata did not match."}
    end
  end

  defp verify_reuse(_plan, _runner, _container, _artifact_hash, _device),
    do: {:error, "Reuse requires the exact target app to remain installed."}

  defp read_receipt(path) do
    with {:ok, stat} <- File.stat(path),
         true <- stat.size > 0 and stat.size <= 2_000_000,
         {:ok, contents} <- File.read(path),
         decoded when is_map(decoded) <- :json.decode(contents) do
      {:ok, decoded}
    else
      _ -> {:error, :invalid_receipt}
    end
  rescue
    _ -> {:error, :invalid_receipt}
  end

  defp prepare_harness(plan, temp_root, ids, runner, steps) do
    with :ok <- copy_fixture(temp_root),
         :ok <- configure_fixture(plan, temp_root, ids),
         {:ok, _output, xcodegen_step} <-
           call_step(
             runner,
             "generate_ui_test_harness",
             command(plan.executables.xcodegen, ["generate"], temp_root),
             @command_timeout
           ) do
      {:ok, temp_root, steps ++ [xcodegen_step]}
    else
      {:error, message, failed_steps} -> {:error, message, steps ++ failed_steps}
      _ -> {:error, "Could not create the temporary UI test harness.", steps}
    end
  rescue
    _ -> {:error, "Could not create the temporary UI test harness.", steps}
  end

  defp execute_installed(plan, runner, harness_path, context, steps) do
    if context.reuse do
      execute_ui_tests(plan, runner, harness_path, context, steps, false)
    else
      # Recheck directly before install to narrow the window for an external
      # install between preflight and this operation. Never pass a replace flag.
      case app_container(plan, runner, plan.app_id, "target_app_final_absence_check") do
        {:ok, {:absent, _output}, absence_step} ->
          install_command =
            command(
              plan.executables.xcrun,
              ["simctl", "install", plan.device, plan.artifact],
              plan.cwd
            )

          case call_step(runner, "install_without_replace", install_command, @command_timeout) do
            {:ok, _output, install_step} ->
              execute_ui_tests(
                plan,
                runner,
                harness_path,
                context,
                steps ++ [normalize_absence_step(absence_step), install_step],
                true
              )

            {:failed, _reason, _output, install_step} ->
              {{"failed", "Simulator app install failed; no retry or replacement was attempted."},
               steps ++ [normalize_absence_step(absence_step), install_step], false, false, false,
               [], %{}, empty_memory(), empty_logs(), nil}

            {:timeout, step} ->
              {{"failed",
                "Simulator app install timed out; its outcome is unknown and no app was terminated."},
               steps ++ [normalize_absence_step(absence_step), step], false, false, false, [],
               %{}, empty_memory(), empty_logs(), nil}

            {:unsupported, step} ->
              {{"failed", "Simulator install command is unavailable."},
               steps ++ [normalize_absence_step(absence_step), step], false, false, false, [],
               %{}, empty_memory(), empty_logs(), nil}
          end

        {:ok, {:installed, _path}, step} ->
          {{"blocked",
            "The exact target bundle appeared after preflight; refusing to replace or terminate it."},
           steps ++ [step], false, false, false, [], %{}, empty_memory(), empty_logs(), nil}

        {:error, message, failed_steps} ->
          {{"blocked", message}, steps ++ failed_steps, false, false, false, [], %{},
           empty_memory(), empty_logs(), nil}
      end
    end
  end

  defp execute_ui_tests(plan, runner, harness_path, context, steps, installed_by_run) do
    {steps, environment} = collect_environment(plan, runner, steps)

    environment =
      environment
      |> Map.put("simulator", context.simulator)
      |> Map.put("artifact_sha256", context.artifact_hash)
      |> Map.put("app_artifact_build_mode", Atom.to_string(plan.build_mode))
      |> Map.put("xctest_harness_build_mode", "Debug")

    result_path = Path.join(harness_path, "Baseline-#{unique_suffix()}.xcresult")
    derived_data_path = Path.join(harness_path, "DerivedData")

    test_args = [
      "test",
      "-project",
      Path.join(harness_path, "DesktopBaselineHarness.xcodeproj"),
      "-scheme",
      "DesktopBaselineHarness",
      "-configuration",
      "Debug",
      "-destination",
      "id=#{plan.device}",
      "-derivedDataPath",
      derived_data_path,
      "-parallel-testing-enabled",
      "NO",
      "-resultBundlePath",
      result_path,
      "-only-testing:DesktopBaselineUITests/SimulatorBaselineTests/testLaunchReadyAndLiveViewEvent",
      "-only-testing:DesktopBaselineUITests/SimulatorBaselineTests/testFixedDelayHarnessCalibration",
      "CODE_SIGNING_ALLOWED=NO"
    ]

    test_args =
      if plan.clock_domain_probe? do
        test_args ++
          [
            "-only-testing:DesktopBaselineUITests/SimulatorBaselineTests/testLiveViewClockDomainProbe"
          ]
      else
        test_args
      end

    test_command = command(plan.executables.xcodebuild, test_args, harness_path)

    case call_step(runner, "launch_and_liveview_ui_samples", test_command, plan.timeout_seconds) do
      {:ok, output, test_step} ->
        {samples, parse_status} = parse_samples(output, plan.sample_count)
        samples = attach_harness_calibration(samples, parse_harness_calibration(output))

        clock_probe =
          if plan.clock_domain_probe?,
            do: parse_liveview_clock_probe(output, plan.sample_count),
            else: empty_liveview_clock_probe()

        background_recovery =
          if plan.clock_domain_probe?,
            do: parse_startup_recovery_check(output),
            else: empty_startup_recovery_check()

        clock_probe = Map.put(clock_probe, "background_recovery", background_recovery)
        samples = attach_liveview_clock_probe(samples, clock_probe)

        {steps, memory, logs, log_ref} =
          collect_diagnostics(plan, runner, context, steps ++ [test_step])

        calibration_status = parse_harness_calibration(output)["status"]
        clock_probe_status = clock_probe["status"]

        if parse_status == "success" and all_samples_succeeded?(samples) and
             calibration_status == "success" and
             (not plan.clock_domain_probe? or
                (clock_probe_status == "success" and background_recovery["status"] == "success")) do
          {{"succeeded", nil}, steps, plan.keep_installed or not is_nil(plan.reuse_from),
           installed_by_run, true, samples, environment, memory, logs, log_ref}
        else
          {{"failed",
            "The XCTest run did not produce every successful sample and fixed-delay calibration."},
           steps, plan.keep_installed or not is_nil(plan.reuse_from), installed_by_run, true,
           samples, environment, memory, logs, log_ref}
        end

      {:failed, _reason, output, test_step} ->
        {samples, _parse_status} = parse_samples(output, plan.sample_count)
        samples = attach_harness_calibration(samples, parse_harness_calibration(output))

        clock_probe =
          if plan.clock_domain_probe?,
            do: parse_liveview_clock_probe(output, plan.sample_count),
            else: empty_liveview_clock_probe()

        background_recovery =
          if plan.clock_domain_probe?,
            do: parse_startup_recovery_check(output),
            else: empty_startup_recovery_check()

        clock_probe = Map.put(clock_probe, "background_recovery", background_recovery)
        samples = attach_liveview_clock_probe(samples, clock_probe)

        {steps, memory, logs, log_ref} =
          collect_diagnostics(plan, runner, context, steps ++ [test_step])

        {{"failed", "The Simulator UI test command failed."}, steps,
         plan.keep_installed or not is_nil(plan.reuse_from), installed_by_run, true, samples,
         environment, memory, logs, log_ref}

      {:timeout, test_step} ->
        {{"failed", "The Simulator UI test command timed out."}, steps ++ [test_step],
         plan.keep_installed or not is_nil(plan.reuse_from), installed_by_run, true,
         baseline_samples(plan), environment, empty_memory(), empty_logs(), nil}

      {:unsupported, test_step} ->
        {{"failed", "The Simulator UI test command is unavailable."}, steps ++ [test_step],
         plan.keep_installed or not is_nil(plan.reuse_from), installed_by_run, true,
         baseline_samples(plan), environment, empty_memory(), empty_logs(), nil}
    end
  end

  defp collect_environment(plan, runner, steps) do
    commands = [
      {"host_os_version", command(plan.executables.sw_vers, ["-productVersion"], plan.cwd)},
      {"host_architecture", command(plan.executables.uname, ["-m"], plan.cwd)},
      {"xcode_version", command(plan.executables.xcodebuild, ["-version"], plan.cwd)}
    ]

    Enum.reduce(
      commands,
      {steps,
       %{"elixir" => System.version(), "otp" => List.to_string(:erlang.system_info(:otp_release))}},
      fn {name, cmd}, {acc_steps, env} ->
        case call_step(runner, name, cmd, @command_timeout) do
          {:ok, output, step} ->
            {acc_steps ++ [step], Map.put(env, name, String.trim(output))}

          {_failure, _reason, _output, step} ->
            {acc_steps ++ [step], Map.put(env, name, "not_run")}

          {_failure, step} ->
            {acc_steps ++ [step], Map.put(env, name, "not_run")}
        end
      end
    )
  end

  defp collect_diagnostics(plan, runner, context, steps) do
    {steps, memory} = collect_app_rss(plan, runner, context, steps)
    {steps, logs, log_ref} = collect_static_logs(plan, runner, context, steps)
    {steps, memory, logs, log_ref}
  end

  defp collect_app_rss(plan, runner, context, steps) do
    terminate_command =
      command(
        plan.executables.xcrun,
        ["simctl", "terminate", plan.device, plan.app_id],
        plan.cwd
      )

    with {:ok, steps} <- terminate_for_rss(runner, steps, terminate_command) do
      collect_fresh_app_rss(plan, runner, context, steps)
    else
      {:error, steps} -> {steps, empty_memory()}
    end
  end

  defp terminate_for_rss(runner, steps, terminate_command) do
    case call_step(runner, "terminate_before_rss_sample", terminate_command, @command_timeout) do
      {:ok, _output, step} ->
        {:ok, steps ++ [step]}

      {:failed, _reason, output, step} ->
        if known_not_running?(output) do
          normalized =
            step
            |> Map.put("status", "succeeded")
            |> Map.put("exit_code", 0)
            |> Map.put("error", nil)
            |> Map.put("observed_state", "not_running")

          {:ok, steps ++ [normalized]}
        else
          {:error, steps ++ [step]}
        end

      {_status, step} ->
        {:error, steps ++ [step]}
    end
  end

  defp collect_fresh_app_rss(plan, runner, context, steps) do
    launch_command =
      command(plan.executables.xcrun, ["simctl", "launch", plan.device, plan.app_id], plan.cwd)

    case call_step(runner, "launch_for_idle_rss_sample", launch_command, @command_timeout) do
      {:ok, output, step} ->
        case Regex.run(~r/(?:\bpid:\s*|:\s*(?:pid\s*)?)(\d+)/, output, capture: :all_but_first) do
          [pid_text] ->
            with {pid, ""} <- Integer.parse(pid_text),
                 {:ok, container, container_step} <- app_container_for_rss(plan, runner),
                 {:ok, before, before_step} <-
                   process_identity(plan, runner, pid, "app_process_identity_before_idle_rss"),
                 true <- expected_app_process?(before, container, context.executable),
                 {:ok, wait_steps} <- wait_for_idle_window(plan, runner),
                 {:ok, after_sample, after_step} <-
                   process_identity(
                     plan,
                     runner,
                     pid,
                     "app_process_identity_and_rss_after_idle_window",
                     true
                   ),
                 true <- same_process_identity?(before, after_sample),
                 rss_kb when is_integer(rss_kb) <- after_sample.rss_kb do
              memory =
                empty_memory()
                |> put_in(["app", "status"], "success")
                |> put_in(["app", "pid"], pid)
                |> put_in(["app", "rss_bytes"], rss_kb * 1024)
                |> put_in(["app", "unit_source"], "ps_rss_kilobytes")
                |> put_in(["app", "idle_seconds"], plan.rss_idle_seconds)
                |> put_in(
                  ["app", "idle_definition"],
                  "no_ui_input_after_launch; cpu_idle_not_established"
                )
                |> put_in(
                  ["app", "identity_verification"],
                  %{
                    "status" => "success",
                    "method" =>
                      "same_pid_start_time_and_expected_executable_before_and_after_wait",
                    "bundle_id" => plan.app_id,
                    "bundle_id_verified_by_artifact_preflight_and_simctl_launch" => true,
                    "executable_verified" => true
                  }
                )

              {steps ++ [step, container_step, before_step] ++ wait_steps ++ [after_step], memory}
            else
              {:error, reason, extra_steps} ->
                {steps ++ [step] ++ extra_steps, rss_identity_failure(reason)}

              _ ->
                {steps ++ [step], rss_identity_failure("identity_or_rss_verification_failed")}
            end

          _ ->
            {steps ++ [step], rss_identity_failure("simulator_launch_pid_missing")}
        end

      {:failed, _reason, _output, step} ->
        {steps ++ [step], empty_memory()}

      {_status, step} ->
        {steps ++ [step], empty_memory()}
    end
  end

  defp app_container_for_rss(plan, runner) do
    command =
      command(
        plan.executables.xcrun,
        ["simctl", "get_app_container", plan.device, plan.app_id, "app"],
        plan.cwd
      )

    case call_step(runner, "resolve_installed_app_container_for_rss", command, @command_timeout) do
      {:ok, container, step} when container != "" -> {:ok, String.trim(container), step}
      {_status, step} -> {:error, "installed_app_container_unavailable", [step]}
    end
  end

  defp process_identity(plan, runner, pid, step_name, include_rss? \\ false) do
    fields =
      if include_rss?,
        do: ["pid=", "lstart=", "rss=", "command="],
        else: ["pid=", "lstart=", "command="]

    args = ["-p", Integer.to_string(pid)] ++ Enum.flat_map(fields, &["-o", &1])

    case call_step(
           runner,
           step_name,
           command(plan.executables.ps, args, plan.cwd),
           @command_timeout
         ) do
      {:ok, output, step} ->
        case parse_process_identity(output, include_rss?) do
          {:ok, identity} -> {:ok, identity, step}
          :error -> {:error, "process_identity_output_invalid", [step]}
        end

      {_status, step} ->
        {:error, "process_identity_query_failed", [step]}
    end
  end

  defp parse_process_identity(output, include_rss?) do
    rss_pattern = if include_rss?, do: "\\s+(\\d+)\\s+(.+?)\\s*", else: "\\s+(.+?)\\s*"

    regex =
      Regex.compile!(
        "^\\s*(\\d+)\\s+([A-Z][a-z]{2}\\s+[A-Z][a-z]{2}\\s+\\d{1,2}\\s+\\d{2}:\\d{2}:\\d{2}\\s+\\d{4})" <>
          rss_pattern <> "$"
      )

    case Regex.run(regex, String.trim(output), capture: :all_but_first) do
      [pid_text, started_at, command_line] ->
        with {pid, ""} <- Integer.parse(pid_text),
             true <- command_line != "" do
          {:ok, %{pid: pid, started_at: started_at, executable: process_executable(command_line)}}
        else
          _ -> :error
        end

      [pid_text, started_at, rss_text, command_line] ->
        with {pid, ""} <- Integer.parse(pid_text),
             {rss_kb, ""} <- Integer.parse(rss_text),
             true <- command_line != "" do
          {:ok,
           %{
             pid: pid,
             started_at: started_at,
             rss_kb: rss_kb,
             executable: process_executable(command_line)
           }}
        else
          _ -> :error
        end

      _ ->
        :error
    end
  rescue
    _ -> :error
  end

  defp process_executable(command_line) do
    command_line
    |> String.trim()
    |> String.split(~r/\s+/, parts: 2)
    |> hd()
    |> Path.basename()
  end

  defp expected_app_process?(identity, container, expected_executable) do
    expected_bundle_name = Path.basename(String.trim_trailing(container, "/"))

    identity.pid > 0 and identity.executable != "" and
      identity.executable == expected_executable and
      String.ends_with?(expected_bundle_name, ".app")
  end

  defp same_process_identity?(before, after_sample) do
    before.pid == after_sample.pid and before.started_at == after_sample.started_at and
      before.executable == after_sample.executable
  end

  defp wait_for_idle_window(%{rss_idle_seconds: 0}, _runner), do: {:ok, []}

  defp wait_for_idle_window(plan, runner) do
    command = command("/bin/sleep", [Integer.to_string(plan.rss_idle_seconds)], plan.cwd)

    case call_step(runner, "wait_no_ui_input_before_rss", command, plan.rss_idle_seconds + 5) do
      {:ok, _output, step} -> {:ok, [step]}
      {_status, step} -> {:error, "idle_window_wait_failed", [step]}
    end
  end

  defp rss_identity_failure(reason) do
    memory = empty_memory()

    memory
    |> put_in(["app", "status"], "not_run")
    |> put_in(["app", "identity_verification"], %{"status" => "failed", "reason" => reason})
  end

  defp collect_static_logs(plan, runner, context, steps) do
    args = [
      "--os",
      "ios",
      "--device",
      plan.device,
      "--process",
      context.executable,
      "--subsystem",
      plan.app_id,
      "--category",
      "BridgeLifecycle",
      "--lines",
      "1000",
      "--max-bytes",
      "262144",
      "--timeout-seconds",
      "25"
    ]

    case Logs.plan(args, plan.cwd, fn
           "xcrun" -> plan.executables.xcrun
           _ -> nil
         end) do
      {:ok, log_plan} ->
        case capture_step(runner, "static_bridge_logs", log_plan.command, 25, 2_000, 262_144) do
          {:ok, output, step} ->
            records = sanitize_lifecycle_logs(output)
            log_path = Path.join(plan.output_dir, "bridge-lifecycle.json")

            content =
              :json.encode(%{
                "schema_version" => 1,
                "source" => "ios.simulator-unified-log",
                "events" => records
              })
              |> IO.iodata_to_binary()

            file_content = content <> "\n"
            :ok = File.write(log_path, file_content, [:binary, :exclusive])
            digest = :crypto.hash(:sha256, file_content) |> Base.encode16(case: :lower)

            ref = %{
              "path" => log_path,
              "source" => "ios.simulator-unified-log",
              "sha256" => digest,
              "hash_algorithm" => "sha256"
            }

            log_summary = %{
              "status" => "success",
              "events" => length(records),
              "path" => log_path,
              "records" => records
            }

            {steps ++ [step], log_summary, ref}

          {_failure, _reason, _output, step} ->
            {steps ++ [step], empty_logs(), nil}

          {_failure, step} ->
            {steps ++ [step], empty_logs(), nil}
        end

      _ ->
        {steps, empty_logs(), nil}
    end
  rescue
    _ -> {steps, empty_logs(), nil}
  end

  defp finish_and_write(
         plan,
         {status, error},
         steps,
         retained,
         samples,
         environment,
         memory,
         logs,
         log_ref,
         started_at,
         started_mono
       ) do
    now = DateTime.utc_now()
    elapsed = max(System.monotonic_time(:millisecond) - started_mono, 0)

    artifact_hash =
      case artifact_fingerprint(plan.artifact) do
        {:ok, digest} -> digest
        _ -> nil
      end

    ownership = ownership_record(plan, retained, artifact_hash)
    evidence = verification_evidence(status, samples, memory, logs, retained)

    result = %{
      "schema_version" => 1,
      "operation" => "baseline",
      "target" => target(plan),
      "started_at" => DateTime.to_iso8601(started_at),
      "finished_at" => DateTime.to_iso8601(now),
      "duration_ms" => elapsed,
      "status" => status,
      "exit_code" => if(status == "succeeded", do: 0, else: 1),
      "artifact_ref" => %{"path" => plan.artifact},
      "log_ref" => log_ref,
      "steps" => steps,
      "baseline" =>
        baseline_payload(plan, samples, memory, logs, environment, evidence)
        |> Map.put("ownership", ownership),
      "error" => error
    }

    result =
      Observation.attach(result,
        verification_evidence: evidence_for_observation(evidence),
        artifact_refs: [%{"path" => plan.artifact}]
      )

    write_result(plan.output_dir, result)
    result
  end

  defp baseline_payload(plan, samples, memory, logs, environment, evidence) do
    calibration =
      Enum.find_value(
        samples,
        %{
          "status" => "not_run",
          "samples" => [],
          "total_overrun_ms" => %{"median" => nil, "max" => nil}
        },
        & &1["harness_calibration"]
      )

    clock_probe =
      Enum.find_value(samples, empty_liveview_clock_probe(), & &1["liveview_clock_domain_probe"])

    lifecycle_events = logs["records"] || []

    reported_samples =
      Enum.map(samples, fn sample ->
        sample = Map.delete(sample, "harness_calibration")
        sample = Map.delete(sample, "liveview_clock_domain_probe")

        Map.put(
          sample,
          "target_pid",
          sample["target_pid"] || infer_target_pid(sample, lifecycle_events)
        )
      end)

    %{
      "configuration" => %{
        "build_mode" => Atom.to_string(plan.build_mode),
        "build_mode_source" => "declared_by_operator; not inferred from the .app binary",
        "source_revision" => plan.source_revision,
        "sample_count" => plan.sample_count,
        "clock_domain_probe_enabled" => plan.clock_domain_probe?,
        "rss_idle_seconds" => plan.rss_idle_seconds,
        "trial_order" => Atom.to_string(plan.order),
        "measurement_contract_sha256" => measurement_contract(plan),
        "state_semantics" => Atom.to_string(plan.state_semantics),
        "state_semantics_note" =>
          "Only the configured initial display value is checked on relaunch; this does not establish state preservation.",
        "metric_contract" =>
          "launch_to_visible and liveview_event_round_trip are independent timings; XCTest first-observation timestamps, WKWebView harness calibration, and the opt-in app clock-domain probe are reported separately.",
        "memory_accounting" => "RSS categories are reported independently and are never summed."
      },
      "samples" => reported_samples,
      "startup_timeline" => build_startup_timeline(reported_samples, lifecycle_events),
      "harness_calibration" => calibration,
      "liveview_clock_domain_probe" => clock_probe,
      "environment_fingerprint" => environment,
      "memory_rss" => memory,
      "static_logs" => Map.drop(logs, ["records"]),
      "verification" => evidence
    }
  end

  defp ownership_record(plan, retained, artifact_hash) do
    %{
      "retained_by_tool" => retained,
      "app_id" => plan.app_id,
      "device" => plan.device,
      "artifact_sha256" => artifact_hash,
      "receipt_note" =>
        "Reuse is allowed only when this receipt, source .app tree hash, installed .app tree hash, app id, and Simulator id match."
    }
  end

  defp verification_evidence(status, samples, memory, logs, retained) do
    no_sample_metrics? =
      samples == [] or
        Enum.all?(samples, fn sample ->
          sample["launch_to_visible"]["status"] == "not_run" and
            sample["liveview_event_round_trip"]["status"] == "not_run"
        end)

    samples_status =
      cond do
        no_sample_metrics? -> "not_run"
        status == "succeeded" and all_samples_succeeded?(samples) -> "success"
        true -> "failure"
      end

    %{
      "launch_to_visible" => samples_status,
      "liveview_event_round_trip" => samples_status,
      "app_rss" => memory["app"]["status"],
      "webkit_attributed_rss" => "not_run",
      "unknown_process_rss" => "not_run",
      "static_logs" => logs["status"],
      "harness_calibration" => harness_calibration_status(samples),
      "liveview_clock_domain_probe" => liveview_clock_probe_status(samples),
      "app_install_ownership" => if(retained, do: "success", else: "not_run")
    }
  end

  defp evidence_for_observation(evidence) do
    Enum.map(evidence, fn {name, status} ->
      layer =
        case name do
          "launch_to_visible" -> "native_launch_readiness"
          "liveview_event_round_trip" -> "liveview_event"
          "app_rss" -> "native_memory"
          "webkit_attributed_rss" -> "webkit_memory"
          "unknown_process_rss" -> "unattributed_memory"
          "static_logs" -> "native_logs"
          "harness_calibration" -> "measurement_harness"
          "liveview_clock_domain_probe" -> "liveview_clock_domain_probe"
          _ -> "native_app"
        end

      %{"name" => name, "layer" => layer, "status" => status, "ref" => nil}
    end)
  end

  defp cleanup_apps(plan, runner, ids, target_id) do
    helper_steps = Enum.flat_map(ids, &uninstall_known_bundle(plan, runner, &1))

    target_steps =
      case target_id do
        nil ->
          []

        app_id ->
          terminate =
            command(
              plan.executables.xcrun,
              ["simctl", "terminate", plan.device, app_id],
              plan.cwd
            )

          terminate_steps =
            case call_step(
                   runner,
                   "cleanup_terminate_run_owned_target",
                   terminate,
                   @command_timeout
                 ) do
              {:ok, _output, step} ->
                [step]

              {:failed, _reason, output, step} ->
                if known_not_running?(output) or known_app_absent?(output), do: [], else: [step]

              {_status, step} ->
                [step]
            end

          terminate_steps ++
            uninstall_known_bundle(plan, runner, app_id) ++
            verify_bundle_absent_after_cleanup(plan, runner, app_id)
      end

    helper_steps ++ target_steps
  end

  defp uninstall_known_bundle(plan, runner, app_id) do
    uninstall =
      command(plan.executables.xcrun, ["simctl", "uninstall", plan.device, app_id], plan.cwd)

    case call_step(runner, "cleanup_uninstall_run_owned_bundle", uninstall, @command_timeout) do
      {:ok, _output, step} -> [step]
      {:failed, _reason, output, step} -> if known_app_absent?(output), do: [], else: [step]
      {_status, step} -> [step]
    end
  end

  defp verify_bundle_absent_after_cleanup(plan, runner, app_id) do
    command =
      command(
        plan.executables.xcrun,
        ["simctl", "get_app_container", plan.device, app_id, "app"],
        plan.cwd
      )

    case call_step(runner, "verify_target_bundle_absent_after_cleanup", command, @command_timeout) do
      {:failed, _reason, output, step} ->
        if known_app_absent?(output), do: [normalize_absence_step(step)], else: [step]

      {:ok, _output, step} ->
        [
          step
          |> Map.put("status", "failed")
          |> Map.put("exit_code", 1)
          |> Map.put("error", "The run-owned app bundle remains installed after cleanup.")
          |> Map.put("observed_state", "still_installed")
        ]

      {_status, step} ->
        [step]
    end
  end

  defp known_not_running?(output) do
    Regex.match?(~r/(?:not running|no such process|found nothing to terminate)/i, output)
  end

  defp cleanup_ids(ids), do: [ids.host, ids.test_runner]

  defp measurement_contract(plan) do
    %{
      "sample_count" => plan.sample_count,
      "rss_idle_seconds" => plan.rss_idle_seconds,
      "trial_order" => Atom.to_string(plan.order),
      "ready_label" => plan.ready_label,
      "action_label" => plan.action_label,
      "response_before" => plan.response_before,
      "response_after" => plan.response_after,
      "state_semantics" => Atom.to_string(plan.state_semantics),
      "startup_timeline_version" => 5,
      "harness_calibration_fixture" => "local_wkwebview_html_performance_now_v1",
      "harness_calibration_delays_ms" => @calibration_delays,
      "clock_domain_probe_enabled" => plan.clock_domain_probe?,
      "clock_domain_probe_version" => if(plan.clock_domain_probe?, do: 2, else: 0),
      "clock_domain_probe_calibration_delays_ms" => @clock_probe_delays,
      "clock_domain_probe_repetitions_per_delay" => @clock_probe_repetitions
    }
    |> :erlang.term_to_binary([:deterministic])
    |> then(&:crypto.hash(:sha256, &1))
    |> Base.encode16(case: :lower)
  end

  defp write_result(output_dir, result) do
    json = :json.encode(result) |> IO.iodata_to_binary()
    File.write!(Path.join(output_dir, "baseline.json"), json <> "\n", [:binary, :exclusive])
  end

  defp error_result(plan, message) do
    error_result(message)
    |> Map.put("target", target(plan))
    |> Observation.attach()
  end

  defp call_step(runner, name, command, timeout) do
    capture_step(runner, name, command, timeout, @max_lines, @max_bytes)
  end

  defp capture_step(runner, name, command, timeout, max_lines, max_bytes) do
    started_at = DateTime.utc_now()
    started_mono = System.monotonic_time(:millisecond)

    result =
      try do
        runner.(command, timeout, max_lines, max_bytes)
      rescue
        _ -> {:error, :runner_failed}
      catch
        _, _ -> {:error, :runner_failed}
      end

    {kind, code, output, error} =
      case result do
        {:ok, 0, output, %{"truncated" => true}} when is_binary(output) ->
          {:failed, 1, output, "command output exceeded its capture limit"}

        {:ok, 0, output, _summary} when is_binary(output) ->
          {:ok, 0, output, nil}

        {:ok, 0, output} when is_binary(output) ->
          {:ok, 0, output, nil}

        {:ok, 0} ->
          {:ok, 0, "", nil}

        {:ok, code, output, _summary} when is_integer(code) and is_binary(output) ->
          {:failed, code, output, "command failed"}

        {:ok, code, output} when is_integer(code) and is_binary(output) ->
          {:failed, code, output, "command failed"}

        {:ok, code} when is_integer(code) ->
          {:failed, code, "", "command failed"}

        {:error, :timeout, output, _summary} when is_binary(output) ->
          {:timeout, 124, output, "command timed out"}

        {:error, :timeout} ->
          {:timeout, 124, "", "command timed out"}

        {:error, :unsupported} ->
          {:unsupported, 1, "", "required command is unavailable"}

        {:error, _} ->
          {:failed, 1, "", "command could not be started"}

        _ ->
          {:failed, 1, "", "command returned an invalid result"}
      end

    step = %{
      "name" => name,
      "command" => [command.executable | command.args],
      "started_at" => DateTime.to_iso8601(started_at),
      "finished_at" => now(),
      "duration_ms" => max(System.monotonic_time(:millisecond) - started_mono, 0),
      "timeout_seconds" => timeout,
      "status" =>
        if(kind == :ok,
          do: "succeeded",
          else:
            if(kind == :timeout,
              do: "timed_out",
              else: if(kind == :unsupported, do: "unsupported", else: "failed")
            )
        ),
      "exit_code" => code,
      "error" => error
    }

    case kind do
      :ok -> {:ok, output, step}
      :failed -> {:failed, code, output, step}
      :timeout -> {:timeout, step}
      :unsupported -> {:unsupported, step}
    end
  end

  defp default_runner(command, timeout, max_lines, max_bytes),
    do: CommandRunner.run_capture_bounded(command, timeout, max_lines, max_bytes)

  defp command(executable, args, cwd), do: %{executable: executable, args: args, cwd: cwd}

  defp copy_fixture(destination) do
    source = Path.join(:code.priv_dir(:desktop_setup), "ios_baseline")

    with {:ok, entries} <- File.ls(source) do
      Enum.reduce_while(entries, :ok, fn entry, :ok ->
        case File.cp_r(Path.join(source, entry), Path.join(destination, entry)) do
          {:ok, _files} ->
            {:cont, :ok}

          {:error, _source, _reason} ->
            {:halt, {:error, "The packaged iOS baseline fixture is missing."}}
        end
      end)
    else
      _ -> {:error, "The packaged iOS baseline fixture is missing."}
    end
  end

  defp configure_fixture(plan, root, ids) do
    project_path = Path.join(root, "project.yml")
    config_template_path = Path.join([root, "config", "BaselineConfiguration.swift"])
    config_path = Path.join([root, "BaselineUITests", "BaselineConfiguration.swift"])

    with {:ok, project} <- File.read(project_path),
         {:ok, config} <- File.read(config_template_path) do
      project =
        project
        |> String.replace("__RUNNER_APP_ID__", ids.host)
        |> String.replace("__TEST_BUNDLE_ID__", ids.test)

      config =
        config
        |> String.replace("__TARGET_APP_ID__", plan.app_id)
        |> String.replace("__HOST_APP_ID__", ids.host)
        |> String.replace("__READY_LABEL__", plan.ready_label)
        |> String.replace("__ACTION_LABEL__", plan.action_label)
        |> String.replace("__RESPONSE_BEFORE__", plan.response_before)
        |> String.replace("__RESPONSE_AFTER__", plan.response_after)
        |> String.replace("__SAMPLE_COUNT__", Integer.to_string(plan.sample_count))
        |> String.replace("__CLOCK_DOMAIN_PROBE__", to_string(plan.clock_domain_probe?))
        |> String.replace("__STATE_SEMANTICS__", Atom.to_string(plan.state_semantics))
        |> String.replace(
          "__REUSE_MODE__",
          if(is_nil(plan.reuse_from), do: "false", else: "true")
        )

      with :ok <- File.write(project_path, project),
           :ok <- File.mkdir_p(Path.dirname(config_path)),
           :ok <- File.write(config_path, config) do
        :ok
      end
    else
      _ -> {:error, "The packaged iOS baseline fixture could not be configured."}
    end
  end

  defp selected_booted_device(output, expected_udid) do
    with decoded when is_map(decoded) <- :json.decode(output),
         devices when is_map(devices) <- Map.get(decoded, "devices") do
      matches =
        devices
        |> Enum.flat_map(fn {runtime_id, runtime_devices} ->
          Enum.map(List.wrap(runtime_devices), &{runtime_id, &1})
        end)
        |> Enum.filter(fn
          {_runtime_id, %{"udid" => udid}} -> String.upcase(udid) == String.upcase(expected_udid)
          _ -> false
        end)

      case matches do
        [{runtime_id, %{"state" => "Booted", "isAvailable" => true} = device}] ->
          {:ok,
           Map.take(device, ["name", "udid", "deviceTypeIdentifier", "state", "isAvailable"])
           |> Map.put("runtime_id", runtime_id)}

        [{_runtime_id, %{"state" => state}}] ->
          {:error, "The exact selected Simulator is not booted (#{state})."}

        [] ->
          {:error, "The exact selected Simulator is not available."}

        _ ->
          {:error, "The selected Simulator identifier was ambiguous."}
      end
    else
      _ -> {:error, "simctl did not return a valid device inventory."}
    end
  rescue
    _ -> {:error, "simctl device inventory could not be decoded."}
  end

  defp known_app_absent?(output) do
    Regex.match?(
      ~r/(?:No such file or directory|application is not installed|not installed)/i,
      output
    ) and
      not Regex.match?(
        ~r/(?:connection invalid|unable to locate device set|service.*(?:crash|unavailable)|device.*unavailable)/i,
        output
      )
  end

  defp artifact_fingerprint(path) do
    result = %{
      "operation" => "baseline",
      "status" => "succeeded",
      "started_at" => now(),
      "finished_at" => now(),
      "duration_ms" => 0,
      "artifact_ref" => %{"path" => path},
      "steps" => []
    }

    case Observation.attach(result)["observation"]["artifact_refs"] do
      [%{"hash_status" => "verified", "sha256" => digest}] -> {:ok, digest}
      _ -> {:error, :artifact_hash_failed}
    end
  end

  defp empty_memory do
    %{
      "app" => %{"status" => "not_run", "pid" => nil, "rss_bytes" => nil},
      "webkit_attributed" => %{"status" => "not_run", "rss_bytes" => nil},
      "unknown_processes" => %{"status" => "not_run", "rss_bytes" => nil},
      "accounting_note" => "Categories are independent; no process RSS values are summed."
    }
  end

  defp empty_logs, do: %{"status" => "not_run", "events" => 0, "path" => nil, "records" => []}

  defp baseline_samples(plan) do
    Enum.map(1..plan.sample_count, &missing_sample/1)
  end

  defp missing_sample(index) do
    %{
      "sample_index" => index,
      "launch_kind" => default_launch_kind(index),
      "target_pid" => nil,
      "launch_requested_uptime_ms" => nil,
      "ready_observed_uptime_ms" => nil,
      "event_tapped_uptime_ms" => nil,
      "event_response_observed_uptime_ms" => nil,
      "launch_to_visible" => %{"status" => "not_run", "duration_ms" => nil},
      "liveview_event_round_trip" => %{"status" => "not_run", "duration_ms" => nil},
      "state_behavior" => "not_run"
    }
  end

  defp normalize_sample(sample) do
    index = sample["sample_index"]
    launch_kind = sample["launch_kind"]
    launch = normalize_metric(sample["launch_to_visible"])
    event = normalize_metric(sample["liveview_event_round_trip"])
    state_behavior = sample["state_behavior"]

    normalized =
      Map.merge(missing_sample(if(is_integer(index), do: index, else: 0)), %{
        "sample_index" => index,
        "launch_kind" => normalize_launch_kind(launch_kind, index),
        "launch_to_visible" => launch,
        "liveview_event_round_trip" => event,
        "state_behavior" =>
          if(is_binary(state_behavior) and String.length(state_behavior) <= 64,
            do: state_behavior,
            else: "not_run"
          )
      })

    Enum.reduce(
      [
        "target_pid",
        "launch_requested_uptime_ms",
        "ready_observed_uptime_ms",
        "event_tapped_uptime_ms",
        "event_response_observed_uptime_ms"
      ],
      normalized,
      fn key, acc ->
        Map.put(acc, key, bounded_integer(sample[key]))
      end
    )
  end

  defp default_launch_kind(1), do: "initial_after_install"
  defp default_launch_kind(2), do: "first_relaunch_same_install"

  defp default_launch_kind(index) when is_integer(index) and index > 2,
    do: "subsequent_relaunch_same_install"

  defp default_launch_kind(_), do: "not_run"

  defp normalize_launch_kind("initial_after_install", 1), do: "initial_after_install"

  defp normalize_launch_kind("first_launch_reuse_owned_install", 1),
    do: "first_launch_reuse_owned_install"

  defp normalize_launch_kind("first_relaunch_same_install", 2),
    do: "first_relaunch_same_install"

  defp normalize_launch_kind("relaunch_same_install", 2),
    do: "first_relaunch_same_install"

  defp normalize_launch_kind("subsequent_relaunch_same_install", index)
       when is_integer(index) and index > 2,
       do: "subsequent_relaunch_same_install"

  defp normalize_launch_kind("relaunch_same_install", index)
       when is_integer(index) and index > 2,
       do: "subsequent_relaunch_same_install"

  defp normalize_launch_kind(_, _), do: "not_run"

  defp normalize_calibration(record) do
    delay = record["requested_delay_ms"]
    started = bounded_integer(record["xctest_started_uptime_ms"])
    tap_returned = bounded_integer(record["tap_returned_uptime_ms"])
    app_elapsed = bounded_integer(record["app_elapsed_ms"])
    observed = bounded_integer(record["observed_uptime_ms"])

    if record["status"] == "success" and delay in @calibration_delays and
         is_integer(started) and is_integer(tap_returned) and is_integer(app_elapsed) and
         is_integer(observed) and started <= tap_returned and tap_returned <= observed and
         app_elapsed >= delay do
      total_overrun = observed - started - app_elapsed

      if total_overrun >= 0 do
        %{
          "status" => "success",
          "requested_delay_ms" => delay,
          "xctest_started_uptime_ms" => started,
          "tap_returned_uptime_ms" => tap_returned,
          "app_elapsed_ms" => app_elapsed,
          "observed_uptime_ms" => observed,
          "tap_call_duration_ms" => tap_returned - started,
          "app_timer_overshoot_ms" => app_elapsed - delay,
          "total_overrun_ms" => total_overrun
        }
      else
        %{"status" => "failure", "requested_delay_ms" => delay}
      end
    else
      %{
        "status" => "failure",
        "requested_delay_ms" => if(delay in @calibration_delays, do: delay, else: nil),
        "xctest_started_uptime_ms" => started,
        "tap_returned_uptime_ms" => tap_returned,
        "app_elapsed_ms" => app_elapsed
      }
    end
  end

  defp attach_harness_calibration([], _calibration), do: []

  defp attach_harness_calibration([first | rest], calibration),
    do: [Map.put(first, "harness_calibration", calibration) | rest]

  defp attach_liveview_clock_probe([], _probe), do: []

  defp attach_liveview_clock_probe([first | rest], probe),
    do: [Map.put(first, "liveview_clock_domain_probe", probe) | rest]

  defp harness_calibration_status(samples) do
    Enum.find_value(samples, "not_run", fn sample ->
      case sample["harness_calibration"] do
        %{"status" => status} -> status
        _ -> nil
      end
    end)
  end

  defp liveview_clock_probe_status(samples) do
    Enum.find_value(samples, "not_run", fn sample ->
      case sample["liveview_clock_domain_probe"] do
        %{"status" => "success", "background_recovery" => %{"status" => "success"}} ->
          "success"

        %{"status" => "success"} ->
          "failure"

        %{"status" => status} ->
          status

        _ ->
          nil
      end
    end)
  end

  defp lifecycle_record(timestamp, pid, event, line) do
    record = %{"timestamp" => timestamp, "pid" => pid, "event" => event}

    if event in @timing_events do
      case Regex.run(~r/(?:^|\s)uptime_ms=(\d{1,13})(?:\s|$)/, line, capture: :all_but_first) do
        [raw] ->
          case bounded_integer(raw) do
            uptime when is_integer(uptime) -> Map.put(record, "uptime_ms", uptime)
            _ -> record
          end

        _ ->
          record
      end
    else
      record
    end
  end

  defp startup_sample_timeline(sample, lifecycle_events) do
    pid = bounded_integer(sample["target_pid"]) || infer_target_pid(sample, lifecycle_events)
    launch_requested = bounded_integer(sample["launch_requested_uptime_ms"])

    app_events =
      if is_integer(pid) and is_integer(launch_requested) do
        lifecycle_events
        |> Enum.filter(fn event ->
          event["pid"] == pid and is_integer(bounded_integer(event["uptime_ms"])) and
            event["uptime_ms"] >= launch_requested
        end)
        |> Enum.sort_by(& &1["uptime_ms"])
      else
        []
      end

    event_time = fn name ->
      case Enum.find(app_events, &(&1["event"] == name)) do
        %{"uptime_ms" => uptime} -> uptime
        _ -> nil
      end
    end

    stage_pairs = [
      {"launch_to_native_app_entry", launch_requested, event_time.("native_app_entry")},
      {"native_entry_to_swiftui_root", event_time.("native_app_entry"),
       event_time.("swiftui_root_appeared")},
      {"swiftui_root_to_nwlistener_ready_callback", event_time.("swiftui_root_appeared"),
       event_time.("nw_listener_ready_callback")},
      {"nwlistener_callback_to_main_state_handler", event_time.("nw_listener_ready_callback"),
       event_time.("listener_ready_main_handler")},
      {"main_state_handler_to_beam_start_request", event_time.("listener_ready_main_handler"),
       event_time.("beam_start_requested")},
      {"beam_request_to_endpoint_url_received", event_time.("beam_start_requested"),
       event_time.("endpoint_url_received")},
      {"endpoint_url_received_to_webview_finish", event_time.("endpoint_url_received"),
       event_time.("webview_navigation_finished")},
      {"webview_finish_to_xctest_ready_observed", event_time.("webview_navigation_finished"),
       bounded_integer(sample["ready_observed_uptime_ms"])},
      {"event_tap_to_after_value_observed", bounded_integer(sample["event_tapped_uptime_ms"]),
       bounded_integer(sample["event_response_observed_uptime_ms"])}
    ]

    stages =
      Map.new(stage_pairs, fn {name, start, finish} -> {name, timeline_stage(start, finish)} end)

    cache_decision =
      [
        "app_extraction_cache_miss",
        "app_extraction_version_mismatch",
        "app_extraction_cache_hit"
      ]
      |> Enum.find_value(&event_time.(&1))

    substage_pairs = [
      {"root_to_bridge_initialization_start", event_time.("swiftui_root_appeared"),
       event_time.("bridge_initialization_started")},
      {"bridge_initialization_duration", event_time.("bridge_initialization_started"),
       event_time.("bridge_initialization_completed")},
      {"bridge_initialization_to_extract_dispatch",
       event_time.("bridge_initialization_completed"),
       event_time.("app_extraction_dispatch_requested")},
      {"extract_dispatch_to_worker_start", event_time.("app_extraction_dispatch_requested"),
       event_time.("app_extraction_worker_started")},
      {"extract_worker_to_cache_decision", event_time.("app_extraction_worker_started"),
       cache_decision},
      {"app_zip_unzip_duration", event_time.("app_unzip_started"),
       event_time.("app_unzip_completed")},
      {"extract_worker_total", event_time.("app_extraction_worker_started"),
       event_time.("app_extraction_worker_completed")},
      {"extract_completion_to_listener_dispatch", event_time.("app_extraction_worker_completed"),
       event_time.("listener_setup_dispatched")},
      {"listener_dispatch_to_nw_start", event_time.("listener_setup_dispatched"),
       event_time.("nw_listener_start_called")},
      {"nw_start_to_network_ready_callback", event_time.("nw_listener_start_called"),
       event_time.("nw_listener_ready_callback")},
      {"network_ready_callback_to_main_handler", event_time.("nw_listener_ready_callback"),
       event_time.("listener_ready_main_handler")},
      {"webview_controller_construction", event_time.("webview_controller_construction_started"),
       event_time.("webview_controller_constructed")}
    ]

    sub_stages =
      Map.new(substage_pairs, fn {name, start, finish} ->
        {name, timeline_stage(start, finish)}
      end)

    missing_stage_count =
      Enum.count(stages, fn {_name, stage} -> stage["status"] != "success" end)

    %{
      "sample_index" => sample["sample_index"],
      "launch_kind" =>
        if(
          sample["launch_kind"] in [
            "initial_after_install",
            "first_launch_reuse_owned_install",
            "first_relaunch_same_install",
            "subsequent_relaunch_same_install",
            "relaunch_same_install"
          ],
          do: normalize_launch_kind(sample["launch_kind"], sample["sample_index"]),
          else: "not_run"
        ),
      "target_pid" => pid,
      "status" =>
        cond do
          missing_stage_count == 0 -> "success"
          missing_stage_count == map_size(stages) -> "not_run"
          true -> "partial"
        end,
      "missing_stage_count" => missing_stage_count,
      "stages" => stages,
      "sub_stages" => sub_stages,
      "app_extraction_path" =>
        cond do
          is_integer(event_time.("app_extraction_cache_miss")) -> "cache_miss"
          is_integer(event_time.("app_extraction_version_mismatch")) -> "version_mismatch"
          is_integer(event_time.("app_extraction_cache_hit")) -> "cache_hit"
          true -> "not_run"
        end
    }
  end

  defp infer_target_pid(sample, lifecycle_events) do
    launch_requested = bounded_integer(sample["launch_requested_uptime_ms"])
    ready_observed = bounded_integer(sample["ready_observed_uptime_ms"])

    upper_bound =
      ready_observed || if(is_integer(launch_requested), do: launch_requested + 60_000)

    if is_integer(launch_requested) and is_integer(upper_bound) do
      matches =
        lifecycle_events
        |> Enum.filter(fn event ->
          event["event"] == "native_app_entry" and is_integer(event["pid"]) and
            is_integer(bounded_integer(event["uptime_ms"])) and
            event["uptime_ms"] >= launch_requested and event["uptime_ms"] <= upper_bound
        end)
        |> Enum.map(& &1["pid"])
        |> Enum.uniq()

      case matches do
        [pid] -> pid
        _ -> nil
      end
    end
  end

  defp timeline_stage(start, finish)
       when is_integer(start) and is_integer(finish) and finish >= start,
       do: %{"status" => "success", "duration_ms" => finish - start}

  defp timeline_stage(start, finish) when is_integer(start) and is_integer(finish),
    do: %{"status" => "failure", "duration_ms" => nil}

  defp timeline_stage(_, _), do: %{"status" => "not_run", "duration_ms" => nil}

  defp bounded_integer(value) when is_integer(value) and value >= 0 and value <= @max_uptime_ms,
    do: value

  defp bounded_integer(value) when is_binary(value) do
    case Integer.parse(value) do
      {integer, ""} -> bounded_integer(integer)
      _ -> nil
    end
  end

  defp bounded_integer(_), do: nil

  defp median(values) do
    sorted = Enum.sort(values)
    middle = div(length(sorted), 2)

    if rem(length(sorted), 2) == 0 do
      (Enum.at(sorted, middle - 1) + Enum.at(sorted, middle)) / 2
    else
      Enum.at(sorted, middle)
    end
  end

  defp normalize_metric(%{"status" => status} = metric) when status in ["success", "failure"] do
    duration = metric["duration_ms"]

    if status == "success" and is_integer(duration) and duration >= 0 do
      %{"status" => "success", "duration_ms" => duration}
    else
      if status == "failure",
        do: %{"status" => "failure", "duration_ms" => nil},
        else: %{"status" => "not_run", "duration_ms" => nil}
    end
  end

  defp normalize_metric(_), do: %{"status" => "not_run", "duration_ms" => nil}

  defp all_samples_succeeded?(samples) do
    length(samples) > 0 and
      Enum.all?(samples, fn sample ->
        sample["launch_to_visible"]["status"] == "success" and
          sample["liveview_event_round_trip"]["status"] == "success"
      end)
  end

  defp create_output_dir(path) do
    case File.mkdir(path) do
      :ok -> :ok
      {:error, :eexist} -> {:error, :exists}
      {:error, reason} -> {:error, reason}
    end
  end

  defp generated_ids(suffix) do
    %{
      host: "dev.elixirdesktop.baseline.host.#{suffix}",
      test: "dev.elixirdesktop.baseline.tests.#{suffix}",
      test_runner: "dev.elixirdesktop.baseline.tests.#{suffix}.xctrunner"
    }
  end

  defp unique_suffix do
    :crypto.strong_rand_bytes(8) |> Base.encode16(case: :lower)
  end

  defp target(plan), do: %{"os" => "ios", "device" => plan.device}
  defp now, do: DateTime.utc_now() |> DateTime.to_iso8601()

  defp validate_options(args, options, positional, invalid) do
    known = [
      "--os",
      "--device",
      "--artifact",
      "--app-id",
      "--build-mode",
      "--source-revision",
      "--samples",
      "--rss-idle-seconds",
      "--order",
      "--output-dir",
      "--ready-label",
      "--action-label",
      "--response-before",
      "--response-after",
      "--state-semantics",
      "--timeout-seconds",
      "--keep-installed",
      "--reuse-from",
      "--clock-domain-probe",
      "--plan"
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

      Keyword.has_key?(options, :keep_installed) and Keyword.has_key?(options, :reuse_from) ->
        {:error, "Choose either --keep-installed or --reuse-from, not both."}

      true ->
        :ok
    end
  end

  defp duplicate_option?(args, option) do
    Enum.count(args, &(&1 == option or String.starts_with?(&1, option <> "="))) > 1
  end

  defp validate_udid(value),
    do:
      if(Regex.match?(@udid, value),
        do: {:ok, String.upcase(value)},
        else: {:error, "--device must be an iOS Simulator UDID."}
      )

  defp validate_bundle_id(value),
    do:
      if(Regex.match?(@bundle_id, value),
        do: {:ok, value},
        else: {:error, "--app-id must be a dotted bundle identifier."}
      )

  defp validate_artifact(value, cwd) do
    path = Path.expand(value, cwd)

    if String.ends_with?(path, ".app") and File.dir?(path) and
         File.regular?(Path.join(path, "Info.plist")),
       do: {:ok, path},
       else: {:error, "--artifact must be an existing .app directory with Info.plist."}
  end

  defp validate_output_dir(value, cwd) do
    path = Path.expand(value, cwd)
    parent = Path.dirname(path)

    cond do
      path == parent -> {:error, "--output-dir must name a new child directory."}
      not File.dir?(parent) -> {:error, "The --output-dir parent directory must already exist."}
      File.exists?(path) -> {:error, "The --output-dir path already exists."}
      true -> {:ok, path}
    end
  end

  defp enum_option(options, key, allowed) do
    value = Keyword.fetch!(options, key)

    if value in allowed,
      do: {:ok, String.to_atom(value)},
      else: {:error, "--#{key} must be one of #{Enum.join(allowed, ", ")}."}
  end

  defp source_revision(options) do
    value = Keyword.fetch!(options, :source_revision)

    if Regex.match?(@revision, value),
      do: {:ok, value},
      else: {:error, "--source-revision must be a short/full commit hash or uncommitted."}
  end

  defp sample_count(options) do
    case Keyword.fetch!(options, :samples) do
      count when is_integer(count) and count in 1..20 -> {:ok, count}
      _ -> {:error, "--samples must be between 1 and 20."}
    end
  end

  defp clock_domain_probe_option(options, sample_count, build_mode) do
    enabled = Keyword.get(options, :clock_domain_probe, false)

    cond do
      enabled and build_mode != "debug" ->
        {:error, "--clock-domain-probe requires --build-mode debug."}

      enabled and sample_count < 3 ->
        {:error, "--clock-domain-probe requires at least three --samples."}

      true ->
        {:ok, enabled}
    end
  end

  defp rss_idle_seconds(options) do
    case Keyword.get(options, :rss_idle_seconds, 0) do
      seconds when is_integer(seconds) and seconds in 0..600 -> {:ok, seconds}
      _ -> {:error, "--rss-idle-seconds must be between 0 and 600."}
    end
  end

  defp label_option(options, key) do
    value = Keyword.fetch!(options, key)

    if Regex.match?(@label, value),
      do: {:ok, value},
      else:
        {:error,
         "--#{String.replace(Atom.to_string(key), "_", "-")} must use ASCII letters, digits, spaces, dot, underscore, or hyphen."}
  end

  defp response_option(options, key) do
    value = Keyword.fetch!(options, key)

    if Regex.match?(@response_value, value),
      do: {:ok, value},
      else:
        {:error,
         "--#{String.replace(Atom.to_string(key), "_", "-")} must be a numeric visible label."}
  end

  defp timeout_seconds(options) do
    case Keyword.get(options, :timeout_seconds, @default_timeout) do
      value when is_integer(value) and value in 30..1800 -> {:ok, value}
      _ -> {:error, "--timeout-seconds must be between 30 and 1800."}
    end
  end

  defp install_mode(options) do
    keep = Keyword.get(options, :keep_installed, false)
    reuse = Keyword.get(options, :reuse_from)

    if keep and reuse,
      do: {:error, "Choose either --keep-installed or --reuse-from."},
      else:
        {:ok,
         %{
           keep_installed: keep or is_binary(reuse),
           reuse_from: if(reuse, do: Path.expand(reuse), else: nil)
         }}
  end

  defp executables(lookup) do
    commands = %{
      xcrun: lookup.("xcrun"),
      xcodegen: lookup.("xcodegen"),
      xcodebuild: lookup.("xcodebuild") || "/usr/bin/xcodebuild",
      plutil: lookup.("plutil") || "/usr/bin/plutil",
      sw_vers: lookup.("sw_vers") || "/usr/bin/sw_vers",
      uname: lookup.("uname") || "/usr/bin/uname",
      ps: lookup.("ps") || "/bin/ps"
    }

    if Enum.all?(
         [commands.xcrun, commands.xcodegen, commands.xcodebuild, commands.plutil],
         &is_binary/1
       ),
       do: {:ok, commands},
       else: {:error, "iOS baseline requires xcrun, XcodeGen, Xcodebuild, and plutil."}
  end

  defp safe_json_decode(json) do
    case :json.decode(json) do
      decoded when is_map(decoded) -> {:ok, decoded}
      _ -> {:error, :invalid_json}
    end
  rescue
    _ -> {:error, :invalid_json}
  end
end
