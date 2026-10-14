defmodule DesktopSetup.Devex.BaselineTest do
  use ExUnit.Case, async: false

  alias DesktopSetup.Devex.{Baseline, Observation}

  @device "C815636D-EC97-4443-8184-A35C80BAAF30"
  @app_id "com.example.BaselineFixture"

  setup do
    root = DesktopSetup.Test.TempDir.create!("desktop-baseline-test")

    app = Path.join(root, "Fixture.app")
    output = Path.join(root, "result")
    File.mkdir_p!(app)
    File.write!(Path.join(app, "Info.plist"), "fixture")

    on_exit(fn -> File.rm_rf(root) end)

    {:ok, root: root, app: app, output: output}
  end

  test "plan mode performs no command execution and marks all unavailable metrics not_run",
       context do
    assert {:ok, plan} = Baseline.plan(args(context), context.root, &lookup/1)
    result = plan |> Baseline.planned_result() |> Observation.attach()

    assert result["status"] == "planned"
    assert result["observation"]["schema_version"] == 1
    assert result["observation"]["mode"] == "plan"
    assert result["observation"]["status"] == "not_run"

    assert Enum.all?(result["baseline"]["samples"], fn sample ->
             sample["launch_to_visible"]["status"] == "not_run" and
               sample["liveview_event_round_trip"]["status"] == "not_run"
           end)

    assert result["baseline"]["memory_rss"]["app"]["status"] == "not_run"
    assert result["baseline"]["memory_rss"]["webkit_attributed"]["status"] == "not_run"
    assert result["baseline"]["memory_rss"]["unknown_processes"]["status"] == "not_run"
    assert result["baseline"]["environment_fingerprint"] == %{}
    assert result["baseline"]["harness_calibration"]["status"] == "not_run"
    assert result["baseline"]["startup_timeline"]["status"] == "not_run"
    refute Map.has_key?(result["baseline"]["memory_rss"], "total_rss_bytes")
  end

  test "input validation requires every explicit, bounded measurement field", context do
    assert {:error, message} =
             Baseline.plan(drop_option(args(context), "--ready-label"), context.root, &lookup/1)

    assert message =~ "all measurement inputs explicitly"

    assert {:error, duplicate_message} =
             Baseline.plan(args(context) ++ ["--samples", "4"], context.root, &lookup/1)

    assert duplicate_message =~ "at most once"

    assert {:error, invalid_message} =
             Baseline.plan(
               replace_option(args(context), "--samples", "0"),
               context.root,
               &lookup/1
             )

    assert invalid_message =~ "between 1 and 20"
  end

  test "sample records keep launch and event timings separate and preserve order" do
    output =
      [
        %{
          "sample_index" => 1,
          "launch_kind" => "initial_after_install",
          "target_pid" => 1234,
          "launch_requested_uptime_ms" => 10_000,
          "ready_observed_uptime_ms" => 11_000,
          "event_tapped_uptime_ms" => 12_000,
          "event_response_observed_uptime_ms" => 12_050,
          "launch_to_visible" => %{"status" => "success", "duration_ms" => 143},
          "liveview_event_round_trip" => %{"status" => "success", "duration_ms" => 51},
          "state_behavior" => "initial_value"
        },
        %{
          "sample_index" => 2,
          "launch_kind" => "first_relaunch_same_install",
          "launch_to_visible" => %{"status" => "success", "duration_ms" => 92},
          "liveview_event_round_trip" => %{"status" => "success", "duration_ms" => 38},
          "state_behavior" => "reset_on_launch"
        },
        %{
          "sample_index" => 3,
          "launch_kind" => "subsequent_relaunch_same_install",
          "launch_to_visible" => %{"status" => "success", "duration_ms" => 88},
          "liveview_event_round_trip" => %{"status" => "success", "duration_ms" => 34},
          "state_behavior" => "reset_on_launch"
        },
        %{
          "sample_index" => 4,
          "launch_kind" => "subsequent_relaunch_same_install",
          "launch_to_visible" => %{"status" => "success", "duration_ms" => 85},
          "liveview_event_round_trip" => %{"status" => "success", "duration_ms" => 33},
          "state_behavior" => "reset_on_launch"
        }
      ]
      |> Enum.map(fn sample ->
        "BASELINE_SAMPLE_JSON:" <> (:json.encode(sample) |> IO.iodata_to_binary())
      end)
      |> Enum.join("\n")

    {samples, "success"} = Baseline.parse_samples(output, 4)

    assert Enum.map(samples, & &1["launch_kind"]) == [
             "initial_after_install",
             "first_relaunch_same_install",
             "subsequent_relaunch_same_install",
             "subsequent_relaunch_same_install"
           ]

    assert Enum.map(samples, & &1["launch_to_visible"]["duration_ms"]) == [143, 92, 88, 85]
    assert Enum.map(samples, & &1["liveview_event_round_trip"]["duration_ms"]) == [51, 38, 34, 33]
    assert hd(samples)["target_pid"] == 1234
    assert hd(samples)["launch_requested_uptime_ms"] == 10_000
    assert hd(samples)["event_response_observed_uptime_ms"] == 12_050
  end

  test "fixed-delay calibration reports app timer overshoot and XCTest observation overrun" do
    output =
      [100, 250, 500, 1_000]
      |> Enum.with_index(1)
      |> Enum.map(fn {delay, index} ->
        started = 20_000 + index * 2_000
        app_elapsed = delay + index
        observed = started + app_elapsed + index * 3 + 5

        record = %{
          "status" => "success",
          "requested_delay_ms" => delay,
          "xctest_started_uptime_ms" => started,
          "tap_returned_uptime_ms" => started + 25,
          "app_elapsed_ms" => app_elapsed,
          "observed_uptime_ms" => observed
        }

        "BASELINE_CALIBRATION_JSON:" <> (:json.encode(record) |> IO.iodata_to_binary())
      end)
      |> Enum.join("\n")

    calibration = Baseline.parse_harness_calibration(output)

    assert calibration["status"] == "success"
    assert calibration["requested_delays_ms"] == [100, 250, 500, 1_000]
    assert Enum.map(calibration["samples"], & &1["tap_call_duration_ms"]) == [25, 25, 25, 25]
    assert Enum.map(calibration["samples"], & &1["app_timer_overshoot_ms"]) == [1, 2, 3, 4]
    assert calibration["total_overrun_ms"] == %{"median" => 12.5, "max" => 17}

    assert Baseline.parse_harness_calibration("BASELINE_CALIBRATION_JSON:{bad}")["status"] ==
             "failure"
  end

  test "clock-domain probe requires three Debug samples and keeps browser and BEAM clocks separate",
       context do
    probe_args =
      args(context)
      |> replace_option("--samples", "3")
      |> Kernel.++(["--clock-domain-probe"])

    assert {:ok, plan} = Baseline.plan(probe_args, context.root, &lookup/1)
    assert plan.clock_domain_probe?
    assert plan.sample_count == 3

    assert {:error, sample_error} =
             Baseline.plan(args(context) ++ ["--clock-domain-probe"], context.root, &lookup/1)

    assert sample_error =~ "at least three"

    assert {:error, build_mode_error} =
             Baseline.plan(
               replace_option(probe_args, "--build-mode", "release"),
               context.root,
               &lookup/1
             )

    assert build_mode_error =~ "build-mode debug"

    probe = Baseline.parse_liveview_clock_probe(clock_probe_output(3), 3)
    assert probe["status"] == "success"
    assert probe["clock_domain"] == "window.performance.now()"

    assert probe["browser_event_to_dom_us"] == %{
             "sample_count" => 3,
             "median" => 60_000,
             "max" => 60_000
           }

    assert probe["beam_handle_event_us"] == %{
             "sample_count" => 3,
             "median" => 3_000,
             "max" => 3_000
           }

    assert probe["calibration"]["repetitions_per_delay"] == 3
    assert probe["calibration"]["by_delay"]["250"]["sample_count"] == 3
    assert probe["xctest_observation"]["tap_to_dom_observation_ms"]["sample_count"] == 3
    assert Enum.map(probe["samples"], & &1["server_patch_sequence"]) == [1, 2, 3]
    assert probe["interpretation"] =~ "must not be subtracted"

    partial_probe =
      clock_probe_output(3)
      |> String.split("\n")
      |> Enum.drop(-1)
      |> Enum.join("\n")

    assert Baseline.parse_liveview_clock_probe(partial_probe, 3)["status"] == "failure"
  end

  test "startup recovery check requires background, foreground, and a LiveView event" do
    successful = %{
      "status" => "success",
      "background_observed" => true,
      "foreground_observed" => true,
      "liveview_event_status" => "success",
      "server_patch_sequence" => 1
    }

    output =
      "BASELINE_RECOVERY_CHECK_JSON:" <>
        (:json.encode(successful) |> IO.iodata_to_binary())

    assert Baseline.parse_startup_recovery_check(output) == %{
             "status" => "success",
             "background_observed" => true,
             "foreground_observed" => true,
             "liveview_event_status" => "success",
             "server_patch_sequence" => 1
           }

    failed = Map.put(successful, "foreground_observed", false)

    failed_output =
      "BASELINE_RECOVERY_CHECK_JSON:" <> (:json.encode(failed) |> IO.iodata_to_binary())

    refute Baseline.parse_startup_recovery_check(failed_output)["status"] == "success"

    missing_patch_sequence = Map.delete(successful, "server_patch_sequence")

    missing_patch_sequence_output =
      "BASELINE_RECOVERY_CHECK_JSON:" <>
        (:json.encode(missing_patch_sequence) |> IO.iodata_to_binary())

    refute Baseline.parse_startup_recovery_check(missing_patch_sequence_output)["status"] ==
             "success"

    assert Baseline.parse_startup_recovery_check("")["status"] == "not_run"
  end

  test "startup timeline pairs monotonic native stages with the matching XCTest process" do
    sample = %{
      "sample_index" => 1,
      "launch_kind" => "initial_after_install",
      "target_pid" => 1234,
      "launch_requested_uptime_ms" => 1_000,
      "ready_observed_uptime_ms" => 1_800,
      "event_tapped_uptime_ms" => 2_000,
      "event_response_observed_uptime_ms" => 2_050
    }

    events =
      [
        {"native_app_entry", 1_010},
        {"swiftui_root_appeared", 1_020},
        {"bridge_initialization_started", 1_020},
        {"bridge_initialization_completed", 1_021},
        {"app_extraction_dispatch_requested", 1_022},
        {"app_extraction_worker_started", 1_023},
        {"app_extraction_cache_miss", 1_024},
        {"app_unzip_started", 1_025},
        {"app_unzip_completed", 1_027},
        {"app_extraction_worker_completed", 1_028},
        {"listener_setup_dispatched", 1_028},
        {"listener_setup_started", 1_029},
        {"nw_listener_start_called", 1_029},
        {"nw_listener_ready_callback", 1_030},
        {"webview_controller_construction_started", 1_029},
        {"webview_controller_constructed", 1_032},
        {"listener_ready_main_handler", 1_033},
        {"beam_start_requested", 1_040},
        {"endpoint_url_received", 1_200},
        {"webview_navigation_finished", 1_300}
      ]
      |> Enum.map(fn {event, uptime} ->
        %{"pid" => 1234, "event" => event, "uptime_ms" => uptime}
      end)

    timeline = Baseline.build_startup_timeline([sample], events)
    [per_sample] = timeline["per_sample"]

    assert per_sample["status"] == "success"
    assert per_sample["launch_kind"] == "initial_after_install"
    assert per_sample["missing_stage_count"] == 0
    assert per_sample["stages"]["beam_request_to_endpoint_url_received"]["duration_ms"] == 160
    assert per_sample["stages"]["endpoint_url_received_to_webview_finish"]["duration_ms"] == 100
    assert per_sample["stages"]["webview_finish_to_xctest_ready_observed"]["duration_ms"] == 500
    assert per_sample["stages"]["event_tap_to_after_value_observed"]["duration_ms"] == 50
    assert per_sample["app_extraction_path"] == "cache_miss"
    assert per_sample["sub_stages"]["app_zip_unzip_duration"]["duration_ms"] == 2
    assert per_sample["stages"]["swiftui_root_to_nwlistener_ready_callback"]["duration_ms"] == 10

    assert per_sample["stages"]["nwlistener_callback_to_main_state_handler"]["duration_ms"] ==
             3

    assert per_sample["stages"]["main_state_handler_to_beam_start_request"]["duration_ms"] ==
             7

    assert per_sample["sub_stages"]["nw_start_to_network_ready_callback"]["duration_ms"] == 1

    assert per_sample["sub_stages"]["network_ready_callback_to_main_handler"]["duration_ms"] ==
             3

    assert timeline["startup_substage_summary"]["app_zip_unzip_duration"]["sample_count"] == 1
    assert timeline["startup_substage_summary"]["app_zip_unzip_duration"]["median_ms"] == 2
    assert timeline["largest_startup_stage"]["name"] == "webview_finish_to_xctest_ready_observed"
    assert timeline["largest_startup_stage"]["median_ms"] == 500
    assert timeline["zero_duration_note"] =~ "not evidence of zero work"
    assert timeline["interpretation"] =~ "not Phoenix readiness"

    inferred_pid = Baseline.build_startup_timeline([Map.delete(sample, "target_pid")], events)
    assert hd(inferred_pid["per_sample"])["target_pid"] == 1234

    other_pid_events = Enum.map(events, &Map.put(&1, "pid", 9999))
    unmatched = Baseline.build_startup_timeline([sample], other_pid_events)
    assert hd(unmatched["per_sample"])["status"] == "partial"
    assert hd(unmatched["per_sample"])["missing_stage_count"] == 8

    assert hd(unmatched["per_sample"])["stages"]["beam_request_to_endpoint_url_received"][
             "status"
           ] ==
             "not_run"
  end

  test "timing log sanitizer keeps only fixed event names and bounded numeric uptime" do
    raw =
      "2026-10-05T10:11:12Z BaselineApp[1234] event=native_app_entry uptime_ms=4321 secret=private-value\n" <>
        "2026-10-05T10:11:13Z BaselineApp[1234] event=beam_start_requested uptime_ms=bad token=hidden\n" <>
        "2026-10-05T10:11:14Z BaselineApp[1234] event=unknown_timing uptime_ms=9999"

    assert Baseline.sanitize_lifecycle_logs(raw) == [
             %{
               "timestamp" => "2026-10-05T10:11:12Z",
               "pid" => 1234,
               "event" => "native_app_entry",
               "uptime_ms" => 4321
             },
             %{
               "timestamp" => "2026-10-05T10:11:13Z",
               "pid" => 1234,
               "event" => "beam_start_requested"
             }
           ]
  end

  test "missing metrics remain not_run and incomplete output cannot count as a sample" do
    partial = %{
      "sample_index" => 1,
      "launch_kind" => "initial_after_install",
      "launch_to_visible" => %{"status" => "success", "duration_ms" => 77},
      "liveview_event_round_trip" => %{"status" => "success"},
      "state_behavior" => "initial_value"
    }

    {samples, "not_run"} =
      Baseline.parse_samples(
        "BASELINE_SAMPLE_JSON:" <> (:json.encode(partial) |> IO.iodata_to_binary()),
        2
      )

    assert samples |> hd() |> get_in(["liveview_event_round_trip", "status"]) == "not_run"
    assert samples |> Enum.at(1) |> get_in(["launch_to_visible", "status"]) == "not_run"
  end

  test "lifecycle logs retain only timestamp, pid, and allowlisted static events" do
    raw =
      "2026-10-05T10:11:12Z BaselineApp[1234] event=beam_listener_ready token=private-value\n" <>
        "2026-10-05T10:11:12Z BaselineApp[1234] event=app_unzip_started uptime_ms=123456 private-value\n" <>
        "2026-10-05T10:11:13Z BaselineApp[1234] event=unrecognized private-value\n"

    records = Baseline.sanitize_lifecycle_logs(raw)

    assert records == [
             %{
               "timestamp" => "2026-10-05T10:11:12Z",
               "pid" => 1234,
               "event" => "beam_listener_ready"
             },
             %{
               "timestamp" => "2026-10-05T10:11:12Z",
               "pid" => 1234,
               "event" => "app_unzip_started",
               "uptime_ms" => 123_456
             }
           ]

    refute inspect(records) =~ "private-value"
  end

  test "lifecycle logs parse Simulator pid:thread records and retain only runtime config keys" do
    raw =
      "2026-10-05 14:34:36.901 I BaselineApp[45888:49ee5403] " <>
        "[com.example.BaselineFixture:BridgeLifecycle] " <>
        "event=runtime_config_loaded config_keys=dirty_cpu_busywait private=value\n"

    assert Baseline.sanitize_lifecycle_logs(raw) == [
             %{
               "timestamp" => "2026-10-05 14:34:36.901",
               "pid" => 45888,
               "event" => "runtime_config_loaded",
               "config_keys" => ["dirty_cpu_busywait"]
             }
           ]

    assert Baseline.sanitize_lifecycle_logs(
             "2026-10-05 14:34:36.901 I BaselineApp[45888:49ee5403] " <>
               "event=runtime_config_loaded config_keys=cookie\n"
           ) == []
  end

  test "lifecycle logs retain explicit LiveView recovery outcomes only" do
    raw =
      "2026-10-05T10:11:12Z SampleApp[1234] event=http_endpoint_ready token=private-value\n" <>
        "2026-10-05T10:11:13Z SampleApp[1234] event=liveview_channel_joined detail=private-value\n" <>
        "2026-10-05T10:11:14Z SampleApp[1234] event=liveview_reconnect_timeout detail=private-value\n"

    assert Baseline.sanitize_lifecycle_logs(raw) == [
             %{
               "timestamp" => "2026-10-05T10:11:12Z",
               "pid" => 1234,
               "event" => "http_endpoint_ready"
             },
             %{
               "timestamp" => "2026-10-05T10:11:13Z",
               "pid" => 1234,
               "event" => "liveview_channel_joined"
             },
             %{
               "timestamp" => "2026-10-05T10:11:14Z",
               "pid" => 1234,
               "event" => "liveview_reconnect_timeout"
             }
           ]
  end

  test "kept app receipt only authorizes an identical app, device, source, and measurement contract",
       context do
    keep_args = args(context) ++ ["--keep-installed"]
    assert {:ok, initial_plan} = Baseline.plan(keep_args, context.root, &lookup/1)

    assert {:ok, reuse_plan} =
             Baseline.plan(
               args(%{context | output: Path.join(context.root, "retry")}) ++
                 ["--reuse-from", Path.join(context.root, "prior-baseline.json")],
               context.root,
               &lookup/1
             )

    digest = String.duplicate("a", 64)

    receipt = %{
      "status" => "succeeded",
      "baseline" => %{
        "ownership" => %{
          "retained_by_tool" => true,
          "app_id" => @app_id,
          "device" => @device,
          "artifact_sha256" => digest
        },
        "configuration" => %{
          "measurement_contract_sha256" => Baseline.measurement_contract_hash(initial_plan),
          "source_revision" => initial_plan.source_revision,
          "build_mode" => "debug"
        }
      }
    }

    assert Baseline.reuse_receipt_matches?(receipt, reuse_plan, digest)
    refute Baseline.reuse_receipt_matches?(receipt, reuse_plan, String.duplicate("b", 64))

    changed_args =
      replace_option(
        args(%{context | output: Path.join(context.root, "changed")}),
        "--action-label",
        "Add"
      )

    assert {:ok, changed_plan} = Baseline.plan(changed_args, context.root, &lookup/1)
    refute Baseline.reuse_receipt_matches?(receipt, changed_plan, digest)

    refute Baseline.reuse_receipt_matches?(
             put_in(receipt["baseline"]["ownership"]["retained_by_tool"], false),
             reuse_plan,
             digest
           )
  end

  test "a kept install supports a repeat run without another install or app replacement",
       context do
    Process.put(:baseline_xcode_test_runs, 0)
    Process.put(:baseline_install_commands, [])
    Process.put(:baseline_commands, [])

    runner = fn command, _timeout, _max_lines, _max_bytes -> fixture_runner(command, context) end

    first_args = args(context) |> drop_option("--plan") |> Kernel.++(["--keep-installed"])
    assert {:ok, first_plan} = Baseline.plan(first_args, context.root, &lookup/1)
    first = Baseline.run(first_plan, runner)
    assert first["status"] == "succeeded"
    assert first["baseline"]["harness_calibration"]["status"] == "success"
    assert first["baseline"]["ownership"]["retained_by_tool"]

    generated_config = Process.get(:baseline_configuration_source)
    assert generated_config =~ "targetAppID = \"#{@app_id}\""
    assert generated_config =~ "readyLabel = \"LiveView ready\""
    assert generated_config =~ "responseBefore = \"0\""
    assert generated_config =~ "responseAfter = \"1\""
    assert generated_config =~ "sampleCount = 2"
    assert generated_config =~ "clockDomainProbeEnabled = false"
    refute generated_config =~ "__"

    first_receipt = Path.join(context.output, "baseline.json")
    second_output = Path.join(context.root, "repeat")

    second_args =
      args(%{context | output: second_output})
      |> drop_option("--plan")
      |> Kernel.++(["--reuse-from", first_receipt])

    assert {:ok, second_plan} = Baseline.plan(second_args, context.root, &lookup/1)
    second = Baseline.run(second_plan, runner)

    assert second["status"] == "succeeded"

    assert Enum.map(second["baseline"]["samples"], & &1["launch_kind"]) == [
             "first_launch_reuse_owned_install",
             "first_relaunch_same_install"
           ]

    install_commands = Process.get(:baseline_install_commands)
    assert length(install_commands) == 1
    assert Enum.take(hd(install_commands), 3) == ["simctl", "install", @device]
    assert List.last(hd(install_commands)) == context.app
    refute "-r" in hd(install_commands)
    assert second["observation"]["schema_version"] == 1

    assert second["baseline"]["samples"] |> hd() |> get_in(["launch_to_visible", "duration_ms"]) ==
             125

    assert second["baseline"]["samples"]
           |> hd()
           |> get_in(["liveview_event_round_trip", "duration_ms"]) == 41

    assert second["baseline"]["memory_rss"]["app"]["rss_bytes"] == 20_480_000,
           inspect({second["baseline"]["memory_rss"], Enum.map(second["steps"], & &1["name"])})

    assert second["baseline"]["environment_fingerprint"]["xcode_version"] =~ "Xcode 16.4"
    assert second["baseline"]["environment_fingerprint"]["simulator"]["udid"] == @device

    assert second["baseline"]["memory_rss"]["webkit_attributed"]["status"] == "not_run"
    assert second["baseline"]["memory_rss"]["unknown_processes"]["status"] == "not_run"
    refute Map.has_key?(second["baseline"]["memory_rss"], "total_rss_bytes")
    assert File.regular?(Path.join(second_output, "bridge-lifecycle.json"))
    lifecycle_path = Path.join(second_output, "bridge-lifecycle.json")
    lifecycle_content = File.read!(lifecycle_path)
    assert lifecycle_content =~ "beam_listener_ready"
    refute lifecycle_content =~ "private-value"

    assert second["log_ref"]["sha256"] ==
             :crypto.hash(:sha256, lifecycle_content) |> Base.encode16(case: :lower)
  end

  test "an app that predates the run is blocked before install, terminate, or uninstall",
       context do
    Process.put(:baseline_existing_app, true)
    Process.put(:baseline_commands, [])
    args = args(context) |> drop_option("--plan")
    assert {:ok, plan} = Baseline.plan(args, context.root, &lookup/1)
    runner = fn command, _timeout, _max_lines, _max_bytes -> fixture_runner(command, context) end

    result = Baseline.run(plan, runner)
    commands = Process.get(:baseline_commands)

    assert result["status"] == "blocked"
    assert result["observation"]["status"] == "blocked"

    refute Enum.any?(commands, fn command ->
             command.args[:simctl] in ["install", "terminate", "uninstall"] or
               command.args |> Enum.take(2) |> Enum.member?("install")
           end)

    assert Enum.all?(commands, fn command ->
             "install" not in command.args and "terminate" not in command.args and
               "uninstall" not in command.args
           end)
  end

  test "a UI test process failure keeps all unobserved timings and evidence not_run", context do
    Process.put(:baseline_xcode_test_failure, true)
    args = args(context) |> drop_option("--plan")
    assert {:ok, plan} = Baseline.plan(args, context.root, &lookup/1)
    runner = fn command, _timeout, _max_lines, _max_bytes -> fixture_runner(command, context) end

    result = Baseline.run(plan, runner)

    assert result["status"] == "failed"

    assert Enum.all?(result["baseline"]["samples"], fn sample ->
             sample["launch_to_visible"]["status"] == "not_run" and
               sample["liveview_event_round_trip"]["status"] == "not_run"
           end)

    assert result["baseline"]["verification"]["launch_to_visible"] == "not_run"
    assert result["baseline"]["verification"]["liveview_event_round_trip"] == "not_run"
    assert result["baseline"]["verification"]["harness_calibration"] == "not_run"
  end

  test "a passing UI test without the fixed-delay calibration fails the baseline", context do
    Process.put(:baseline_xcode_test_runs, 0)
    Process.put(:baseline_single_sample, true)
    Process.put(:baseline_skip_calibration, true)

    args = args(context) |> replace_option("--samples", "1") |> drop_option("--plan")
    assert {:ok, plan} = Baseline.plan(args, context.root, &lookup/1)
    runner = fn command, _timeout, _max_lines, _max_bytes -> fixture_runner(command, context) end

    result = Baseline.run(plan, runner)

    assert result["status"] == "failed"
    assert result["error"] =~ "fixed-delay calibration"
    assert result["baseline"]["verification"]["harness_calibration"] == "not_run"
  end

  test "the opt-in clock-domain probe is persisted and required for a successful run", context do
    Process.put(:baseline_xcode_test_runs, 0)
    Process.put(:baseline_expected_sample_count, 3)
    Process.put(:baseline_include_clock_probe, true)

    plan_args =
      args(context)
      |> replace_option("--samples", "3")
      |> drop_option("--plan")
      |> Kernel.++(["--clock-domain-probe"])

    assert {:ok, plan} = Baseline.plan(plan_args, context.root, &lookup/1)
    runner = fn command, _timeout, _max_lines, _max_bytes -> fixture_runner(command, context) end

    result = Baseline.run(plan, runner)

    assert result["status"] == "succeeded"
    assert result["baseline"]["liveview_clock_domain_probe"]["status"] == "success"
    assert result["baseline"]["liveview_clock_domain_probe"]["sample_count"] == 3

    assert result["baseline"]["liveview_clock_domain_probe"]["background_recovery"]["status"] ==
             "success"

    assert result["baseline"]["verification"]["liveview_clock_domain_probe"] == "success"

    assert Enum.any?(Process.get(:baseline_commands), fn command ->
             "-only-testing:DesktopBaselineUITests/SimulatorBaselineTests/testLiveViewClockDomainProbe" in command.args
           end)

    assert Process.get(:baseline_configuration_source) =~ "clockDomainProbeEnabled = true"
  end

  test "idle RSS verifies the same app process identity across the configured no-input wait",
       context do
    Process.put(:baseline_xcode_test_runs, 0)
    Process.put(:baseline_installed, false)
    Process.put(:baseline_commands, [])
    Process.put(:baseline_single_sample, true)

    plan_args = args(context) |> replace_option("--samples", "1") |> drop_option("--plan")
    plan_args = plan_args ++ ["--rss-idle-seconds", "60"]
    assert {:ok, plan} = Baseline.plan(plan_args, context.root, &lookup/1)
    runner = fn command, _timeout, _max_lines, _max_bytes -> fixture_runner(command, context) end

    result = Baseline.run(plan, runner)
    memory = result["baseline"]["memory_rss"]["app"]
    commands = Enum.reverse(Process.get(:baseline_commands))

    assert result["status"] == "succeeded"

    assert memory["rss_bytes"] == 20_480_000
    assert memory["idle_seconds"] == 60
    assert memory["idle_definition"] == "no_ui_input_after_launch; cpu_idle_not_established"
    assert memory["identity_verification"]["status"] == "success"
    assert memory["identity_verification"]["bundle_id"] == @app_id
    assert memory["identity_verification"]["executable_verified"]
    assert Enum.any?(commands, &(&1.executable == "/bin/sleep" and &1.args == ["60"]))

    assert Enum.any?(result["steps"], fn step ->
             step["name"] == "verify_target_bundle_absent_after_cleanup" and
               step["observed_state"] == "not_installed"
           end)
  end

  test "an exact app with no running process is relaunched for RSS and still cleans up",
       context do
    Process.put(:baseline_xcode_test_runs, 0)
    Process.put(:baseline_installed, false)
    Process.put(:baseline_single_sample, true)
    Process.put(:baseline_simctl_nothing_to_terminate, true)

    plan_args =
      args(context)
      |> replace_option("--samples", "1")
      |> drop_option("--plan")
      |> Kernel.++(["--rss-idle-seconds", "0"])

    assert {:ok, plan} = Baseline.plan(plan_args, context.root, &lookup/1)
    runner = fn command, _timeout, _max_lines, _max_bytes -> fixture_runner(command, context) end

    result = Baseline.run(plan, runner)

    assert result["status"] == "succeeded"
    assert result["baseline"]["memory_rss"]["app"]["rss_bytes"] == 20_480_000

    assert Enum.any?(result["steps"], fn step ->
             step["name"] == "terminate_before_rss_sample" and
               step["status"] == "succeeded" and step["observed_state"] == "not_running"
           end)
  end

  test "cleanup failure is preserved as a failed baseline and leaves cleanup unconfirmed",
       context do
    Process.put(:baseline_xcode_test_runs, 0)
    Process.put(:baseline_installed, false)
    Process.put(:baseline_cleanup_uninstall_failure, true)
    args = args(context) |> drop_option("--plan")
    assert {:ok, plan} = Baseline.plan(args, context.root, &lookup/1)
    runner = fn command, _timeout, _max_lines, _max_bytes -> fixture_runner(command, context) end

    result = Baseline.run(plan, runner)

    assert result["status"] == "failed"

    assert Enum.any?(result["steps"], fn step ->
             step["name"] == "verify_target_bundle_absent_after_cleanup" and
               step["status"] == "failed"
           end)
  end

  test "a blocked explicit baseline remains blocked in Observation v1" do
    result = %{
      "operation" => "baseline",
      "status" => "blocked",
      "target" => %{"os" => "ios", "device" => @device},
      "started_at" => "2026-10-05T00:00:00Z",
      "finished_at" => "2026-10-05T00:00:00Z",
      "duration_ms" => 0,
      "exit_code" => 1,
      "steps" => [],
      "artifact_ref" => nil,
      "log_ref" => nil
    }

    assert Observation.attach(result)["observation"]["status"] == "blocked"
  end

  defp args(context) do
    [
      "--os",
      "ios",
      "--device",
      @device,
      "--artifact",
      context.app,
      "--app-id",
      @app_id,
      "--build-mode",
      "debug",
      "--source-revision",
      "a1b2c3d",
      "--samples",
      "2",
      "--order",
      "initial-then-relaunch",
      "--output-dir",
      context.output,
      "--ready-label",
      "LiveView ready",
      "--action-label",
      "Increment",
      "--response-before",
      "0",
      "--response-after",
      "1",
      "--state-semantics",
      "reset_on_launch",
      "--plan"
    ]
  end

  defp lookup(name), do: "/tools/#{name}"

  defp fixture_runner(command, context) do
    Process.put(:baseline_commands, [command | Process.get(:baseline_commands, [])])

    output =
      case {Path.basename(command.executable), command.args} do
        {"plutil", ["-extract", "CFBundleIdentifier", "raw", "-o", "-", _path]} ->
          @app_id

        {"plutil", ["-extract", "CFBundleExecutable", "raw", "-o", "-", _path]} ->
          "FixtureApp"

        {"xcrun", ["simctl", "list", "devices", "--json"]} ->
          device_inventory()

        {"xcrun", ["simctl", "get_app_container", @device, app_id, "app"]} ->
          cond do
            app_id == @app_id and Process.get(:baseline_existing_app, false) -> context.app
            app_id == @app_id and Process.get(:baseline_installed, false) -> context.app
            true -> "No such file or directory: application is not installed"
          end

        {"xcrun", ["simctl", "install", @device, artifact]} ->
          Process.put(:baseline_install_commands, [
            command.args | Process.get(:baseline_install_commands, [])
          ])

          Process.put(:baseline_installed, true)

          if artifact == context.app, do: "", else: "unexpected artifact"

        {"xcrun", ["simctl", "launch", @device, @app_id]} ->
          "#{@app_id}: pid 4321"

        {"xcrun", ["simctl", "spawn", _device, "log" | _args]} ->
          "2026-10-05T10:11:12Z FixtureApp[4321] event=beam_listener_ready private-value"

        {"xcrun", ["simctl", "terminate" | _args]} ->
          if Process.get(:baseline_simctl_nothing_to_terminate, false),
            do: "found nothing to terminate",
            else: ""

        {"xcrun", ["simctl", "uninstall" | _args]} ->
          if Process.get(:baseline_cleanup_uninstall_failure, false) do
            "permission denied"
          else
            if List.last(command.args) == @app_id, do: Process.put(:baseline_installed, false)
            ""
          end

        {"ps", ["-p", "4321", "-o", "pid=", "-o", "lstart=", "-o", "command="]} ->
          "4321 Wed Oct  7 12:34:56 2026 #{Path.join(context.app, "FixtureApp")}\n"

        {"ps", ["-p", "4321", "-o", "pid=", "-o", "lstart=", "-o", "rss=", "-o", "command="]} ->
          "4321 Wed Oct  7 12:34:56 2026 20000 #{Path.join(context.app, "FixtureApp")}\n"

        {"xcodegen", ["generate"]} ->
          configuration_path =
            Path.join(command.cwd, "BaselineUITests/BaselineConfiguration.swift")

          Process.put(:baseline_configuration_source, File.read!(configuration_path))
          ""

        {"xcodebuild", ["-version"]} ->
          "Xcode 16.4\nBuild version 16F6\n"

        {"xcodebuild", ["test" | _]} ->
          run_index = Process.get(:baseline_xcode_test_runs, 0) + 1
          Process.put(:baseline_xcode_test_runs, run_index)

          if Process.get(:baseline_xcode_test_failure, false),
            do: "",
            else: successful_ui_test_output(run_index)

        {"sw_vers", ["-productVersion"]} ->
          "15.7\n"

        {"uname", ["-m"]} ->
          "arm64\n"

        _ ->
          ""
      end

    exit_code =
      cond do
        String.starts_with?(output, "No such file or directory") or output == "permission denied" ->
          1

        output == "found nothing to terminate" ->
          3

        Process.get(:baseline_xcode_test_failure, false) and
          Path.basename(command.executable) == "xcodebuild" and List.first(command.args) == "test" ->
          65

        true ->
          0
      end

    summary = %{
      "output_bytes" => byte_size(output),
      "output_lines" => length(String.split(output, "\n")),
      "truncated" => false
    }

    {:ok, exit_code, output, summary}
  end

  defp device_inventory do
    %{
      "devices" => %{
        "com.apple.CoreSimulator.SimRuntime.iOS-18-5" => [
          %{
            "udid" => @device,
            "name" => "iPhone 16 Pro",
            "deviceTypeIdentifier" => "com.apple.CoreSimulator.SimDeviceType.iPhone-16-Pro",
            "state" => "Booted",
            "isAvailable" => true
          }
        ]
      }
    }
    |> :json.encode()
    |> IO.iodata_to_binary()
  end

  defp sample_output(run_index) do
    first_kind =
      if run_index == 1, do: "initial_after_install", else: "first_launch_reuse_owned_install"

    count = Process.get(:baseline_expected_sample_count, 2)

    Enum.map(1..count, fn index ->
      %{
        "sample_index" => index,
        "launch_kind" =>
          case index do
            1 -> first_kind
            2 -> "first_relaunch_same_install"
            _ -> "subsequent_relaunch_same_install"
          end,
        "launch_to_visible" => %{
          "status" => "success",
          "duration_ms" => Enum.at([125, 88, 80], min(index - 1, 2))
        },
        "liveview_event_round_trip" => %{
          "status" => "success",
          "duration_ms" => Enum.at([41, 35, 30], min(index - 1, 2))
        },
        "state_behavior" =>
          if(index == 1,
            do: if(run_index == 1, do: "initial_value", else: "first_launch_reuse_owned_install"),
            else: "reset_on_launch"
          )
      }
    end)
    |> Enum.map(fn sample ->
      "BASELINE_SAMPLE_JSON:" <> (:json.encode(sample) |> IO.iodata_to_binary())
    end)
    |> Enum.join("\n")
  end

  defp successful_ui_test_output(run_index) do
    samples =
      if Process.get(:baseline_single_sample, false) do
        sample_output(run_index) |> String.split("\n") |> hd()
      else
        sample_output(run_index)
      end

    output =
      if Process.get(:baseline_skip_calibration, false),
        do: samples,
        else: samples <> "\n" <> calibration_output()

    if Process.get(:baseline_include_clock_probe, false) do
      output <>
        "\n" <>
        clock_probe_output(Process.get(:baseline_expected_sample_count, 2)) <>
        "\n" <> startup_recovery_output()
    else
      output
    end
  end

  defp startup_recovery_output do
    record = %{
      "status" => "success",
      "background_observed" => true,
      "foreground_observed" => true,
      "liveview_event_status" => "success",
      "server_patch_sequence" => 1
    }

    "BASELINE_RECOVERY_CHECK_JSON:" <> (:json.encode(record) |> IO.iodata_to_binary())
  end

  defp calibration_output do
    [100, 250, 500, 1_000]
    |> Enum.with_index(1)
    |> Enum.map(fn {delay, index} ->
      started = 50_000 + index * 2_000

      record = %{
        "status" => "success",
        "requested_delay_ms" => delay,
        "xctest_started_uptime_ms" => started,
        "tap_returned_uptime_ms" => started + 25,
        "app_elapsed_ms" => delay,
        "observed_uptime_ms" => started + delay + 50
      }

      "BASELINE_CALIBRATION_JSON:" <> (:json.encode(record) |> IO.iodata_to_binary())
    end)
    |> Enum.join("\n")
  end

  defp clock_probe_output(sample_count) do
    calibration = for delay <- [100, 250, 500], repetition <- 1..3, do: {delay, repetition}

    sample_records =
      for sample_index <- 1..sample_count do
        clock_probe_record("sample", 0, sample_index, 0, sample_index)
      end

    calibration_records =
      calibration
      |> Enum.with_index(sample_count + 1)
      |> Enum.map(fn {{delay, repetition}, sequence} ->
        clock_probe_record("calibration", delay, 0, repetition, sequence)
      end)

    Enum.map(sample_records ++ calibration_records, fn record ->
      "BASELINE_LIVEVIEW_PROBE_JSON:" <> (:json.encode(record) |> IO.iodata_to_binary())
    end)
    |> Enum.join("\n")
  end

  defp clock_probe_record(kind, delay, sample_index, repetition, sequence) do
    started = 100_000 + sequence * 1_000

    %{
      "status" => "success",
      "kind" => kind,
      "requested_delay_ms" => delay,
      "sample_index" => sample_index,
      "repetition" => repetition,
      "event_sequence" => sequence,
      "server_patch_sequence" => sequence,
      "browser_event_to_dom_us" => if(delay == 0, do: 60_000, else: delay * 1_000 + 60_000),
      "beam_handle_event_us" => if(delay == 0, do: 3_000, else: delay * 1_000 + 3_000),
      "xctest_tap_started_uptime_ms" => started,
      "xctest_tap_returned_uptime_ms" => started + 25,
      "xctest_dom_observed_uptime_ms" => started + 100
    }
  end

  defp replace_option(args, option, value) do
    replace_option(args, option, value, [])
  end

  defp replace_option([option, _old | rest], option, value, acc),
    do: Enum.reverse(acc) ++ [option, value | rest]

  defp replace_option([item | rest], option, value, acc),
    do: replace_option(rest, option, value, [item | acc])

  defp replace_option([], _option, _value, acc), do: Enum.reverse(acc)

  defp drop_option([option, _value | rest], option), do: rest
  defp drop_option([item | rest], option), do: [item | drop_option(rest, option)]
  defp drop_option([], _option), do: []
end
