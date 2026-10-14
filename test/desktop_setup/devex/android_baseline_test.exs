defmodule DesktopSetup.Devex.AndroidBaselineTest do
  use ExUnit.Case, async: false

  alias DesktopSetup.Devex.{AndroidBaseline, Baseline, Observation}

  @serial "emulator-5554"
  @other_serial "device-other"
  @package "com.example.androidbaseline"

  setup do
    root = DesktopSetup.Test.TempDir.create!("desktop-android-baseline")

    File.mkdir_p!(root)
    apk = Path.join(root, "fixture.apk")
    File.write!(apk, "fake-apk-binary")

    on_exit(fn -> File.rm_rf(root) end)
    {:ok, root: root, apk: apk}
  end

  test "plan uses the Observation v1 schema and leaves every measurement not_run", context do
    args = args(context) ++ ["--plan"]
    assert {:ok, plan} = Baseline.plan(args, context.root, &lookup/1)
    result = plan |> Baseline.planned_result() |> Observation.attach()

    assert result["status"] == "planned"
    assert result["target"] == %{"os" => "android", "device" => @serial}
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
    assert result["baseline"]["static_logs"]["status"] == "not_run"
    refute Map.has_key?(result["baseline"]["memory_rss"], "total_rss_bytes")
  end

  test "plan rejects identical response-before and response-after labels", context do
    invalid_args = replace_option(args(context), "--response-after", "0")

    assert {:error, message} = Baseline.plan(invalid_args, context.root, &lookup/1)
    assert message =~ "must be different visible labels"
  end

  test "retries a transient UI hierarchy failure within the readiness deadline", context do
    Process.put(:android_baseline_commands, [])
    Process.put(:android_baseline_value, "0")
    Process.put(:android_baseline_pid, 4101)
    Process.put(:android_baseline_launches, 0)
    Process.put(:android_baseline_calls, [])
    Process.put(:android_baseline_fail_hierarchy_once, true)

    result = run_baseline(context, &success_runner/4)

    assert result["status"] == "succeeded"
    assert Process.get(:android_baseline_hierarchy_failed_once)
  end

  test "two samples measure accessible readiness and visible event response on the chosen target",
       context do
    Process.put(:android_baseline_commands, [])
    Process.put(:android_baseline_value, "0")
    Process.put(:android_baseline_pid, 4101)
    Process.put(:android_baseline_launches, 0)
    Process.put(:android_baseline_calls, [])
    Process.put(:android_baseline_slow_cleanup, true)

    result = run_baseline(context, &success_runner/4)
    commands = Process.get(:android_baseline_commands)

    assert result["status"] == "succeeded"
    assert result["observation"]["schema_version"] == 1
    assert result["observation"]["status"] == "success"

    assert Enum.map(result["baseline"]["samples"], & &1["launch_kind"]) == [
             "initial_after_install",
             "relaunch_same_install"
           ]

    assert Enum.all?(result["baseline"]["samples"], fn sample ->
             sample["launch_to_visible"]["status"] == "success" and
               is_integer(sample["launch_to_visible"]["duration_ms"]) and
               sample["liveview_event_round_trip"]["status"] == "success" and
               is_integer(sample["liveview_event_round_trip"]["duration_ms"])
           end)

    assert Enum.at(result["baseline"]["samples"], 1)["state_behavior"] == "reset_on_launch"
    assert result["baseline"]["memory_rss"]["app"]["rss_bytes"] == 12_641_280
    assert result["baseline"]["memory_rss"]["app"]["sample_count"] == 2
    assert result["baseline"]["memory_rss"]["webkit_attributed"]["status"] == "not_run"
    assert result["baseline"]["memory_rss"]["unknown_processes"]["status"] == "not_run"
    assert result["baseline"]["static_logs"]["status"] == "success"
    assert File.regular?(Path.join(context.root, "result/bridge-lifecycle.json"))

    log_content = File.read!(Path.join(context.root, "result/bridge-lifecycle.json"))
    assert log_content =~ "beam_listener_ready"
    refute log_content =~ "private-cookie-value"

    refute Enum.any?(commands, fn {executable, argv} ->
             Path.basename(executable) == "adb" and
               argv != ["devices", "-l"] and Enum.take(argv, 2) != ["-s", @serial]
           end)

    assert Enum.any?(commands, fn {_exe, argv} ->
             argv == ["-s", @serial, "shell", "input", "tap", "50", "25"]
           end)

    assert Enum.any?(commands, fn {_exe, argv} ->
             argv == ["-s", @serial, "uninstall", @package]
           end)

    cleanup_caps = result["baseline"]["configuration"]["command_budgets_ms"]
    assert cleanup_caps["measurement_deadline"] == 420_000
    assert cleanup_caps["ui_hierarchy_file_removal_grace_after_measurement"] == 5_000
    assert cleanup_caps["run_owned_app_cleanup_total"] == 30_000
    assert cleanup_caps["run_owned_app_cleanup_command_max"] == 10_000

    calls = Process.get(:android_baseline_calls)

    assert Enum.all?(calls, fn %{args: argv, timeout_seconds: timeout} ->
             cond do
               "rm" in argv -> timeout <= 5
               "uninstall" in argv -> timeout <= 10
               true -> true
             end
           end)

    measured_cleanup =
      result["steps"]
      |> Enum.filter(
        &(&1["name"] == "cleanup_force_stop_run_owned_app" or
            &1["name"] == "cleanup_uninstall_run_owned_app")
      )

    assert Enum.all?(measured_cleanup, &(&1["duration_ms"] >= 20))
    assert Enum.all?(measured_cleanup, &(&1["timeout_seconds"] <= 10))
    assert result["duration_ms"] >= Enum.sum(Enum.map(measured_cleanup, & &1["duration_ms"]))

    refute Enum.any?(commands, fn {_exe, argv} -> "-r" in argv end)
  end

  test "app cleanup skips the uninstall command when less than one second remains", context do
    Process.put(:android_baseline_commands, [])
    Process.put(:android_baseline_value, "0")
    Process.put(:android_baseline_pid, 4101)
    Process.put(:android_baseline_launches, 0)
    Process.put(:android_baseline_calls, [])
    Process.put(:android_baseline_cleanup_clock_ms, 0)

    cleanup_clock = fn -> Process.get(:android_baseline_cleanup_clock_ms) end

    runner = fn command, timeout, max_lines, max_bytes ->
      result = success_runner(command, timeout, max_lines, max_bytes)

      if command.args == ["-s", @serial, "shell", "am", "force-stop", @package] and
           Process.get(:android_baseline_launches) == 2 do
        # Leave 999 ms in the shared 30-second cleanup budget for uninstall.
        Process.put(:android_baseline_cleanup_clock_ms, 29_001)
      end

      result
    end

    result = run_baseline(context, runner, cleanup_clock)
    commands = Process.get(:android_baseline_commands)
    uninstall = Enum.find(result["steps"], &(&1["name"] == "cleanup_uninstall_run_owned_app"))

    assert result["status"] == "failed"

    assert Enum.all?(result["baseline"]["samples"], fn sample ->
             sample["launch_to_visible"]["status"] == "success" and
               sample["liveview_event_round_trip"]["status"] == "success"
           end)

    assert uninstall["status"] == "timed_out"
    assert uninstall["timeout_seconds"] == 1
    assert uninstall["error"] =~ "less than one second remained"

    assert Enum.any?(commands, fn {_exe, argv} -> "force-stop" in argv end)
    refute Enum.any?(commands, fn {_exe, argv} -> "uninstall" in argv end)
  end

  test "an installed package is blocked without stop, replacement, or uninstall", context do
    Process.put(:android_baseline_installed, true)
    Process.put(:android_baseline_commands, [])

    result = run_baseline(context, &success_runner/4)
    commands = Process.get(:android_baseline_commands)

    assert result["status"] == "blocked"
    assert result["observation"]["status"] == "blocked"
    refute mutation?(commands)
  end

  test "a missing or unauthorized explicit target blocks before package operations", context do
    Process.put(:android_baseline_commands, [])

    Process.put(
      :android_baseline_inventory,
      "List of devices attached\nother-serial device product:pixel\n"
    )

    result = run_baseline(context, &success_runner/4)
    commands = Process.get(:android_baseline_commands)

    assert result["status"] == "blocked"
    assert result["error"] =~ "explicit ADB target was not found"
    refute mutation?(commands)

    refute Enum.any?(commands, fn {_exe, argv} ->
             "shell" in argv and "pm" in argv
           end)
  end

  test "duplicate selected serials are ambiguous even when another device is available",
       context do
    Process.put(:android_baseline_commands, [])

    Process.put(
      :android_baseline_inventory,
      "List of devices attached\n#{@serial} device product:first\n#{@serial} device product:second\n#{@other_serial} device\n"
    )

    result = run_baseline(context, &success_runner/4)
    commands = Process.get(:android_baseline_commands)

    assert result["status"] == "blocked"
    assert result["error"] =~ "appears more than once"
    refute mutation?(commands)
  end

  test "install timeout never claims ownership or removes an app with unknown install outcome",
       context do
    Process.put(:android_baseline_commands, [])
    Process.put(:android_baseline_timeout_install, true)

    result = run_baseline(context, &success_runner/4)
    commands = Process.get(:android_baseline_commands)

    assert result["status"] == "failed"
    assert result["observation"]["failure_kind"] == "timeout"

    assert result["baseline"]["samples"] |> hd() |> get_in(["launch_to_visible", "status"]) ==
             "not_run"

    refute Enum.any?(commands, fn {_exe, argv} ->
             "uninstall" in argv or "force-stop" in argv
           end)
  end

  test "truncated install output has unknown ownership and never triggers cleanup", context do
    Process.put(:android_baseline_commands, [])

    result = run_baseline(context, &truncated_install_runner/4)
    commands = Process.get(:android_baseline_commands)
    install_step = Enum.find(result["steps"], &(&1["name"] == "install_without_replace"))

    assert result["status"] == "failed"
    assert result["error"] =~ "outcome is unknown"
    assert install_step["status"] == "unknown_outcome"

    refute Enum.any?(commands, fn {_exe, argv} ->
             "uninstall" in argv or "force-stop" in argv
           end)
  end

  test "an already visible response-after label cannot count as a successful event", context do
    Process.put(:android_baseline_commands, [])
    Process.put(:android_baseline_value, "0")
    Process.put(:android_baseline_launches, 0)
    Process.put(:android_baseline_show_after, true)

    result = run_baseline(context, &success_runner/4)
    commands = Process.get(:android_baseline_commands)

    assert result["status"] == "failed"

    assert hd(result["baseline"]["samples"])["failure"] =~
             "already visible before the action tap"

    assert hd(result["baseline"]["samples"])["liveview_event_round_trip"]["status"] == "not_run"
    refute Enum.any?(commands, fn {_exe, argv} -> "tap" in argv end)
  end

  test "a post-install launch timeout is bounded and cleans only the owned target package",
       context do
    Process.put(:android_baseline_commands, [])
    Process.put(:android_baseline_timeout_launch, true)

    result = run_baseline(context, &success_runner/4)
    commands = Process.get(:android_baseline_commands)

    assert result["status"] == "failed"
    assert result["observation"]["failure_kind"] == "timeout"

    assert result["baseline"]["samples"] |> hd() |> get_in(["launch_to_visible", "status"]) ==
             "not_run"

    assert Enum.any?(commands, fn {_exe, argv} ->
             argv == ["-s", @serial, "uninstall", @package]
           end)

    assert Enum.any?(commands, fn {_exe, argv} ->
             argv == ["-s", @serial, "shell", "am", "force-stop", @package]
           end)
  end

  test "hierarchy parser and log sanitizer preserve only expected static fields" do
    xml = """
    <hierarchy><node text="LiveView ready" clickable="false" bounds="[0,0][100,30]" />
    <node text="Increment" clickable="true" bounds="[0,30][100,80]" /></hierarchy>
    """

    assert {:ok, [%{"text" => "LiveView ready"}, %{"text" => "Increment", "clickable" => true}]} =
             AndroidBaseline.parse_hierarchy(xml)

    raw =
      "2026-10-05 10:11:12.123 4101 4101 I BridgeLifecycle: event=beam_listener_ready private-cookie-value\n" <>
        "2026-10-05 10:11:13.123 4101 4101 I BridgeLifecycle: event=unknown private-cookie-value\n" <>
        "2026-10-05 10:11:14.123 9999 9999 I BridgeLifecycle: event=beam_listener_ready"

    assert AndroidBaseline.sanitize_lifecycle_logs(raw, 4101) == [
             %{
               "timestamp" => "2026-10-05 10:11:12.123",
               "pid" => 4101,
               "event" => "beam_listener_ready"
             }
           ]
  end

  defp run_baseline(context, runner, cleanup_clock \\ nil) do
    args = args(context) |> Enum.reject(&(&1 == "--plan"))
    assert {:ok, plan} = Baseline.plan(args, context.root, &lookup/1)

    result =
      if is_function(cleanup_clock, 0),
        do: AndroidBaseline.run_with_cleanup_clock(plan, runner, cleanup_clock),
        else: Baseline.run(plan, runner)

    Observation.attach(result)
  end

  defp args(context) do
    [
      "--os",
      "android",
      "--device",
      @serial,
      "--artifact",
      context.apk,
      "--app-id",
      @package,
      "--build-mode",
      "debug",
      "--source-revision",
      "a1b2c3d",
      "--samples",
      "2",
      "--order",
      "initial-then-relaunch",
      "--output-dir",
      Path.join(context.root, "result"),
      "--ready-label",
      "LiveView ready",
      "--action-label",
      "Increment",
      "--response-before",
      "0",
      "--response-after",
      "1",
      "--state-semantics",
      "reset_on_launch"
    ]
  end

  defp lookup("adb"), do: "/tools/adb"
  defp lookup("aapt"), do: "/tools/aapt"
  defp lookup(_), do: nil

  defp mutation?(commands) do
    Enum.any?(commands, fn {_exe, argv} ->
      Enum.any?(argv, &(&1 in ["install", "uninstall", "force-stop", "start", "tap"]))
    end)
  end

  defp success_runner(command, timeout, _max_lines, _max_bytes) do
    fake_started = System.monotonic_time(:millisecond)

    Process.put(
      :android_baseline_commands,
      [{command.executable, command.args} | Process.get(:android_baseline_commands, [])]
    )

    {status, output} =
      case {Path.basename(command.executable), command.args} do
        {"aapt", ["dump", "badging", _apk]} ->
          {0,
           "package: name='#{@package}' versionCode='1' versionName='1.0'\n" <>
             "launchable-activity: name='.MainActivity' label='Fixture'\n"}

        {"adb", ["devices", "-l"]} ->
          {0,
           Process.get(
             :android_baseline_inventory,
             "List of devices attached\n#{@serial} device product:pixel\n#{@other_serial} device product:other\n"
           )}

        {"adb", ["-s", @serial, "shell", "pm", "list", "packages", @package]} ->
          if Process.get(:android_baseline_installed, false),
            do: {0, "package:#{@package}\n"},
            else: {0, ""}

        {"adb", ["-s", @serial, "install", _apk]} ->
          if Process.get(:android_baseline_timeout_install, false),
            do: {:timeout, ""},
            else: {0, "Success\n"}

        {"adb", ["-s", @serial, "shell", "am", "force-stop", @package]} ->
          {0, ""}

        {"adb", ["-s", @serial, "shell", "am", "start", "-W", "-n", component]} ->
          launches = Process.get(:android_baseline_launches, 0) + 1
          Process.put(:android_baseline_launches, launches)
          Process.put(:android_baseline_value, "0")
          Process.put(:android_baseline_pid, 4100 + launches)

          if Process.get(:android_baseline_timeout_launch, false),
            do: {:timeout, ""},
            else: {0, "Starting: Intent { cmp=#{component} }\nStatus: ok\n"}

        {"adb", ["-s", @serial, "shell", "uiautomator", "dump", "--compressed", _path]} ->
          if Process.get(:android_baseline_fail_hierarchy_once, false) and
               not Process.get(:android_baseline_hierarchy_failed_once, false) do
            Process.put(:android_baseline_hierarchy_failed_once, true)
            {1, "uiautomator temporarily unavailable\n"}
          else
            {0, "UI hierchary dumped to: fixture.xml\n"}
          end

        {"adb", ["-s", @serial, "shell", "cat", "/sdcard/desktop-baseline-" <> _]} ->
          {0,
           hierarchy_xml(
             Process.get(:android_baseline_value, "0"),
             Process.get(:android_baseline_show_after, false)
           )}

        {"adb", ["-s", @serial, "shell", "rm", "-f", _path]} ->
          {0, ""}

        {"adb", ["-s", @serial, "shell", "input", "tap", _x, _y]} ->
          Process.put(:android_baseline_value, "1")
          {0, ""}

        {"adb", ["-s", @serial, "shell", "ps", "-A", "-o", "PID,NAME"]} ->
          pid = Process.get(:android_baseline_pid, 4101)
          {0, "PID NAME\n#{pid} #{@package}\n#{pid + 1} #{@package}:service\n"}

        {"adb", ["-s", @serial, "shell", "cat", _path]} ->
          {0, "Name:\ttest\nVmRSS:\t12345 kB\n"}

        {"adb", ["-s", @serial, "logcat" | _]} ->
          pid = Process.get(:android_baseline_pid, 4101)

          {0,
           "2026-10-05 10:11:12.123 #{pid} #{pid} I BridgeLifecycle: " <>
             "event=beam_listener_ready private-cookie-value\n"}

        {"adb", ["-s", @serial, "uninstall", @package]} ->
          {0, "Success\n"}

        {"adb", [_serial | _]} ->
          {0, ""}

        _ ->
          {1, "unexpected fixture command\n"}
      end

    if Process.get(:android_baseline_slow_cleanup, false) and
         fake_cleanup_command?(command.args) do
      Process.sleep(25)
    end

    elapsed_ms = max(System.monotonic_time(:millisecond) - fake_started, 0)

    Process.put(
      :android_baseline_calls,
      [
        %{args: command.args, timeout_seconds: timeout, elapsed_ms: elapsed_ms}
        | Process.get(:android_baseline_calls, [])
      ]
    )

    case status do
      :timeout -> {:error, :timeout, output, %{"truncated" => false}}
      code -> {:ok, code, output, %{"truncated" => false}}
    end
  end

  defp truncated_install_runner(command, timeout, max_lines, max_bytes) do
    case command.args do
      ["-s", @serial, "install", _apk] ->
        Process.put(
          :android_baseline_commands,
          [{command.executable, command.args} | Process.get(:android_baseline_commands, [])]
        )

        Process.put(
          :android_baseline_calls,
          [
            %{args: command.args, timeout_seconds: timeout, elapsed_ms: 0}
            | Process.get(:android_baseline_calls, [])
          ]
        )

        {:ok, 0, "Success\n", %{"truncated" => true}}

      _ ->
        success_runner(command, timeout, max_lines, max_bytes)
    end
  end

  defp replace_option([option, _value | rest], option, value), do: [option, value | rest]

  defp replace_option([head | rest], option, value),
    do: [head | replace_option(rest, option, value)]

  defp replace_option([], _option, _value), do: []

  defp fake_cleanup_command?(args),
    do: "rm" in args or "uninstall" in args or "force-stop" in args

  defp hierarchy_xml(value, show_after?) do
    after_node =
      if show_after?,
        do: "<node text=\"1\" content-desc=\"\" clickable=\"false\" bounds=\"[0,60][100,90]\" />",
        else: ""

    "<hierarchy>" <>
      "<node text=\"LiveView ready\" content-desc=\"\" clickable=\"false\" bounds=\"[0,0][100,30]\" />" <>
      "<node text=\"#{value}\" content-desc=\"\" clickable=\"false\" bounds=\"[0,30][100,60]\" />" <>
      after_node <>
      "<node text=\"Increment\" content-desc=\"\" clickable=\"true\" bounds=\"[0,0][100,50]\" />" <>
      "</hierarchy>"
  end
end
