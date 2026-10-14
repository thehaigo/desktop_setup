defmodule DesktopSetup.Devex.BaselineComparisonTest do
  use ExUnit.Case, async: false

  alias DesktopSetup.Devex.BaselineComparison

  @device "C815636D-EC97-4443-8184-A35C80BAAF30"
  @app_id "com.example.BaselineFixture"

  setup do
    root = DesktopSetup.Test.TempDir.create!("desktop-baseline-comparison-test")
    app_a = create_artifact(root, "A", "package-a")
    app_b = create_artifact(root, "B", "package-b")

    on_exit(fn -> File.rm_rf(root) end)

    {:ok, root: root, app_a: app_a, app_b: app_b, output: Path.join(root, "comparison")}
  end

  test "plan fixes an interleaved four-per-variant order and 60 second app RSS contract",
       context do
    assert {:ok, plan} =
             BaselineComparison.plan(args(context), context.root, &lookup/1, &identity/1)

    assert plan.order == ["A", "B", "B", "A", "B", "A", "A", "B"]
    assert plan.rss_idle_seconds == 60
    assert plan.baseline_a.sample_count == 1
    assert plan.baseline_b.sample_count == 1
    assert plan.baseline_a.rss_idle_seconds == 60

    assert plan.artifact_identity_a["app_zip_sha256"] !=
             plan.artifact_identity_b["app_zip_sha256"]

    assert plan.artifact_identity_a["executable_sha256"] ==
             plan.artifact_identity_b["executable_sha256"]
  end

  test "plan rejects a native executable hash change before creating output", context do
    identity_reader = fn path ->
      {:ok, result} = identity(path)

      if path == context.app_b,
        do: {:ok, Map.put(result, "executable_sha256", String.duplicate("f", 64))},
        else: {:ok, result}
    end

    assert {:error, message} =
             BaselineComparison.plan(args(context), context.root, &lookup/1, identity_reader)

    assert message =~ "native executable hashes differ"
    refute File.exists?(context.output)
  end

  test "planned result reports measurements as not run without a failure error", context do
    assert {:ok, plan} =
             BaselineComparison.plan(args(context), context.root, &lookup/1, &identity/1)

    result = plan |> BaselineComparison.planned_result()

    assert result["status"] == "planned"
    assert result["exit_code"] == 0
    assert result["error"] == :null
    assert result["comparison"]["summary"]["status"] == "not_run"
    assert result["comparison"]["trials"] == []
  end

  test "comparison CLI records all eight successful trials and exits with a complete summary",
       context do
    Process.put(:comparison_installed, false)
    Process.put(:comparison_current_artifact, nil)
    Process.put(:comparison_pid, 4_000)
    Process.put(:comparison_test_runs, 0)

    assert {:ok, plan} =
             BaselineComparison.plan(args(context), context.root, &lookup/1, &identity/1)

    result = BaselineComparison.run(plan, &fixture_runner/4)

    assert result["status"] == "succeeded"
    assert result["exit_code"] == 0
    assert result["comparison"]["summary"]["status"] == "complete"
    assert length(result["comparison"]["trials"]) == 8
    assert Enum.map(result["comparison"]["trials"], & &1["variant"]) == plan.order
    assert Enum.all?(result["comparison"]["trials"], &(&1["cleanup_status"] == "confirmed"))

    assert Enum.all?(
             result["comparison"]["trials"],
             &(&1["process_identity_verification"]["status"] == "success")
           )

    assert File.regular?(Path.join(context.output, "comparison.json"))
  end

  test "a failed first trial returns nonzero status and does not fabricate remaining samples",
       context do
    Process.put(:comparison_installed, false)
    Process.put(:comparison_current_artifact, nil)
    Process.put(:comparison_pid, 5_000)
    Process.put(:comparison_test_runs, 0)
    Process.put(:comparison_fail_test, true)

    assert {:ok, plan} =
             BaselineComparison.plan(args(context), context.root, &lookup/1, &identity/1)

    result = BaselineComparison.run(plan, &fixture_runner/4)

    assert result["status"] == "failed"
    assert result["exit_code"] == 1
    assert hd(result["comparison"]["trials"])["status"] == "failed"
    assert Enum.count(result["comparison"]["trials"], &(&1["status"] == "not_run")) == 7
    assert result["comparison"]["summary"]["status"] == "incomplete"
    assert Process.get(:comparison_test_runs) == 1
  end

  defp args(context) do
    [
      "--os",
      "ios",
      "--device",
      @device,
      "--artifact-a",
      context.app_a,
      "--artifact-b",
      context.app_b,
      "--app-id",
      @app_id,
      "--build-mode",
      "release",
      "--source-revision",
      "uncommitted",
      "--output-dir",
      context.output,
      "--rss-idle-seconds",
      "60",
      "--ready-label",
      "LiveView ready",
      "--action-label",
      "Increment",
      "--response-before",
      "0",
      "--response-after",
      "1",
      "--state-semantics",
      "not_measured"
    ]
  end

  defp lookup(name), do: "/tools/#{name}"

  defp create_artifact(root, label, app_zip_contents) do
    app = Path.join(root, "#{label}.app")
    File.mkdir_p!(app)
    File.write!(Path.join(app, "Info.plist"), "fixture plist")
    File.write!(Path.join(app, "FixtureApp"), "same-native-executable")
    File.write!(Path.join(app, "app.zip"), app_zip_contents)
    app
  end

  defp identity(path) do
    executable_path = Path.join(path, "FixtureApp")
    app_zip_path = Path.join(path, "app.zip")

    {:ok,
     %{
       "bundle_id" => @app_id,
       "executable" => "FixtureApp",
       "executable_sha256" => sha256(File.read!(executable_path)),
       "app_zip_sha256" => sha256(File.read!(app_zip_path)),
       "app_zip_size_bytes" => File.stat!(app_zip_path).size
     }}
  end

  defp sha256(binary), do: :crypto.hash(:sha256, binary) |> Base.encode16(case: :lower)

  defp fixture_runner(command, _timeout, _max_lines, _max_bytes) do
    output =
      case {Path.basename(command.executable), command.args} do
        {"plutil", ["-extract", "CFBundleIdentifier", "raw", "-o", "-", _path]} ->
          @app_id

        {"plutil", ["-extract", "CFBundleExecutable", "raw", "-o", "-", _path]} ->
          "FixtureApp"

        {"xcrun", ["simctl", "list", "devices", "--json"]} ->
          device_inventory()

        {"xcrun", ["simctl", "get_app_container", @device, app_id, "app"]} ->
          if app_id == @app_id and Process.get(:comparison_installed, false),
            do: Process.get(:comparison_current_artifact),
            else: "No such file or directory: application is not installed"

        {"xcrun", ["simctl", "install", @device, artifact]} ->
          Process.put(:comparison_installed, true)
          Process.put(:comparison_current_artifact, artifact)
          ""

        {"xcrun", ["simctl", "launch", @device, @app_id]} ->
          pid = Process.get(:comparison_pid) + 1
          Process.put(:comparison_pid, pid)
          "#{@app_id}: pid #{pid}"

        {"xcrun", ["simctl", "spawn" | _]} ->
          ""

        {"xcrun", ["simctl", "terminate" | _]} ->
          ""

        {"xcrun", ["simctl", "uninstall" | _]} ->
          Process.put(:comparison_installed, false)
          ""

        {"ps", ["-p", pid_text | _]} ->
          pid = String.to_integer(pid_text)
          executable = Path.join(Process.get(:comparison_current_artifact), "FixtureApp")
          rss = if "rss=" in command.args, do: " 20000", else: ""
          "#{pid} Wed Oct  7 12:34:56 2026#{rss} #{executable}\n"

        {"xcodegen", ["generate"]} ->
          ""

        {"xcodebuild", ["-version"]} ->
          "Xcode 16.4\nBuild version 16F6\n"

        {"xcodebuild", ["test" | _]} ->
          Process.put(:comparison_test_runs, Process.get(:comparison_test_runs, 0) + 1)

          if Process.get(:comparison_fail_test, false),
            do: "",
            else: sample_output() <> "\n" <> calibration_output()

        {"sw_vers", ["-productVersion"]} ->
          "15.7\n"

        {"uname", ["-m"]} ->
          "arm64\n"

        _ ->
          ""
      end

    exit_code =
      cond do
        String.starts_with?(output, "No such file or directory") ->
          1

        Process.get(:comparison_fail_test, false) and
          Path.basename(command.executable) == "xcodebuild" and List.first(command.args) == "test" ->
          65

        true ->
          0
      end

    {:ok, exit_code, output, %{"truncated" => false}}
  end

  defp device_inventory do
    %{
      "devices" => %{
        "iOS" => [
          %{
            "udid" => @device,
            "name" => "iPhone 16 Pro",
            "state" => "Booted",
            "isAvailable" => true
          }
        ]
      }
    }
    |> :json.encode()
    |> IO.iodata_to_binary()
  end

  defp sample_output do
    %{
      "sample_index" => 1,
      "launch_kind" => "initial_after_install",
      "launch_to_visible" => %{"status" => "success", "duration_ms" => 120},
      "liveview_event_round_trip" => %{"status" => "success", "duration_ms" => 40},
      "state_behavior" => "initial_value"
    }
    |> then(&("BASELINE_SAMPLE_JSON:" <> (:json.encode(&1) |> IO.iodata_to_binary())))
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
end
