defmodule DesktopSetup.Devex.LogsTest do
  use ExUnit.Case, async: true

  alias DesktopSetup.Devex.Logs

  test "Android plan requires an explicit device and app PID and targets only that process" do
    root = host_project_fixture!()
    on_exit(fn -> File.rm_rf!(root) end)

    assert {:ok, plan} =
             Logs.plan(
               [
                 "--os",
                 "android",
                 "--device",
                 "emulator-5554",
                 "--pid",
                 "4321",
                 "--lines",
                 "75",
                 "--plan"
               ],
               root,
               &fake_executable/1
             )

    assert plan.plan_only
    assert plan.device == "emulator-5554"
    assert plan.lines == 75
    assert plan.max_bytes == 1_048_576
    assert plan.timeout_seconds == 30
    assert plan.source == "android.logcat"
    assert plan.command.executable == "/fixture/adb"

    assert plan.command.args == [
             "-s",
             "emulator-5554",
             "logcat",
             "-d",
             "-v",
             "threadtime",
             "--pid=4321",
             "-t",
             "75"
           ]
  end

  test "iOS plan filters unified logs by the app process and explicit simulator ID" do
    root = host_project_fixture!()
    on_exit(fn -> File.rm_rf!(root) end)

    assert {:ok, plan} =
             Logs.plan(
               [
                 "--os",
                 "ios",
                 "--device",
                 "AAAA-BBBB",
                 "--process",
                 "TaskFixture",
                 "--plan"
               ],
               root,
               &fake_executable/1
             )

    assert plan.source == "ios.simulator-unified-log"
    assert plan.process == "TaskFixture"
    assert plan.lines == 1000
    assert plan.max_bytes == 1_048_576
    assert plan.command.executable == "/fixture/xcrun"
    assert Enum.take(plan.command.args, 3) == ["simctl", "spawn", "AAAA-BBBB"]
    assert Enum.at(plan.command.args, -1) == ~s(process == "TaskFixture")
  end

  test "iOS plan can narrow unified logs by a validated subsystem and category" do
    root = host_project_fixture!()
    on_exit(fn -> File.rm_rf!(root) end)

    assert {:ok, plan} =
             Logs.plan(
               [
                 "--os",
                 "ios",
                 "--device",
                 "AAAA-BBBB",
                 "--process",
                 "TaskFixture",
                 "--subsystem",
                 "com.example.TaskFixture",
                 "--category",
                 "BridgeLifecycle",
                 "--plan"
               ],
               root,
               &fake_executable/1
             )

    assert plan.subsystem == "com.example.TaskFixture"
    assert plan.category == "BridgeLifecycle"

    assert Enum.at(plan.command.args, -1) ==
             ~s(process == "TaskFixture" AND subsystem == "com.example.TaskFixture" AND category == "BridgeLifecycle")

    assert {:error, message} =
             Logs.plan(
               [
                 "--os",
                 "ios",
                 "--device",
                 "AAAA-BBBB",
                 "--process",
                 "TaskFixture",
                 "--subsystem",
                 "bad\" OR process == \"*"
               ],
               root,
               &fake_executable/1
             )

    assert message =~ "--subsystem must be"
  end

  test "line and byte caps apply to both platforms and appear in the planned result" do
    root = host_project_fixture!()
    on_exit(fn -> File.rm_rf!(root) end)

    assert {:ok, ios_plan} =
             Logs.plan(
               [
                 "--os",
                 "ios",
                 "--device",
                 "AAAA-BBBB",
                 "--process",
                 "TaskFixture",
                 "--lines",
                 "12",
                 "--max-bytes",
                 "512"
               ],
               root,
               &fake_executable/1
             )

    planned = Logs.planned_result(ios_plan)
    assert planned["output_limits"] == %{"max_lines" => 12, "max_bytes" => 512}
    assert planned["timeout_seconds"] == 30
    assert planned["output_mode"] == "sanitized"
    assert is_nil(planned["log_source_metadata"]["pid_filter"])

    assert {:error, message} =
             Logs.plan(
               [
                 "--os",
                 "ios",
                 "--device",
                 "AAAA-BBBB",
                 "--process",
                 "TaskFixture",
                 "--lines",
                 "100001"
               ],
               root,
               &fake_executable/1
             )

    assert message =~ "--lines must be between"

    assert {:error, message} =
             Logs.plan(
               ["--os", "android", "--device", "fixture", "--pid", "1", "--max-bytes", "1048577"],
               root,
               &fake_executable/1
             )

    assert message =~ "--max-bytes must be between"
  end

  test "rejects missing, duplicated, mismatched, and malformed device options" do
    root = host_project_fixture!()
    on_exit(fn -> File.rm_rf!(root) end)

    assert {:error, message} = Logs.plan([], root, &fake_executable/1)
    assert message =~ "--os ios or --os android"

    assert {:error, _} =
             Logs.plan(["--os", "android", "--device", "fixture"], root, &fake_executable/1)

    assert {:error, _} =
             Logs.plan(
               ["--os", "ios", "--device", "fixture", "--pid", "1"],
               root,
               &fake_executable/1
             )

    assert {:error, message} =
             Logs.plan(["--os", "ios", "--device", "fixture"], root, &fake_executable/1)

    assert message =~ "--process"

    assert {:error, _} =
             Logs.plan(
               ["--os", "ios", "--device", "fixture", "--process", "App Name"],
               root,
               &fake_executable/1
             )

    assert {:error, _} =
             Logs.plan(
               ["--os", "android", "--device", "fixture", "--pid", "1", "--device", "other"],
               root,
               &fake_executable/1
             )

    assert {:error, _} =
             Logs.plan(
               ["--os", "android", "--device", "fixture id", "--pid", "1"],
               root,
               &fake_executable/1
             )
  end

  test "marks command status and timeout without returning log contents in JSON" do
    root = host_project_fixture!()
    on_exit(fn -> File.rm_rf!(root) end)

    assert {:ok, plan} =
             Logs.plan(
               ["--os", "android", "--device", "fixture", "--pid", "4321"],
               root,
               &fake_executable/1
             )

    success =
      Logs.run(plan, fn command, 30 ->
        assert command == plan.command
        {:ok, 0}
      end)

    bounded =
      Logs.run(plan, fn _command, 30, 1000, 1_048_576 ->
        {:ok, 0, %{"output_bytes" => 18, "output_lines" => 2, "truncated" => false}}
      end)

    timed_out = Logs.run(plan, fn _command, _timeout -> {:error, :timeout} end)

    assert success["status"] == "succeeded"
    assert success["exit_code"] == 0
    assert success["log_ref"] == :null
    assert success["artifact_ref"] == :null

    assert bounded["output_summary"] == %{
             "output_bytes" => 18,
             "output_lines" => 2,
             "truncated" => false
           }

    assert timed_out["status"] == "timed_out"
    assert timed_out["exit_code"] == 124

    json = success |> :json.encode() |> IO.iodata_to_binary()
    assert json =~ "\"log_ref\":null"
    refute json =~ "fixture log content"
  end

  test "reports a missing local command without querying a target" do
    root = host_project_fixture!()
    on_exit(fn -> File.rm_rf!(root) end)

    assert {:error, message} =
             Logs.plan(
               ["--os", "android", "--device", "fixture", "--pid", "1"],
               root,
               fn _name -> nil end
             )

    assert message =~ "adb"
  end

  defp fake_executable("adb"), do: "/fixture/adb"
  defp fake_executable("xcrun"), do: "/fixture/xcrun"

  defp host_project_fixture! do
    root = DesktopSetup.Test.TempDir.create!("desktop-logs")

    File.write!(
      Path.join(root, "mix.exs"),
      """
      defmodule TaskFixture.MixProject do
        use Mix.Project
        def project, do: [app: :task_fixture, version: "0.1.0"]
      end
      """
    )

    root
  end
end
