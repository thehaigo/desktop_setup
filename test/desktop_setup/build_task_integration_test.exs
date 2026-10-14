defmodule DesktopSetup.BuildTaskIntegrationTest do
  use ExUnit.Case, async: true

  @moduletag timeout: 30_000

  test "Mix task emits JSON, propagates success/failure, times out, and restores the prior bundle" do
    root = host_project_fixture!()
    on_exit(fn -> File.rm_rf!(root) end)
    ios_dir = Path.join(root, "native/ios")
    app_dir = Path.join(ios_dir, "TaskFixture")
    artifact_path = Path.join(app_dir, "app.zip")
    script_path = Path.join(ios_dir, "run_mix")
    File.mkdir_p!(app_dir)

    write_script!(
      script_path,
      "mkdir -p TaskFixture\nprintf 'fresh bundle' > TaskFixture/app.zip\n"
    )

    {success_output, 0} = run_mix_task(root, ["--os", "ios"])
    success = decode_task_result!(success_output)
    {physical_root, 0} = System.cmd("/bin/pwd", ["-P"], cd: root)

    expected_artifact_path =
      Path.join(String.trim(physical_root), "native/ios/TaskFixture/app.zip")

    assert success["status"] == "succeeded"
    assert success["exit_code"] == 0
    assert success["artifact_ref"] == %{"path" => expected_artifact_path}
    assert success["observation"]["mode"] == "actual"
    assert success["observation"]["status"] == "success"
    assert hd(success["observation"]["artifact_refs"])["hash_status"] == "verified"
    assert File.read!(artifact_path) == "fresh bundle"

    File.write!(artifact_path, "preserved bundle")
    write_script!(script_path, "exit 17\n")

    {failure_output, 1} = run_mix_task(root, ["--os", "ios"])
    failure = decode_task_result!(failure_output)

    assert failure["status"] == "failed"
    assert failure["exit_code"] == 17
    assert failure["observation"]["status"] == "failure"
    assert failure["observation"]["exit_code"] == 17
    assert get_in(failure, ["steps", Access.at(0), "exit_code"]) == 17
    assert File.read!(artifact_path) == "preserved bundle"

    write_script!(script_path, "sleep 20\n")

    {timeout_output, 1} = run_mix_task(root, ["--os", "ios", "--timeout-seconds", "1"])
    timed_out = decode_task_result!(timeout_output)

    assert timed_out["status"] == "timed_out"
    assert timed_out["exit_code"] == 124
    assert timed_out["observation"]["status"] == "failure"
    assert timed_out["observation"]["failure_kind"] == "timeout"
    assert File.read!(artifact_path) == "preserved bundle"
  end

  test "desktop.build --plan reports not_run and never executes the release script" do
    root = host_project_fixture!()
    on_exit(fn -> File.rm_rf!(root) end)
    marker = Path.join(root, "script-ran")
    create_dir = Path.join(root, "native/ios")
    app_dir = Path.join(create_dir, "TaskFixture")
    script_path = Path.join(create_dir, "run_mix")
    File.mkdir_p!(app_dir)
    write_script!(script_path, "touch #{marker}\nprintf 'bundle' > TaskFixture/app.zip\n")

    {output, 0} = run_mix_task(root, ["--os", "ios", "--plan"])
    result = decode_task_result!(output)

    assert result["status"] == "planned"
    assert result["observation"]["mode"] == "plan"
    assert result["observation"]["status"] == "not_run"
    assert Enum.all?(result["observation"]["steps"], &(&1["status"] == "not_run"))
    assert Enum.all?(result["observation"]["verification_evidence"], &(&1["status"] == "not_run"))
    refute File.exists?(marker)
    refute inspect(result["observation"]["artifact_refs"]) =~ "sha256"
  end

  test "desktop.logs plan emits the explicit adb command without contacting a device" do
    tool_dir = DesktopSetup.Test.TempDir.create!("desktop-logs-tools")
    on_exit(fn -> File.rm_rf!(tool_dir) end)
    adb = Path.join(tool_dir, "adb")
    fake_executable!(adb)
    mix = System.find_executable("mix")
    assert is_binary(mix)

    {output, 0} =
      System.cmd(
        mix,
        [
          "desktop.logs",
          "--os",
          "android",
          "--device",
          "fixture-serial",
          "--pid",
          "1234",
          "--plan"
        ],
        cd: File.cwd!(),
        env: [
          {"MIX_ENV", "dev"},
          {"PATH", tool_dir <> ":" <> System.get_env("PATH", "")}
        ],
        stderr_to_stdout: true
      )

    result = decode_task_result!(output)
    assert result["operation"] == "logs"
    assert result["status"] == "planned"
    assert result["observation"]["mode"] == "plan"
    assert result["observation"]["status"] == "not_run"
    assert Enum.all?(result["observation"]["steps"], &(&1["status"] == "not_run"))
    assert result["target"] == %{"os" => "android", "device" => "fixture-serial"}

    assert result["command"] == [
             adb,
             "-s",
             "fixture-serial",
             "logcat",
             "-d",
             "-v",
             "threadtime",
             "--pid=1234",
             "-t",
             "1000"
           ]
  end

  test "desktop.logs retrieves bounded logs through fake adb and fake xcrun" do
    root = host_project_fixture!()
    on_exit(fn -> File.rm_rf!(root) end)

    tool_dir = Path.join(root, "fake tools")
    File.mkdir_p!(tool_dir)
    adb = Path.join(tool_dir, "adb")
    xcrun = Path.join(tool_dir, "xcrun")
    args_file = Path.join(root, "target-args")
    continued_marker = Path.join(root, "log-child-continued")

    output_script =
      "printf '%s\\n' \"$@\" > \"$TASK_LOG_ARGS\"\n" <>
        "if [ \"$1\" = simctl ]; then printf '1234567\\n'; else printf '10-07 19:54:37.123 1234 4321 D BEAM: token=fixture-secret-value\\n10-07 19:54:38.123 1234 4321 D BEAM: fixture-line-two\\n'; fi\n" <>
        "(sleep 0.4; printf 'fixture-line-three\\n'; touch \"$TASK_LOG_CONTINUED\") &\n" <>
        "wait\n"

    fake_executable!(adb, output_script)
    fake_executable!(xcrun, output_script)
    path = tool_dir <> ":" <> System.get_env("PATH", "")

    android =
      run_logs_task(
        root,
        path,
        [
          "--os",
          "android",
          "--device",
          "fixture-serial",
          "--pid",
          "1234",
          "--lines",
          "2",
          "--max-bytes",
          "512"
        ],
        [{"TASK_LOG_ARGS", args_file}, {"TASK_LOG_CONTINUED", continued_marker}]
      )

    assert android.exit_code == 0
    assert android.output =~ "token=<redacted>"
    refute android.output =~ "fixture-secret-value"
    android_result = decode_task_result!(android.output)
    assert android_result["status"] == "succeeded"
    assert android_result["target"] == %{"os" => "android", "device" => "fixture-serial"}

    assert Enum.any?(android_result["observation"]["log_records"], fn record ->
             record["source_kind"] == "beam" and record["source_kind_evidence"] == "os_tag"
           end)

    assert android_result["output_limits"] == %{"max_lines" => 2, "max_bytes" => 512}
    assert android_result["output_summary"]["output_lines"] == 2
    assert android_result["output_summary"]["truncated"]
    assert android_result["observation"]["log_output_summary"] == android_result["output_summary"]
    assert android_result["observation"]["steps"] |> hd() |> Map.fetch!("status") == "success"
    refute android.output =~ "fixture-line-three"

    android_json =
      android.output
      |> String.split("\n")
      |> Enum.find(&String.starts_with?(&1, "{"))

    refute android_json =~ "fixture-secret-value"

    assert File.read!(args_file) |> String.split("\n", trim: true) == [
             "-s",
             "fixture-serial",
             "logcat",
             "-d",
             "-v",
             "threadtime",
             "--pid=1234",
             "-t",
             "2"
           ]

    Process.sleep(500)
    refute File.exists?(continued_marker)

    raw =
      run_logs_task(
        root,
        path,
        ["--os", "android", "--device", "fixture-serial", "--pid", "1234", "--raw"],
        [{"TASK_LOG_ARGS", args_file}, {"TASK_LOG_CONTINUED", continued_marker}]
      )

    assert raw.exit_code == 0
    assert raw.output =~ "token=fixture-secret-value"

    raw_json =
      raw.output
      |> String.split("\n")
      |> Enum.find(&String.starts_with?(&1, "{"))

    raw_result = decode_task_result!(raw.output)
    assert raw_result["output_mode"] == "raw"
    refute raw_json =~ "fixture-secret-value"
    assert raw.output =~ "fixture-line-three"
    assert File.exists?(continued_marker)
    File.rm!(continued_marker)

    ios =
      run_logs_task(
        root,
        path,
        [
          "--os",
          "ios",
          "--device",
          "AAAA-BBBB",
          "--process",
          "TaskFixture",
          "--lines",
          "100",
          "--max-bytes",
          "8"
        ],
        [{"TASK_LOG_ARGS", args_file}, {"TASK_LOG_CONTINUED", continued_marker}]
      )

    assert ios.exit_code == 0
    ios_result = decode_task_result!(ios.output)
    assert ios_result["status"] == "succeeded"
    assert ios_result["command"] |> Enum.take(3) == [xcrun, "simctl", "spawn"]
    assert Enum.at(ios_result["command"], 3) == "AAAA-BBBB"
    assert List.last(ios_result["command"]) == ~s(process == "TaskFixture")
    assert ios_result["output_summary"]["output_bytes"] == 8
    assert ios_result["output_summary"]["output_lines"] == 1
    assert ios_result["output_summary"]["truncated"]
    refute ios_result["output_summary"] |> inspect() =~ "fixture-secret"

    ios_json =
      ios.output
      |> String.split("\n")
      |> Enum.find(&String.starts_with?(&1, "{"))

    refute ios_json =~ "fixture-secret"
    assert File.read!(args_file) =~ "AAAA-BBBB"
    Process.sleep(500)
    refute File.exists?(continued_marker)
  end

  test "desktop.logs sanitizes mixed subprocess streams and keeps raw bytes on stderr only" do
    root = host_project_fixture!()
    on_exit(fn -> File.rm_rf!(root) end)

    tool_dir = Path.join(root, "fake tools")
    File.mkdir_p!(tool_dir)
    adb = Path.join(tool_dir, "adb")

    fake_executable!(
      adb,
      "printf '%s' \"$TASK_LOG_PREFIX\"\n" <>
        "printf '%s' \"$TASK_LOG_SUFFIX\"\n" <>
        "printf '%s' \"$TASK_LOG_STDOUT\"\n" <>
        "printf '%s' \"$TASK_LOG_STDERR\" >&2\n"
    )

    base = "10-07 19:54:37.123 1234 4321 "
    inner_json = :json.encode(%{"token" => "JSON_QUOTED_SECRET"}) |> IO.iodata_to_binary()

    application_record =
      :json.encode(%{
        "schema_version" => 1,
        "timestamp" => "2026-10-07T19:54:37Z",
        "correlation_id" => nil,
        "message" => inner_json
      })
      |> IO.iodata_to_binary()

    stdout_lines =
      base <>
        "W App: Authorization:\r\n" <>
        base <>
        "W App: MULTILINE_STDOUT_SECRET\r\n" <>
        base <>
        "I App: https://example.test/return?auth=URL_AUTH_SECRET&key=URL_KEY_SECRET" <>
        "&code=URL_CODE_SECRET&signature=URL_SIGNATURE_SECRET&other=URL_OTHER_SECRET\r\n" <>
        base <> "D BEAM: " <> application_record <> "\r\n"

    stderr_lines =
      base <>
        "W App: aPi_KEY=STDERR_MIXED_SECRET\r\n" <>
        base <> "E App: Authorization: Bearer STDERR_BEARER_SECRET\r\n"

    path = tool_dir <> ":" <> System.get_env("PATH", "")
    prefix = base <> "D App: api_"
    suffix = "KEY=CHUNKED_STDOUT_SECRET\r\n"

    env = [
      {"TASK_LOG_PREFIX", prefix},
      {"TASK_LOG_SUFFIX", suffix},
      {"TASK_LOG_STDOUT", stdout_lines},
      {"TASK_LOG_STDERR", stderr_lines}
    ]

    args = ["--os", "android", "--device", "fixture-device-id", "--pid", "1234", "--lines", "20"]

    sanitized = run_logs_task_separated(root, path, args, env, "sanitized")
    assert sanitized.exit_code == 0
    refute Enum.any?(String.split(sanitized.stderr, "\n"), &String.contains?(&1, "SECRET"))

    sanitized_result = decode_task_result!(sanitized.stdout)
    assert sanitized_result["target"]["device"] == "fixture-device-id"
    assert "fixture-device-id" in sanitized_result["command"]

    record_json = :json.encode(sanitized_result["log_records"]) |> IO.iodata_to_binary()

    for secret <- [
          "CHUNKED_STDOUT_SECRET",
          "MULTILINE_STDOUT_SECRET",
          "URL_AUTH_SECRET",
          "URL_KEY_SECRET",
          "URL_CODE_SECRET",
          "URL_SIGNATURE_SECRET",
          "URL_OTHER_SECRET",
          "JSON_QUOTED_SECRET",
          "STDERR_MIXED_SECRET",
          "STDERR_BEARER_SECRET"
        ] do
      refute sanitized.stdout =~ secret
      refute record_json =~ secret
    end

    refute record_json =~ "fixture-device-id"
    assert Enum.any?(sanitized_result["log_records"], &(&1["message"] == "<redacted>"))
    assert Enum.any?(sanitized_result["log_records"], &(&1["message"] =~ "<redacted>"))
    assert Enum.any?(sanitized_result["log_records"], &(&1["redacted"] == true))

    raw = run_logs_task_separated(root, path, args ++ ["--raw"], env, "raw")
    assert raw.exit_code == 0
    raw_result = decode_task_result!(raw.stdout)
    assert raw_result["output_mode"] == "raw"
    refute raw.stdout =~ "CHUNKED_STDOUT_SECRET"
    assert raw.stderr =~ "CHUNKED_STDOUT_SECRET"
    assert raw.stderr =~ "STDERR_BEARER_SECRET"
    assert raw.stderr =~ "JSON_QUOTED_SECRET"
  end

  test "desktop.logs reports command failure and timeout from fake adb, and rejects a bad selection before invoking it" do
    root = host_project_fixture!()
    on_exit(fn -> File.rm_rf!(root) end)

    tool_dir = Path.join(root, "fake tools")
    File.mkdir_p!(tool_dir)
    adb = Path.join(tool_dir, "adb")
    invocation_marker = Path.join(root, "adb-invoked")
    delayed_marker = Path.join(root, "delayed-child-survived")

    fake_executable!(
      adb,
      "touch \"$TASK_ADB_INVOKED\"\n" <>
        "case \"$TASK_FAKE_MODE\" in\n" <>
        "  failure) printf 'fixture command failed\\n'; exit 17 ;;\n" <>
        "  timeout) (sleep 1.2; printf 'survived' > \"$TASK_DELAYED_MARKER\") & printf 'waiting\\n'; wait ;;\n" <>
        "  *) exit 0 ;;\n" <>
        "esac\n"
    )

    path = tool_dir <> ":" <> System.get_env("PATH", "")
    base_args = ["--os", "android", "--device", "fixture-serial", "--pid", "4321"]

    rejected =
      run_logs_task(
        root,
        path,
        ["--os", "android", "--device", "bad;serial", "--pid", "4321"],
        [{"TASK_ADB_INVOKED", invocation_marker}]
      )

    assert rejected.exit_code == 1
    rejected_result = decode_task_result!(rejected.output)
    assert rejected_result["status"] == "failed"
    assert rejected_result["exit_code"] == 2
    refute File.exists?(invocation_marker)

    File.rm(invocation_marker)

    failure =
      run_logs_task(
        root,
        path,
        base_args,
        [{"TASK_ADB_INVOKED", invocation_marker}, {"TASK_FAKE_MODE", "failure"}]
      )

    assert failure.exit_code == 1
    assert failure.output =~ "fixture command failed"
    failure_result = decode_task_result!(failure.output)
    assert failure_result["status"] == "failed"
    assert failure_result["exit_code"] == 17
    assert failure_result["output_summary"]["output_lines"] == 1

    File.rm(invocation_marker)

    timeout =
      run_logs_task(
        root,
        path,
        base_args ++ ["--timeout-seconds", "1"],
        [
          {"TASK_ADB_INVOKED", invocation_marker},
          {"TASK_DELAYED_MARKER", delayed_marker},
          {"TASK_FAKE_MODE", "timeout"}
        ]
      )

    assert timeout.exit_code == 1
    timeout_result = decode_task_result!(timeout.output)
    assert timeout_result["status"] == "timed_out"
    assert timeout_result["exit_code"] == 124
    assert timeout_result["output_summary"]["truncated"]
    Process.sleep(500)
    refute File.exists?(delayed_marker)
  end

  test "desktop.run --plan emits install and launch commands without invoking target tools" do
    root = host_project_fixture!()
    on_exit(fn -> File.rm_rf!(root) end)

    tool_dir = Path.join(root, "fake tools")
    File.mkdir_p!(tool_dir)
    fake_executable!(Path.join(tool_dir, "adb"))
    fake_executable!(Path.join(tool_dir, "aapt"))

    artifact = Path.join(root, "Example App.apk")
    File.write!(artifact, "fixture APK")

    mix = System.find_executable("mix")
    assert is_binary(mix)

    {output, 0} =
      System.cmd(
        mix,
        [
          "desktop.run",
          "--os",
          "android",
          "--device",
          "fixture-serial",
          "--artifact",
          artifact,
          "--app-id",
          "com.example.desktop/.MainActivity",
          "--plan"
        ],
        cd: root,
        env: [
          {"MIX_ENV", "dev"},
          {"PATH", tool_dir <> ":" <> System.get_env("PATH", "")}
        ],
        stderr_to_stdout: true
      )

    result = decode_task_result!(output)
    assert result["operation"] == "run"
    assert result["status"] == "planned"
    assert result["observation"]["mode"] == "plan"
    assert result["observation"]["status"] == "not_run"
    assert Enum.all?(result["observation"]["steps"], &(&1["status"] == "not_run"))
    refute inspect(result["observation"]["artifact_refs"]) =~ "sha256"
    assert result["exit_code"] == 0
    assert result["target"] == %{"os" => "android", "device" => "fixture-serial"}
    assert result["artifact_ref"] == %{"path" => artifact}

    assert Enum.map(result["commands"], & &1["name"]) == [
             "artifact_identity",
             "device",
             "install",
             "launch"
           ]

    assert Enum.at(result["commands"], 2)["argv"] == [
             Path.join(tool_dir, "adb"),
             "-s",
             "fixture-serial",
             "install",
             "-r",
             artifact
           ]

    assert Enum.at(result["commands"], 3)["argv"] == [
             Path.join(tool_dir, "adb"),
             "-s",
             "fixture-serial",
             "shell",
             "am",
             "start",
             "-n",
             "com.example.desktop/com.example.desktop.MainActivity"
           ]
  end

  test "desktop.run emits success and stops after a fake install failure" do
    root = host_project_fixture!()
    on_exit(fn -> File.rm_rf!(root) end)

    tool_dir = Path.join(root, "fake tools")
    File.mkdir_p!(tool_dir)
    adb = Path.join(tool_dir, "adb")
    aapt = Path.join(tool_dir, "aapt")

    fake_executable!(
      aapt,
      "printf \"package: name='com.example.desktop' versionCode='1'\\nlaunchable-activity: name='com.example.desktop.MainActivity'\\n\"\n"
    )

    fake_executable!(
      adb,
      "if [ \"$1\" = \"devices\" ]; then printf 'List of devices attached\\nfixture-serial device\\n'; exit 0; fi\n" <>
        "if [ \"$3\" = \"install\" ] && [ -f \"$TASK_FIXTURE_FAIL_INSTALL\" ]; then exit 17; fi\nexit 0\n"
    )

    artifact = Path.join(root, "fixture.apk")
    File.write!(artifact, "fixture APK")
    fail_marker = Path.join(root, "fail-install")
    path = tool_dir <> ":" <> System.get_env("PATH", "")

    success = run_desktop_run(root, path, fail_marker, artifact)
    assert success.exit_code == 0
    success_result = decode_task_result!(success.output)
    assert success_result["status"] == "succeeded"
    assert success_result["exit_code"] == 0
    assert success_result["observation"]["status"] == "success"

    assert Enum.any?(
             success_result["observation"]["verification_evidence"],
             &(&1["layer"] == "native_app" and &1["status"] == "success")
           )

    assert Enum.any?(
             success_result["observation"]["verification_evidence"],
             &(&1["layer"] == "webview" and &1["status"] == "not_run")
           )

    assert Enum.map(success_result["steps"], & &1["status"]) ==
             ["succeeded", "succeeded", "succeeded", "succeeded"]

    File.write!(fail_marker, "fail")
    failure = run_desktop_run(root, path, fail_marker, artifact)
    assert failure.exit_code == 1
    failure_result = decode_task_result!(failure.output)
    assert failure_result["status"] == "failed"
    assert failure_result["exit_code"] == 17
    assert failure_result["observation"]["status"] == "failure"

    assert Enum.map(failure_result["steps"], & &1["name"]) == [
             "artifact_identity",
             "device",
             "install"
           ]
  end

  defp host_project_fixture! do
    root = DesktopSetup.Test.TempDir.create!("desktop-build-task")

    desktop_setup_path = File.cwd!()
    owl_path = Path.join(desktop_setup_path, "deps/owl")

    File.write!(
      Path.join(root, "mix.exs"),
      """
      defmodule TaskFixture.MixProject do
        use Mix.Project

        def project do
          [
            app: :task_fixture,
            version: "0.1.0",
            deps: [
              {:desktop_setup, path: #{inspect(desktop_setup_path)}, only: :dev, env: :dev},
              {:owl, path: #{inspect(owl_path)}, override: true}
            ]
          ]
        end

        def application, do: [extra_applications: [:logger]]
      end
      """
    )

    root
  end

  defp run_mix_task(root, args) do
    mix = System.find_executable("mix")
    assert is_binary(mix), "mix executable must be available for the task integration fixture"

    System.cmd(mix, ["desktop.build" | args],
      cd: root,
      env: [{"MIX_ENV", "dev"}],
      stderr_to_stdout: true
    )
  end

  defp run_logs_task(root, path, args, env) do
    mix = System.find_executable("mix")
    assert is_binary(mix)

    {output, exit_code} =
      System.cmd(
        mix,
        ["desktop.logs" | args],
        cd: root,
        env: [{"MIX_ENV", "dev"}, {"PATH", path} | env],
        stderr_to_stdout: true
      )

    %{output: output, exit_code: exit_code}
  end

  defp run_logs_task_separated(root, path, args, env, label) do
    mix = System.find_executable("mix")
    assert is_binary(mix)
    stdout_path = Path.join(root, "#{label}-stdout")
    stderr_path = Path.join(root, "#{label}-stderr")
    wrapper = Path.join(root, "run-logs-task-#{label}")

    fake_executable!(
      wrapper,
      "\"$TASK_MIX_EXECUTABLE\" desktop.logs \"$@\" > \"$TASK_STDOUT_PATH\" 2> \"$TASK_STDERR_PATH\"\n"
    )

    {_wrapper_output, exit_code} =
      System.cmd(wrapper, args,
        cd: root,
        env:
          [
            {"MIX_ENV", "dev"},
            {"PATH", path},
            {"TASK_MIX_EXECUTABLE", mix},
            {"TASK_STDOUT_PATH", stdout_path},
            {"TASK_STDERR_PATH", stderr_path}
          ] ++ env
      )

    %{stdout: File.read!(stdout_path), stderr: File.read!(stderr_path), exit_code: exit_code}
  end

  defp run_desktop_run(root, path, fail_marker, artifact) do
    mix = System.find_executable("mix")
    assert is_binary(mix)

    {output, exit_code} =
      System.cmd(
        mix,
        [
          "desktop.run",
          "--os",
          "android",
          "--device",
          "fixture-serial",
          "--artifact",
          artifact,
          "--app-id",
          "com.example.desktop/.MainActivity"
        ],
        cd: root,
        env: [
          {"MIX_ENV", "dev"},
          {"PATH", path},
          {"TASK_FIXTURE_FAIL_INSTALL", fail_marker}
        ],
        stderr_to_stdout: true
      )

    %{output: output, exit_code: exit_code}
  end

  defp decode_task_result!(output) do
    json_line =
      output
      |> String.split("\n")
      |> Enum.find(&String.starts_with?(&1, "{"))

    assert is_binary(json_line), "Mix task output did not contain a JSON result line:\n#{output}"
    :json.decode(json_line)
  end

  defp write_script!(path, body) do
    File.write!(path, "#!/usr/bin/env bash\nset -e\n#{body}")
  end

  defp fake_executable!(path, body \\ "exit 0\n") do
    File.write!(path, "#!/bin/sh\n#{body}")
    File.chmod!(path, 0o755)
  end
end
