defmodule DesktopSetup.Devex.RunTest do
  use ExUnit.Case, async: true

  alias DesktopSetup.Devex.{CommandRunner, NativeArtifact, Observation, Run}

  @simulator_id "AAAAAAAA-BBBB-CCCC-DDDD-EEEEEEEEEEEE"

  test "plans and executes an Android APK install and launch with exact argv boundaries" do
    root = fixture_root!()
    on_exit(fn -> File.rm_rf!(root) end)
    apk = Path.join(root, "Sample App.apk")
    File.write!(apk, "fixture apk")

    assert {:ok, plan} =
             Run.plan(
               [
                 "--os",
                 "android",
                 "--device",
                 "emulator-5554",
                 "--artifact",
                 apk,
                 "--app-id",
                 "org.example.sample/.MainActivity",
                 "--timeout-seconds",
                 "45"
               ],
               root,
               &fake_executable/1
             )

    assert plan.timeout_seconds == 45
    assert Enum.map(plan.preflight, & &1.name) == ["artifact_identity", "device"]
    assert Enum.map(plan.operations, & &1.name) == ["install", "launch"]
    assert hd(plan.operations).command.args == ["-s", "emulator-5554", "install", "-r", apk]

    assert List.last(plan.operations).command.args == [
             "-s",
             "emulator-5554",
             "shell",
             "am",
             "start",
             "-n",
             "org.example.sample/org.example.sample.MainActivity"
           ]

    calls = Agent.start_link(fn -> [] end) |> elem(1)

    capture_runner = fn command, timeout ->
      Agent.update(calls, &[{:capture, command.args} | &1])

      output =
        case command.args do
          ["dump", "badging", _path] ->
            """
            package: name='org.example.sample' versionCode='1'
            launchable-activity: name='org.example.sample.MainActivity'
            """

          ["devices", "-l"] ->
            "List of devices attached\nemulator-5554 device product:sdk\n"
        end

      assert timeout == 45
      {:ok, 0, output}
    end

    runner = fn command, 45 ->
      Agent.update(calls, &[{:run, command.args} | &1])
      {:ok, 0}
    end

    result = Run.run(plan, runner, capture_runner)
    assert result["status"] == "succeeded"
    assert result["exit_code"] == 0
    assert result["target"] == %{"os" => "android", "device" => "emulator-5554"}
    assert result["artifact_ref"] == %{"path" => apk}
    assert length(result["steps"]) == 4

    assert Enum.reverse(Agent.get(calls, & &1)) == [
             {:capture, ["dump", "badging", apk]},
             {:capture, ["devices", "-l"]},
             {:run, ["-s", "emulator-5554", "install", "-r", apk]},
             {:run,
              [
                "-s",
                "emulator-5554",
                "shell",
                "am",
                "start",
                "-n",
                "org.example.sample/org.example.sample.MainActivity"
              ]}
           ]

    json = result |> :json.encode() |> IO.iodata_to_binary()
    assert json =~ "\"operation\":\"run\""
    assert json =~ "\"exit_code\":0"
  end

  test "executes Simulator install and launch but refuses a physical device inventory" do
    root = fixture_root!()
    on_exit(fn -> File.rm_rf!(root) end)
    app = simulator_app!(root, "org.example.ios")

    assert {:ok, plan} =
             Run.plan(
               [
                 "--os",
                 "ios",
                 "--device",
                 @simulator_id,
                 "--artifact",
                 app,
                 "--app-id",
                 "org.example.ios",
                 "--plan"
               ],
               root,
               &fake_executable/1
             )

    assert plan.staging_mode == :read_only
    planned = Run.planned_result(plan)
    assert planned["status"] == "planned"
    assert planned["exit_code"] == 0
    planned_identity = planned["artifact_ref"]["selected_identity"]
    assert planned["artifact_ref"]["install_staging_mode"] == "readonly"
    assert planned_identity["bundle_identifier"] == "org.example.ios"
    assert is_binary(planned_identity["executable_sha256"])
    assert is_binary(planned_identity["debug_dylib_sha256"])
    assert is_binary(planned_identity["app_zip_sha256"])
    assert is_binary(planned_identity["tree_sha256"])

    assert planned["commands"] |> Enum.map(& &1["name"]) == [
             "artifact_identity",
             "device",
             "install",
             "launch"
           ]

    assert Enum.at(planned["commands"], 2)["argv"] == [
             "/fixture/xcrun",
             "simctl",
             "install",
             @simulator_id,
             app
           ]

    booted_capture_runner = fn command, 60 ->
      case command.args do
        ["-extract", "CFBundleIdentifier", "raw", "-o", "-", _plist] ->
          {:ok, 0, "org.example.ios\n"}

        ["simctl", "list", "devices", "--json"] ->
          {:ok, 0,
           ~s|{"devices":{"iOS 27.0":[{"udid":"#{@simulator_id}","state":"Booted","isAvailable":true}]}}|}
      end
    end

    calls = Agent.start_link(fn -> [] end) |> elem(1)

    simulator_runner = fn command, 60 ->
      Agent.update(calls, &[command.args | &1])
      {:ok, 0}
    end

    result = Run.run(plan, simulator_runner, booted_capture_runner)
    assert result["status"] == "succeeded"
    assert result["exit_code"] == 0

    [install_args, launch_args] = Enum.reverse(Agent.get(calls, & &1))
    assert ["simctl", "install", @simulator_id, install_path] = install_args
    assert install_path != app
    assert String.ends_with?(install_path, "/selected.app")
    assert launch_args == ["simctl", "launch", @simulator_id, "org.example.ios"]

    artifact_ref = result["artifact_ref"]
    assert artifact_ref["install_path"] == install_path
    assert artifact_ref["install_attempted"]
    assert artifact_ref["identity_status"] == "verified_before_install"
    assert artifact_ref["stage_cleanup"] == "removed"
    assert artifact_ref["selected_identity"] == artifact_ref["install_identity"]
    assert artifact_ref["selected_identity"] == artifact_ref["staged_identity"]
    refute File.exists?(install_path)

    install_command = Enum.find(result["commands"], &(&1["name"] == "install"))

    assert install_command["argv"] == [
             "/fixture/xcrun",
             "simctl",
             "install",
             @simulator_id,
             install_path
           ]

    assert Enum.find(result["steps"], &(&1["name"] == "artifact_integrity"))["status"] ==
             "succeeded"

    assert Enum.find(result["steps"], &(&1["name"] == "artifact_integrity_after_install"))[
             "status"
           ] ==
             "succeeded"

    assert artifact_ref["install_staging_mode"] == "readonly"
    assert artifact_ref["install_integrity_status"] == "verified_after_install"

    shutdown_capture_runner = fn command, 60 ->
      case command.args do
        ["-extract", "CFBundleIdentifier", "raw", "-o", "-", _plist] ->
          {:ok, 0, "org.example.ios\n"}

        ["simctl", "list", "devices", "--json"] ->
          {:ok, 0,
           ~s|{"devices":{"iOS 27.0":[{"udid":"#{@simulator_id}","state":"Shutdown","isAvailable":true}]}}|}
      end
    end

    no_operation = fn _command, _timeout ->
      flunk("install/launch must not run for a shutdown Simulator")
    end

    shutdown = Run.run(plan, no_operation, shutdown_capture_runner)
    assert shutdown["status"] == "failed"
    assert shutdown["error"] =~ "must already be booted"
    assert length(shutdown["steps"]) == 2

    physical_capture_runner = fn command, 60 ->
      case command.args do
        ["-extract", "CFBundleIdentifier", "raw", "-o", "-", _plist] ->
          {:ok, 0, "org.example.ios\n"}

        ["simctl", "list", "devices", "--json"] ->
          {:ok, 0, ~s|{"devices":{}}|}
      end
    end

    no_operation = fn _command, _timeout ->
      flunk("install/launch must not run for a non-Simulator ID")
    end

    physical = Run.run(plan, no_operation, physical_capture_runner)
    assert physical["status"] == "failed"
    assert physical["exit_code"] == 1
    assert physical["error"] =~ "Physical iOS installation is unsupported"
    assert length(physical["steps"]) == 2
  end

  test "install-only plans and executes only install, preserving the failed status" do
    root = fixture_root!()
    on_exit(fn -> File.rm_rf!(root) end)
    app = simulator_app!(root, "org.example.ios")

    args = [
      "--os",
      "ios",
      "--device",
      @simulator_id,
      "--artifact",
      app,
      "--app-id",
      "org.example.ios",
      "--install-only",
      "--install-staging-mode",
      "product-compatible"
    ]

    assert {:ok, plan} = Run.plan(args ++ ["--plan"], root, &fake_executable/1)
    assert plan.install_only
    assert plan.staging_mode == :product_compatible
    assert Enum.map(plan.operations, & &1.name) == ["install"]

    planned = plan |> Run.planned_result() |> Observation.attach()
    assert planned["observation"]["run_scope"] == "install_only"

    assert Enum.map(planned["commands"], & &1["name"]) == [
             "artifact_identity",
             "device",
             "install"
           ]

    assert hd(planned["observation"]["artifact_refs"])["install_staging_mode"] ==
             "product-compatible"

    assert {:ok, execution_plan} = Run.plan(args, root, &fake_executable/1)

    capture_runner = fn command, 60 ->
      case command.args do
        ["-extract", "CFBundleIdentifier", "raw", "-o", "-", _plist] ->
          {:ok, 0, "org.example.ios\n"}

        ["simctl", "list", "devices", "--json"] ->
          {:ok, 0,
           ~s|{"devices":{"iOS 27.0":[{"udid":"#{@simulator_id}","state":"Booted","isAvailable":true}]}}|}
      end
    end

    calls = Agent.start_link(fn -> [] end) |> elem(1)

    runner = fn command, _timeout ->
      ["simctl", operation | _] = command.args
      Agent.update(calls, &[operation | &1])
      {:ok, 23}
    end

    result = Run.run(execution_plan, runner, capture_runner)
    observation = Observation.attach(result)["observation"]
    assert result["status"] == "failed"
    assert result["exit_code"] == 23
    assert Agent.get(calls, &Enum.reverse/1) == ["install"]

    assert Enum.map(result["steps"], & &1["name"]) |> Enum.take(-2) == [
             "install",
             "artifact_integrity_after_install"
           ]

    assert result["artifact_ref"]["install_integrity_status"] == "verified_after_install"
    assert observation["run_scope"] == "install_only"
    assert observation["status"] == "failure"
  end

  test "fails closed when a staged iOS node is substituted during install" do
    root = fixture_root!()
    on_exit(fn -> File.rm_rf!(root) end)
    app = simulator_app!(root, "org.example.ios")
    assert {:ok, original_identity} = NativeArtifact.capture_ios(app)

    assert {:ok, plan} =
             Run.plan(
               [
                 "--os",
                 "ios",
                 "--device",
                 @simulator_id,
                 "--artifact",
                 app,
                 "--app-id",
                 "org.example.ios",
                 "--install-staging-mode",
                 "product-compatible"
               ],
               root,
               &fake_executable/1
             )

    capture_runner = fn command, 60 ->
      case command.args do
        ["-extract", "CFBundleIdentifier", "raw", "-o", "-", _plist] ->
          {:ok, 0, "org.example.ios\n"}

        ["simctl", "list", "devices", "--json"] ->
          {:ok, 0,
           ~s|{"devices":{"iOS 27.0":[{"udid":"#{@simulator_id}","state":"Booted","isAvailable":true}]}}|}
      end
    end

    stage_paths = Agent.start_link(fn -> [] end) |> elem(1)

    runner = fn command, _timeout ->
      case command.args do
        ["simctl", "install", @simulator_id, staged_app] ->
          Agent.update(stage_paths, &[staged_app | &1])
          app_zip = Path.join(staged_app, "app.zip")
          File.rm!(app_zip)
          File.ln_s!(Path.join(staged_app, "Example App"), app_zip)
          {:ok, 0}

        ["simctl", "launch", _device, _app_id] ->
          flunk("launch must stop after the staged artifact changes")
      end
    end

    result = Run.run(plan, runner, capture_runner)
    staged_app = Agent.get(stage_paths, &List.first/1)
    observation = Observation.attach(result)["observation"]

    assert result["status"] == "failed"
    assert result["error"] =~ "changed during installation"
    assert result["artifact_ref"]["install_integrity_status"] == "changed_during_install"

    assert Enum.find(result["steps"], &(&1["name"] == "artifact_integrity_after_install"))[
             "status"
           ] ==
             "failed"

    assert Enum.map(result["steps"], & &1["name"]) |> List.last() ==
             "artifact_integrity_after_install"

    assert observation["status"] == "failure"
    assert observation["failure_kind"] == "artifact_integrity"
    refute File.exists?(staged_app)
    assert NativeArtifact.matches?(app, original_identity)
  end

  test "fails closed when staged iOS permission bits change during install" do
    root = fixture_root!()
    on_exit(fn -> File.rm_rf!(root) end)
    app = simulator_app!(root, "org.example.ios")

    assert {:ok, plan} =
             Run.plan(
               [
                 "--os",
                 "ios",
                 "--device",
                 @simulator_id,
                 "--artifact",
                 app,
                 "--app-id",
                 "org.example.ios",
                 "--install-staging-mode",
                 "product-compatible"
               ],
               root,
               &fake_executable/1
             )

    capture_runner = fn command, 60 ->
      case command.args do
        ["-extract", "CFBundleIdentifier", "raw", "-o", "-", _plist] ->
          {:ok, 0, "org.example.ios\n"}

        ["simctl", "list", "devices", "--json"] ->
          {:ok, 0,
           ~s|{"devices":{"iOS 27.0":[{"udid":"#{@simulator_id}","state":"Booted","isAvailable":true}]}}|}
      end
    end

    runner = fn command, _timeout ->
      case command.args do
        ["simctl", "install", @simulator_id, staged_app] ->
          File.chmod!(Path.join(staged_app, "Info.plist"), 0o600)
          {:ok, 0}

        ["simctl", "launch", _device, _app_id] ->
          flunk("launch must stop after staged permission bits change")
      end
    end

    result = Run.run(plan, runner, capture_runner)
    observation = Observation.attach(result)["observation"]
    assert result["status"] == "failed"
    assert result["error"] =~ "staged artifact modes"
    assert result["artifact_ref"]["install_integrity_status"] == "changed_during_install"
    assert observation["failure_kind"] == "artifact_integrity"

    assert Enum.find(result["steps"], &(&1["name"] == "artifact_integrity_after_install"))[
             "status"
           ] ==
             "failed"

    assert NativeArtifact.matches?(app, plan.artifact_identity)
    assert NativeArtifact.matches_product_modes?(app, plan.artifact_mode_identity)
  end

  test "keeps Simulator install 13 and launch 13 as distinct executed steps" do
    cases = [
      {"install", ["install"]},
      {"launch", ["install", "launch"]}
    ]

    for {failed_stage, expected_operations} <- cases do
      root = fixture_root!()
      on_exit(fn -> File.rm_rf!(root) end)
      app = simulator_app!(root, "org.example.ios")

      assert {:ok, plan} =
               Run.plan(
                 [
                   "--os",
                   "ios",
                   "--device",
                   @simulator_id,
                   "--artifact",
                   app,
                   "--app-id",
                   "org.example.ios"
                 ],
                 root,
                 &fake_executable/1
               )

      capture_runner = fn command, 60 ->
        case command.args do
          ["-extract", "CFBundleIdentifier", "raw", "-o", "-", _plist] ->
            {:ok, 0, "org.example.ios\n"}

          ["simctl", "list", "devices", "--json"] ->
            {:ok, 0,
             ~s|{"devices":{"iOS 27.0":[{"udid":"#{@simulator_id}","state":"Booted","isAvailable":true}]}}|}
        end
      end

      calls = Agent.start_link(fn -> [] end) |> elem(1)

      runner = fn command, 60 ->
        ["simctl", operation | _rest] = command.args
        Agent.update(calls, &[operation | &1])

        if operation == failed_stage do
          {:ok, 13}
        else
          {:ok, 0}
        end
      end

      result = Run.run(plan, runner, capture_runner)
      observation = Observation.attach(result)["observation"]
      executed_operations = Agent.get(calls, &Enum.reverse/1)

      assert result["status"] == "failed"
      assert result["exit_code"] == 13
      assert executed_operations == expected_operations
      failed_operation = Enum.find(result["steps"], &(&1["name"] == failed_stage))
      assert failed_operation["status"] == "failed"
      assert failed_operation["exit_code"] == 13

      if failed_stage == "install" do
        assert Enum.map(result["steps"], & &1["name"]) |> List.last() ==
                 "artifact_integrity_after_install"

        assert List.last(observation["steps"])["name"] == "artifact_integrity_after_install"
      else
        assert Enum.map(result["steps"], & &1["name"]) |> List.last() == failed_stage
        assert Enum.map(observation["steps"], & &1["name"]) |> List.last() == failed_stage
      end

      assert result["artifact_ref"]["install_attempted"]
      assert Enum.map(result["commands"], & &1["name"]) |> Enum.take(-2) == ["install", "launch"]
    end
  end

  test "reports the cleanup state and path for staging roots created before setup failed" do
    cases = [
      {"unverified",
       %{
         identity: fn _stage_root -> {:error, :stage_cleanup_unverified} end,
         remove: fn _stage -> flunk("an unverified stage root must be left untouched") end
       }, "left untouched"},
      {"failed",
       %{
         chmod: fn _stage_root, _mode -> {:error, :eacces} end,
         remove: fn _stage -> {:error, :stage_cleanup_failed} end
       }, "could not be removed"}
    ]

    for {cleanup_status, stage_root_ops, error_text} <- cases do
      root = fixture_root!()
      on_exit(fn -> File.rm_rf!(root) end)
      app = simulator_app!(root, "org.example.ios")

      assert {:ok, plan} =
               Run.plan(
                 [
                   "--os",
                   "ios",
                   "--device",
                   @simulator_id,
                   "--artifact",
                   app,
                   "--app-id",
                   "org.example.ios"
                 ],
                 root,
                 &fake_executable/1
               )

      stage_ios_fun = fn source, identity ->
        NativeArtifact.stage_ios(source, identity, stage_root_ops)
      end

      no_operation = fn _command, _timeout -> flunk("target commands must not run") end
      no_capture = fn _command, _timeout -> flunk("preflight commands must not run") end

      result = Run.run(plan, no_operation, no_capture, stage_ios_fun)
      stage_root = result["artifact_ref"]["stage_root"]
      on_exit(fn -> if is_binary(stage_root), do: File.rm_rf(stage_root) end)

      assert result["status"] == "failed"
      assert result["artifact_ref"]["stage_cleanup"] == cleanup_status
      assert result["artifact_ref"]["identity_status"] == "staging_failed"
      assert is_binary(stage_root)
      assert File.dir?(stage_root)
      assert hd(result["steps"])["stage_cleanup"] == cleanup_status
      assert hd(result["steps"])["stage_root"] == stage_root
      assert hd(result["steps"])["error"] =~ error_text
      assert hd(result["steps"])["error"] =~ stage_root
    end
  end

  test "rejects a selected iOS .app swap during preflight before invoking install" do
    root = fixture_root!()
    on_exit(fn -> File.rm_rf!(root) end)
    app = simulator_app!(root, "org.example.ios")

    assert {:ok, plan} =
             Run.plan(
               [
                 "--os",
                 "ios",
                 "--device",
                 @simulator_id,
                 "--artifact",
                 app,
                 "--app-id",
                 "org.example.ios"
               ],
               root,
               &fake_executable/1
             )

    backup = app <> ".replaced"

    capture_runner = fn command, 60 ->
      case command.args do
        ["-extract", "CFBundleIdentifier", "raw", "-o", "-", _plist] ->
          {:ok, 0, "org.example.ios\n"}

        ["simctl", "list", "devices", "--json"] ->
          File.rename!(app, backup)
          replacement = simulator_app!(root, "org.example.ios")
          File.write!(Path.join(replacement, "app.zip"), "replacement archive")

          {:ok, 0,
           ~s|{"devices":{"iOS 27.0":[{"udid":"#{@simulator_id}","state":"Booted","isAvailable":true}]}}|}
      end
    end

    runner = fn _command, _timeout ->
      flunk("install and launch must not run after the selected .app changes")
    end

    result = Run.run(plan, runner, capture_runner)
    assert result["status"] == "failed"
    assert result["error"] =~ "changed before installation"

    assert Enum.find(result["steps"], &(&1["name"] == "artifact_integrity"))["status"] ==
             "failed"

    assert result["artifact_ref"]["install_attempted"] == false
    assert result["artifact_ref"]["install_path"] == nil
    assert result["artifact_ref"]["install_identity"] == nil
    assert result["artifact_ref"]["identity_status"] == "changed_before_install"
    assert result["artifact_ref"]["stage_cleanup"] == "removed"
    assert File.dir?(backup)
  end

  test "rejects ambiguous targets and stops before install" do
    root = fixture_root!()
    on_exit(fn -> File.rm_rf!(root) end)
    apk = Path.join(root, "app.apk")
    File.write!(apk, "fixture apk")

    assert {:ok, plan} =
             Run.plan(
               [
                 "--os",
                 "android",
                 "--device",
                 "serial-1",
                 "--artifact",
                 apk,
                 "--app-id",
                 "org.example/.Main"
               ],
               root,
               &fake_executable/1
             )

    capture_runner = fn command, _timeout ->
      case command.args do
        ["dump", "badging", _] ->
          {:ok, 0, apk_badging("org.example", "org.example.Main")}

        ["devices", "-l"] ->
          {:ok, 0, "List of devices attached\nserial-1 device\nserial-1 device\n"}
      end
    end

    runner = fn _command, _timeout ->
      flunk("install/launch must not run for an ambiguous device")
    end

    result = Run.run(plan, runner, capture_runner)
    assert result["status"] == "failed"
    assert result["error"] =~ "ambiguous"
    assert length(result["steps"]) == 2
  end

  test "returns the install failure and does not attempt launch" do
    root = fixture_root!()
    on_exit(fn -> File.rm_rf!(root) end)
    apk = Path.join(root, "app.apk")
    File.write!(apk, "fixture apk")

    assert {:ok, plan} =
             Run.plan(
               [
                 "--os",
                 "android",
                 "--device",
                 "serial-1",
                 "--artifact",
                 apk,
                 "--app-id",
                 "org.example/.Main",
                 "--install-only"
               ],
               root,
               &fake_executable/1
             )

    capture_runner = fn command, _timeout ->
      case command.args do
        ["dump", "badging", _] -> {:ok, 0, apk_badging("org.example", "org.example.Main")}
        ["devices", "-l"] -> {:ok, 0, "List of devices attached\nserial-1 device\n"}
      end
    end

    calls = Agent.start_link(fn -> [] end) |> elem(1)

    runner = fn command, _timeout ->
      Agent.update(calls, &[command.args | &1])
      {:ok, 17}
    end

    result = Run.run(plan, runner, capture_runner)
    observation = Observation.attach(result)["observation"]
    assert result["status"] == "failed"
    assert result["exit_code"] == 17
    assert length(result["steps"]) == 3
    assert Agent.get(calls, & &1) == [["-s", "serial-1", "install", "-r", apk]]
    assert observation["run_scope"] == "install_only"
    assert observation["status"] == "failure"
  end

  test "maps command timeouts to exit 124 and stops the operation sequence" do
    root = fixture_root!()
    on_exit(fn -> File.rm_rf!(root) end)
    apk = Path.join(root, "app.apk")
    File.write!(apk, "fixture apk")

    assert {:ok, plan} =
             Run.plan(
               [
                 "--os",
                 "android",
                 "--device",
                 "serial-1",
                 "--artifact",
                 apk,
                 "--app-id",
                 "org.example/.Main"
               ],
               root,
               &fake_executable/1
             )

    capture_runner = fn command, _timeout ->
      case command.args do
        ["dump", "badging", _] -> {:ok, 0, apk_badging("org.example", "org.example.Main")}
        ["devices", "-l"] -> {:ok, 0, "List of devices attached\nserial-1 device\n"}
      end
    end

    runner = fn _command, _timeout -> {:error, :timeout} end
    result = Run.run(plan, runner, capture_runner)
    assert result["status"] == "timed_out"
    assert result["exit_code"] == 124
    assert length(result["steps"]) == 3
  end

  test "rejects missing, malformed, duplicate, and mismatched run options before command planning" do
    root = fixture_root!()
    on_exit(fn -> File.rm_rf!(root) end)
    apk = Path.join(root, "app.apk")
    File.write!(apk, "fixture apk")

    assert {:error, _} = Run.plan([], root, &fake_executable/1)

    assert {:error, "--install-staging-mode applies only to iOS Simulator artifacts."} =
             Run.plan(
               [
                 "--os",
                 "android",
                 "--device",
                 "serial-1",
                 "--artifact",
                 apk,
                 "--app-id",
                 "org.example/.Main",
                 "--install-staging-mode",
                 "readonly"
               ],
               root,
               &fake_executable/1
             )

    assert {:error, _} =
             Run.plan(
               ["--os", "android", "--device", "serial", "--artifact", apk],
               root,
               &fake_executable/1
             )

    assert {:error, _} =
             Run.plan(
               [
                 "--os",
                 "android",
                 "--device",
                 "serial;echo",
                 "--artifact",
                 apk,
                 "--app-id",
                 "org.example/.Main"
               ],
               root,
               &fake_executable/1
             )

    assert {:error, _} =
             Run.plan(
               [
                 "--os",
                 "android",
                 "--device",
                 "serial",
                 "--artifact",
                 apk,
                 "--app-id",
                 "org.example/.Main",
                 "--app-id",
                 "org.other/.Main"
               ],
               root,
               &fake_executable/1
             )

    assert {:error, _} =
             Run.plan(
               [
                 "--os",
                 "android",
                 "--device",
                 "serial",
                 "--artifact",
                 apk,
                 "--app-id",
                 "org.example;bad/.Main"
               ],
               root,
               &fake_executable/1
             )

    assert {:error, _} =
             Run.plan(
               [
                 "--os",
                 "android",
                 "--device",
                 "serial",
                 "--artifact",
                 Path.join(root, "missing.apk"),
                 "--app-id",
                 "org.example/.Main"
               ],
               root,
               &fake_executable/1
             )
  end

  test "refuses an artifact whose embedded identity differs from the requested app" do
    root = fixture_root!()
    on_exit(fn -> File.rm_rf!(root) end)
    apk = Path.join(root, "app.apk")
    File.write!(apk, "fixture apk")

    assert {:ok, plan} =
             Run.plan(
               [
                 "--os",
                 "android",
                 "--device",
                 "serial-1",
                 "--artifact",
                 apk,
                 "--app-id",
                 "org.example/.Main"
               ],
               root,
               &fake_executable/1
             )

    capture_runner = fn command, _timeout ->
      case command.args do
        ["dump", "badging", _] -> {:ok, 0, apk_badging("org.other", "org.other.Main")}
      end
    end

    runner = fn _command, _timeout ->
      flunk("device discovery and install must not run for a mismatched artifact")
    end

    result = Run.run(plan, runner, capture_runner)
    assert result["status"] == "failed"
    assert result["error"] =~ "does not match --app-id"
    assert length(result["steps"]) == 1
  end

  test "command runner captures metadata output for identity preflight" do
    command = %{
      executable: "/bin/echo",
      args: ["fixture metadata"],
      cwd: System.tmp_dir!()
    }

    assert {:ok, 0, "fixture metadata\n"} = CommandRunner.run_capture(command, 5)
  end

  defp fixture_root! do
    DesktopSetup.Test.TempDir.create!("desktop-run")
  end

  defp simulator_app!(root, bundle_id) do
    app = Path.join(root, "Example App.app")
    File.mkdir_p!(app)
    executable = "Example App"

    File.write!(
      Path.join(app, "Info.plist"),
      "<?xml version=\"1.0\" encoding=\"UTF-8\"?>" <>
        "<!DOCTYPE plist PUBLIC \"-//Apple//DTD PLIST 1.0//EN\" \"http://www.apple.com/DTDs/PropertyList-1.0.dtd\">" <>
        "<plist version=\"1.0\"><dict>" <>
        "<key>CFBundleIdentifier</key><string>#{bundle_id}</string>" <>
        "<key>CFBundleExecutable</key><string>#{executable}</string>" <>
        "</dict></plist>"
    )

    File.write!(Path.join(app, executable), "main executable fixture")
    File.chmod!(Path.join(app, executable), 0o755)
    File.write!(Path.join(app, executable <> ".debug.dylib"), "debug dylib fixture")
    File.write!(Path.join(app, "app.zip"), "release archive fixture")

    app
  end

  defp apk_badging(package, activity) do
    "package: name='#{package}' versionCode='1'\nlaunchable-activity: name='#{activity}'  label=''\n"
  end

  defp fake_executable("adb"), do: "/fixture/adb"
  defp fake_executable("aapt"), do: "/fixture/aapt"
  defp fake_executable("xcrun"), do: "/fixture/xcrun"
  defp fake_executable("plutil"), do: "/fixture/plutil"
  defp fake_executable(_), do: nil
end
