defmodule DesktopSetup.Devex.StatusCLIProcessTest do
  use ExUnit.Case, async: false

  alias DesktopSetup.Devex.{RuntimeStatus, StatusDevBundle}

  @target %{
    "os" => "ios",
    "device" => "C815636D-EC97-4443-8184-A35C80BAAF30",
    "app_id" => "com.example.StatusTaskFixture"
  }

  test "the Mix CLI preserves safe failure stages and every cleanup result across its process boundary" do
    scratch = DesktopSetup.Test.TempDir.create!("desktop-status-cli-process")
    app_root = Path.join(scratch, "fixture-app")
    build_path = Path.join(scratch, "build")
    bundle_path = Path.join(scratch, "verified-bundle")
    File.mkdir!(app_root)
    File.mkdir!(build_path)
    write_fixture_project(app_root)
    build_path = physical_path!(build_path)

    assert {:ok, _bundle} = StatusDevBundle.build(bundle_path, bundle_attrs())

    on_exit(fn -> File.rm_rf(scratch) end)

    guard_failure = run_cli_case(app_root, build_path, bundle_path, scratch, :replay_guard_fails)

    assert guard_failure.process_exit_code == 1
    assert guard_failure.json["exit_code"] == 2
    assert guard_failure.json["status"] == "blocked"
    assert guard_failure.json["result"] == :null

    assert guard_failure.json["failure_code"] == "replay_guard_start_failed",
           "unexpected safe result: #{inspect(Map.take(guard_failure.json, ["failure_code", "error", "diagnostic", "cleanup"]))}; events=#{inspect(guard_failure.events)}"

    assert guard_failure.json["diagnostic"]["stage"] == "replay_guard"
    assert guard_failure.json["diagnostic"]["reason"] == "start_failed"

    assert guard_failure.json["cleanup"] == %{
             "host_listener" => "not_started",
             "target_files" => "not_started",
             "replay_guard" => "not_started",
             "credentials" => "complete"
           }

    assert guard_failure.events == [
             "task_beam_verified",
             "task_run_entered",
             "execute_entered",
             "dev_environment_valid",
             "host_project_verified",
             "options_parsed",
             "target_access_confirmed",
             "bundle_build",
             "bundle_built",
             "target_callbacks",
             "target_callbacks_ready",
             "credentials_generate",
             "credentials_generated",
             "replay_guard_start_attempted",
             "replay_guard_start",
             "replay_guard_start_failed",
             "credentials_cleanup",
             "credentials_cleaned"
           ]

    host_adapter_failure =
      run_cli_case(app_root, build_path, bundle_path, scratch, :host_session_raises)

    assert host_adapter_failure.process_exit_code == 1
    assert host_adapter_failure.json["exit_code"] == 2
    assert host_adapter_failure.json["failure_code"] == "cleanup_unconfirmed"
    assert host_adapter_failure.json["diagnostic"]["stage"] == "host_session"
    assert host_adapter_failure.json["diagnostic"]["reason"] == "adapter_failed"

    assert host_adapter_failure.json["cleanup"] == %{
             "host_listener" => "unconfirmed",
             "target_files" => "unconfirmed",
             "replay_guard" => "complete",
             "credentials" => "complete"
           }

    assert host_adapter_failure.events == [
             "task_beam_verified",
             "task_run_entered",
             "execute_entered",
             "dev_environment_valid",
             "host_project_verified",
             "options_parsed",
             "target_access_confirmed",
             "bundle_build",
             "bundle_built",
             "target_callbacks",
             "target_callbacks_ready",
             "credentials_generate",
             "credentials_generated",
             "replay_guard_start_attempted",
             "replay_guard_start",
             "replay_guard_started",
             "host_session_enter",
             "host_session_returned",
             "replay_guard_cleanup",
             "replay_guard_cleaned",
             "credentials_cleanup",
             "credentials_cleaned"
           ]

    combined_failure =
      run_cli_case(app_root, build_path, bundle_path, scratch, :target_cleanup_fails)

    assert combined_failure.process_exit_code == 1
    assert combined_failure.json["exit_code"] == 2
    assert combined_failure.json["failure_code"] == "cleanup_unconfirmed"
    assert combined_failure.json["diagnostic"]["stage"] == "tls_handshake"
    assert combined_failure.json["diagnostic"]["reason"] == "connection_failed"
    assert combined_failure.json["diagnostic"]["source"] == "target"

    assert combined_failure.json["cleanup"] == %{
             "host_listener" => "complete",
             "target_files" => "unconfirmed",
             "replay_guard" => "complete",
             "credentials" => "complete"
           }

    assert combined_failure.events == [
             "task_beam_verified",
             "task_run_entered",
             "execute_entered",
             "dev_environment_valid",
             "host_project_verified",
             "options_parsed",
             "target_access_confirmed",
             "bundle_build",
             "bundle_built",
             "target_callbacks",
             "target_callbacks_ready",
             "credentials_generate",
             "credentials_generated",
             "replay_guard_start_attempted",
             "replay_guard_start",
             "replay_guard_started",
             "host_session_enter",
             "listener_open",
             "target_stage",
             "target_launch",
             "listener_request",
             "listener_close",
             "target_diagnostic_read",
             "target_cleanup",
             "host_session_returned",
             "replay_guard_cleanup",
             "replay_guard_cleaned",
             "credentials_cleanup",
             "credentials_cleaned"
           ]

    for result <- [guard_failure, host_adapter_failure, combined_failure] do
      refute result.output =~ "fixture-only-raw-detail"
      refute result.output =~ String.duplicate("A", 43)
      refute result.output =~ "desktop.dev.status.audit="
    end

    dev_hook_probe = run_dev_hook_probe(app_root, build_path, scratch)

    assert dev_hook_probe.process_exit_code == 0
    assert dev_hook_probe.output =~ "status_test_adapter_hook_active=false"
    refute dev_hook_probe.output =~ "status_test_adapter_hook_consumed"
    assert dev_hook_probe.json["failure_code"] == "target_access_not_confirmed"
    assert dev_hook_probe.json["diagnostic"]["stage"] == "preflight"
    assert dev_hook_probe.json["diagnostic"]["reason"] == "target_access_not_confirmed"
  end

  test "the default status preflight builds a verified bundle before stopping at credentials" do
    scratch = DesktopSetup.Test.TempDir.create!("desktop-status-default-bundle-preflight")
    app_root = Path.join(scratch, "fixture-app")
    build_path = Path.join(scratch, "build")
    event_path = Path.join(scratch, "preflight.events")
    bootstrap_path = Path.join(scratch, "default-bundle-preflight.exs")
    File.mkdir_p!(app_root)
    File.mkdir_p!(build_path)
    write_fixture_project(app_root)
    build_path = physical_path!(build_path)
    File.write!(bootstrap_path, default_bundle_preflight_source(event_path))

    on_exit(fn -> File.rm_rf(scratch) end)

    args = [
      "exec",
      "elixir@1.19.5-otp-28",
      "erlang@28.3.1",
      "--",
      "mix",
      "run",
      "--no-start",
      bootstrap_path
    ]

    env = [
      {"MIX_ENV", "dev"},
      {"MIX_TARGET", "ios"},
      {"MIX_BUILD_PATH", build_path},
      {"MIX_OS_CONCURRENCY_LOCK", "0"},
      {"DESKTOP_SETUP_STATUS_TEST_ADAPTERS", "1"}
    ]

    {output, process_exit_code} =
      System.cmd(System.find_executable("mise") || "mise", args,
        cd: app_root,
        env: env,
        stderr_to_stdout: true
      )

    lines = String.split(output, "\n")
    task_result = Enum.find_value(lines, &decode_cli_json/1)
    fixture_result = Enum.find_value(lines, &decode_default_preflight_json/1)

    assert process_exit_code == 0,
           "default bundle preflight process failed: #{inspect(safe_output_summary(output, process_exit_code, event_path))}"

    assert is_map(task_result),
           "status task emitted no structured preflight result: #{inspect(safe_output_summary(output, process_exit_code, event_path))}"

    assert task_result["status"] == "blocked"
    assert task_result["failure_code"] == "credentials_generation_failed"
    assert task_result["diagnostic"]["stage"] == "credentials"
    assert task_result["diagnostic"]["reason"] == "generation_failed"

    assert task_result["cleanup"] == %{
             "host_listener" => "not_started",
             "target_files" => "not_started",
             "replay_guard" => "not_started",
             "credentials" => "unconfirmed"
           }

    assert is_map(fixture_result),
           "default bundle preflight summary missing: #{inspect(safe_output_summary(output, process_exit_code, event_path))}"

    assert fixture_result["project_app"] == "desktop_status_cli_fixture"
    assert fixture_result["mix_environment"] == "dev"
    assert fixture_result["bundle_verified"]
    assert fixture_result["bundle_module_count"] == length(StatusDevBundle.support_modules())

    events = read_events(event_path)
    assert "bundle_target_callbacks_ready" in events
    assert "credential_generator_boundary" in events
    refute "unexpected_target_stage" in events
    refute "unexpected_target_launch" in events
    refute "unexpected_target_cleanup" in events
    refute output =~ "desktop.dev.status.audit="
    refute output =~ "fixture-only-credential"
  end

  test "the status dry-run uses the host launcher and cannot build, create credentials, or access a target" do
    scratch = DesktopSetup.Test.TempDir.create!("desktop-status-launcher-dry-run")
    app_root = Path.join(scratch, "fixture-app")
    build_path = Path.join(scratch, "build")
    event_path = Path.join(scratch, "dry-run.events")
    bootstrap_path = Path.join(scratch, "dry-run.exs")
    File.mkdir_p!(app_root)
    File.mkdir_p!(build_path)
    write_fixture_project(app_root)
    build_path = physical_path!(build_path)
    File.write!(bootstrap_path, dry_run_source(event_path))

    on_exit(fn -> File.rm_rf(scratch) end)

    {output, process_exit_code} =
      run_fixture_mix(app_root, build_path, bootstrap_path, [
        {"DESKTOP_SETUP_STATUS_TEST_ADAPTERS", "1"}
      ])

    result = output |> String.split("\n") |> Enum.find_value(&decode_cli_json/1)

    assert process_exit_code == 0,
           "dry-run process failed: #{inspect(safe_output_summary(output, process_exit_code, event_path))}"

    assert result["status"] == "planned"
    assert result["exit_code"] == 0
    assert result["target"]["app_id"] == @target["app_id"]

    assert result["host_project"] == %{
             "app" => "desktop_status_cli_fixture",
             "project_root" => physical_path!(app_root),
             "app_id" => @target["app_id"],
             "target_arch" => "ios-simulator-arm64",
             "app_build_id" => String.duplicate("e", 64)
           }

    task_source = Path.join(Path.expand(File.cwd!()), "dev/mix/tasks/desktop.dev.status.ex")

    assert result["launcher"]["source_path"] == task_source
    assert result["launcher"]["compile_metadata_source_path"] == task_source

    assert result["launcher"]["source_sha256"] ==
             :crypto.hash(:sha256, File.read!(task_source)) |> Base.encode16(case: :lower)

    assert result["launcher"]["compile_metadata_source_matches_current_file"]
    assert result["launcher"]["loaded_beam_matches_file"]

    assert result["launcher"]["loaded_beam_sha256"] ==
             result["launcher"]["beam_sha256"]

    assert result["plan"] == %{
             "bundle" => "not_built",
             "credentials" => "not_started",
             "host_listener" => "not_started",
             "target_access" => "not_started"
           }

    assert read_events(event_path) == [
             "task_run_entered",
             "execute_entered",
             "dev_environment_valid",
             "host_project_verified",
             "options_parsed"
           ]

    refute output =~ "unexpected_bundle_build"
    refute output =~ "unexpected_target_callbacks"
    refute output =~ "unexpected_credentials"
  end

  test "the library checkout fails with host_project_required before any adapters run" do
    scratch = DesktopSetup.Test.TempDir.create!("desktop-status-library-root-guard")
    build_path = Path.join(scratch, "build")
    event_path = Path.join(scratch, "library-root.events")
    bootstrap_path = Path.join(scratch, "library-root.exs")
    File.mkdir_p!(build_path)
    build_path = physical_path!(build_path)
    File.write!(bootstrap_path, library_root_guard_source(event_path))

    on_exit(fn -> File.rm_rf(scratch) end)

    {output, process_exit_code} =
      run_fixture_mix(Path.expand(File.cwd!()), build_path, bootstrap_path, [
        {"DESKTOP_SETUP_STATUS_TEST_ADAPTERS", "1"}
      ])

    result = output |> String.split("\n") |> Enum.find_value(&decode_cli_json/1)

    assert process_exit_code == 0
    assert output =~ "library_project_app=:desktop_setup"
    assert result["status"] == "blocked"
    assert result["failure_code"] == "host_project_required"

    assert result["diagnostic"] == %{
             "schema_version" => 1,
             "stage" => "preflight",
             "reason" => "host_project_required",
             "source" => "task"
           }

    assert result["cleanup"] == %{
             "host_listener" => "not_started",
             "target_files" => "not_started",
             "replay_guard" => "not_started",
             "credentials" => "not_started"
           }

    assert read_events(event_path) == [
             "task_run_entered",
             "execute_entered",
             "dev_environment_valid"
           ]

    refute output =~ "unexpected_bundle_build"
    refute output =~ "unexpected_target_callbacks"
    refute output =~ "unexpected_credentials"
  end

  test "the launcher rejects a host app with a malformed app_build_id before dry-run planning" do
    scratch = DesktopSetup.Test.TempDir.create!("desktop-status-invalid-build-id")
    app_root = Path.join(scratch, "fixture-app")
    build_path = Path.join(scratch, "build")
    event_path = Path.join(scratch, "invalid-build-id.events")
    bootstrap_path = Path.join(scratch, "invalid-build-id.exs")
    File.mkdir_p!(app_root)
    File.mkdir_p!(build_path)
    write_fixture_project(app_root)
    build_path = physical_path!(build_path)
    File.write!(bootstrap_path, invalid_build_id_source(event_path))

    on_exit(fn -> File.rm_rf(scratch) end)

    {output, process_exit_code} =
      run_fixture_mix(app_root, build_path, bootstrap_path, [
        {"DESKTOP_SETUP_STATUS_TEST_ADAPTERS", "1"}
      ])

    result = output |> String.split("\n") |> Enum.find_value(&decode_cli_json/1)

    assert process_exit_code == 0
    assert result["status"] == "blocked"
    assert result["failure_code"] == "host_project_required"
    assert result["error"] =~ "app_build_id"

    assert read_events(event_path) == [
             "task_run_entered",
             "execute_entered",
             "dev_environment_valid"
           ]
  end

  defp run_cli_case(app_root, build_path, bundle_path, scratch, scenario) do
    event_path = Path.join(scratch, "#{scenario}.events")
    bootstrap_path = Path.join(scratch, "#{scenario}.exs")
    task_source_path = Path.join(Path.expand(File.cwd!()), "dev/mix/tasks/desktop.dev.status.ex")
    {:module, _task} = Code.ensure_loaded(Mix.Tasks.Desktop.Dev.Status)

    task_source_sha256 =
      :crypto.hash(:sha256, File.read!(task_source_path)) |> Base.encode16(case: :lower)

    File.write!(
      bootstrap_path,
      bootstrap_source(
        event_path,
        bundle_path,
        scenario,
        build_path,
        task_source_path,
        task_source_sha256
      )
    )

    args = [
      "exec",
      "elixir@1.19.5-otp-28",
      "erlang@28.3.1",
      "--",
      "mix",
      "run",
      "--no-start",
      bootstrap_path,
      "--",
      "--os",
      "ios",
      "--device",
      @target["device"],
      "--app-id",
      @target["app_id"],
      "--target-arch",
      "ios-simulator-arm64",
      "--confirm-target-access"
    ]

    env = [
      {"MIX_ENV", "dev"},
      {"MIX_TARGET", "ios"},
      {"MIX_BUILD_PATH", build_path},
      {"MIX_OS_CONCURRENCY_LOCK", "0"},
      {"DESKTOP_SETUP_STATUS_TEST_ADAPTERS", "1"}
    ]

    {output, process_exit_code} =
      System.cmd(System.find_executable("mise") || "mise", args,
        cd: app_root,
        env: env,
        stderr_to_stdout: true
      )

    json =
      output
      |> String.split("\n")
      |> Enum.find_value(&decode_cli_json/1)

    assert is_map(json),
           "Mix CLI did not emit a JSON result: #{inspect(safe_output_summary(output, process_exit_code, event_path))}"

    %{
      output: output,
      process_exit_code: process_exit_code,
      json: json,
      events: read_events(event_path)
    }
  end

  defp decode_cli_json(line) do
    with true <- String.starts_with?(String.trim_leading(line), "{"),
         decoded when is_map(decoded) <- :json.decode(String.trim(line)),
         true <- decoded["operation"] == "dev.status" do
      decoded
    else
      _ -> nil
    end
  rescue
    _ -> nil
  catch
    _, _ -> nil
  end

  defp run_dev_hook_probe(app_root, build_path, scratch) do
    script_path = Path.join(scratch, "dev-hook-probe.exs")
    event_path = Path.join(scratch, "dev-hook-probe.events")

    File.write!(
      script_path,
      """
      task = Mix.Tasks.Desktop.Dev.Status
      true = Code.ensure_loaded?(task)
      Application.put_env(Mix.Project.config()[:app], :desktop_devex_status, %{
      app_id: #{inspect(@target["app_id"])},
      target_arch: "ios-simulator-arm64",
      app_build_id: String.duplicate("d", 64),
      runtime_profile: %{database: "none", nifs: "none"},
      status_module_allowlist: ["DesktopSetup.Devex.RuntimeStatus"]
      })

      Process.put(:desktop_setup_status_task_test_adapters, %{
        trace: fn _event -> IO.puts("status_test_adapter_hook_consumed") end
      })

      IO.puts("status_test_adapter_hook_active=\#{task.test_adapter_hook_active?()}")

      try do
        Mix.Task.run("desktop.dev.status", [
          "--os", "ios",
          "--device", #{inspect(@target["device"])},
          "--app-id", #{inspect(@target["app_id"])},
          "--target-arch", "ios-simulator-arm64"
        ])
      rescue
        Mix.Error -> :ok
      end
      """
    )

    args = [
      "exec",
      "elixir@1.19.5-otp-28",
      "erlang@28.3.1",
      "--",
      "mix",
      "run",
      "--no-start",
      script_path
    ]

    env = [
      {"MIX_ENV", "dev"},
      {"MIX_TARGET", "ios"},
      {"MIX_BUILD_PATH", build_path},
      {"MIX_OS_CONCURRENCY_LOCK", "0"}
    ]

    {output, process_exit_code} =
      System.cmd(System.find_executable("mise") || "mise", args,
        cd: app_root,
        env: env,
        stderr_to_stdout: true
      )

    json =
      output
      |> String.split("\n")
      |> Enum.find_value(&decode_cli_json/1)

    assert is_map(json),
           "dev hook probe emitted no task JSON: #{inspect(safe_output_summary(output, process_exit_code, event_path))}"

    %{output: output, process_exit_code: process_exit_code, json: json}
  end

  defp read_events(path) do
    case File.read(path) do
      {:ok, contents} -> String.split(contents, "\n", trim: true)
      {:error, :enoent} -> []
    end
  end

  defp safe_output_summary(output, process_exit_code, event_path) do
    lines = String.split(output, "\n", trim: true)

    classes =
      lines
      |> Enum.take(20)
      |> Enum.map(fn line ->
        cond do
          String.starts_with?(line, "==>") -> :dependency_banner
          String.starts_with?(line, "Compiling ") -> :compile_progress
          String.starts_with?(line, "Generated ") -> :compile_complete
          String.starts_with?(line, "warning:") -> :compiler_warning
          String.starts_with?(line, "** (") -> :elixir_error
          String.contains?(line, "could not find task") -> :task_not_found
          String.contains?(line, "failed to start Mix.PubSub") -> :mix_listener_failure
          not is_nil(decode_cli_json(line)) -> :json_result
          true -> :other
        end
      end)

    exception_class =
      lines
      |> Enum.find(&String.starts_with?(&1, "** ("))
      |> case do
        nil -> nil
        line -> Regex.run(~r/^\*\* \(([^)]+)\)/, line, capture: :all_but_first) |> List.first()
      end

    output_lower = String.downcase(output)

    safe_error_kind =
      cond do
        String.contains?(output_lower, "could not find task") ->
          :task_not_found

        String.contains?(output_lower, "could not find hex") ->
          :missing_hex_dependency

        String.contains?(output_lower, "failed to start mix.pubsub") ->
          :mix_pubsub_start_failed

        String.contains?(output_lower, "could not find") ->
          :mix_dependency_or_project_not_found

        String.contains?(output_lower, "failed to compile") ->
          :compile_failed

        String.contains?(output_lower, "desktop.dev.status blocked") ->
          :task_blocked

        String.contains?(output_lower, "hex") and String.contains?(output_lower, "dependency") ->
          :hex_dependency_failure

        true ->
          :other_mix_error
      end

    frames =
      lines
      |> Enum.flat_map(fn line ->
        case Regex.run(~r/^\s+\(([^)]+)\)\s+([^:]+):/, line, capture: :all_but_first) do
          [runtime, source] -> ["#{runtime}:#{Path.basename(source)}"]
          _ -> []
        end
      end)
      |> Enum.take(8)

    markers =
      [
        {"task_name", "desktop.dev.status"},
        {"project_file", "mix.exs"},
        {"project_not_found", "could not find project"},
        {"task_not_found", "could not find task"},
        {"hex", "hex"},
        {"dependency", "dependency"},
        {"pubsub", "pubsub"},
        {"compile", "compil"},
        {"not_found", "not found"},
        {"invalid", "invalid"},
        {"undefined", "undefined"},
        {"app_config", "app.config"}
      ]
      |> Enum.flat_map(fn {label, marker} ->
        if String.contains?(output_lower, marker), do: [label], else: []
      end)

    %{
      process_exit_code: process_exit_code,
      output_bytes: byte_size(output),
      line_classes: classes,
      exception_class: exception_class,
      safe_error_kind: safe_error_kind,
      frames: frames,
      markers: markers,
      events: read_events(event_path)
    }
  end

  defp write_fixture_project(app_root) do
    source_root = Path.expand(File.cwd!())
    owl_path = Path.join([app_root, "deps", "owl"])

    File.mkdir_p!(Path.join(app_root, "config"))
    File.mkdir_p!(Path.join(owl_path, "lib"))
    File.write!(Path.join(app_root, "config/config.exs"), "import Config\n")
    File.write!(Path.join(owl_path, "lib/owl.ex"), "defmodule Owl, do: nil\n")

    File.write!(
      Path.join(owl_path, "mix.exs"),
      """
      defmodule Owl.FixtureProject do
        use Mix.Project

        def project, do: [app: :owl, version: "0.8.0", elixir: "~> 1.12"]
        def application, do: [extra_applications: [:logger]]
      end
      """
    )

    File.write!(
      Path.join(app_root, "mix.exs"),
      """
      defmodule DesktopStatusCLI.FixtureProject do
        use Mix.Project

        def project do
          [
            app: :desktop_status_cli_fixture,
            version: "0.1.0",
            elixir: "~> 1.19",
            deps: [
              {:desktop_setup, path: #{inspect(source_root)}, only: :dev, env: :dev},
              {:owl, path: #{inspect(owl_path)}, runtime: false, override: true}
            ]
          ]
        end

        def application, do: [extra_applications: [:logger]]
      end
      """
    )
  end

  defp physical_path!(path) do
    {physical, 0} = System.cmd("/bin/pwd", ["-P"], cd: path)
    String.trim(physical)
  end

  defp bootstrap_source(
         event_path,
         bundle_path,
         scenario,
         build_path,
         task_source_path,
         task_source_sha256
       ) do
    target = @target

    bundle_args = [
      "--os",
      "ios",
      "--device",
      target["device"],
      "--app-id",
      target["app_id"],
      "--target-arch",
      "ios-simulator-arm64"
    ]

    """
    app = Mix.Project.config()[:app]

    Application.put_env(app, :desktop_devex_status, %{
      app_id: #{inspect(target["app_id"])},
      target_arch: "ios-simulator-arm64",
      app_build_id: String.duplicate("c", 64),
      runtime_profile: %{database: "none", nifs: "none"},
      status_module_allowlist: ["DesktopSetup.Devex.RuntimeStatus"]
    })

    defmodule DesktopSetup.StatusCLIFixture.Listener do
      def open(0, _ssl_options) do
        trace(:listener_open)
        {:ok, %{port: 43121}}
      end

      def serve_once(_listener, _adapter_options, _timeout_ms, _now) do
        trace(:listener_request)
        {:error, :target_request_timeout}
      end

      def close(_listener) do
        trace(:listener_close)
        :ok
      end

      defp trace(event), do: File.write!(#{inspect(event_path)}, Atom.to_string(event) <> "\\n", [:append])
    end

    trace = fn event ->
      File.write!(#{inspect(event_path)}, Atom.to_string(event) <> "\\n", [:append])
    end

    callbacks = fn _target ->
      trace.(:target_callbacks)

      %{
        stage: fn _bundle, _bootstrap, _target -> trace.(:target_stage); :ok end,
        launch: fn _target -> trace.(:target_launch); :ok end,
        diagnostic: fn _target ->
          trace.(:target_diagnostic_read)
          {:ok, %{"schema_version" => 1, "stage" => "tls_handshake", "reason" => "connection_failed", "source" => "target"}}
        end,
        cleanup: fn _target ->
          trace.(:target_cleanup)
          if #{inspect(scenario)} == :target_cleanup_fails, do: {:error, :fixture_cleanup_failure}, else: :ok
        end
      }
    end

    session_adapters = %{
      listener_module: DesktopSetup.StatusCLIFixture.Listener,
      start_replay_guard: fn ->
        trace.(:replay_guard_start)

        if #{inspect(scenario)} == :replay_guard_fails do
          {:error, :fixture_guard_start_failure}
        else
          pid = spawn(fn -> receive do :stop -> :ok end end)
          {:ok, pid}
        end
      end,
      stop_replay_guard: fn pid ->
        send(pid, :stop)
        trace.(:replay_guard_cleanup)
        :ok
      end,
      cleanup_credentials: fn _credentials ->
        trace.(:credentials_cleanup)
        :ok
      end,
      run_status_session: fn options ->
        trace.(:host_session_enter)

        if #{inspect(scenario)} == :host_session_raises do
          raise "fixture-only-raw-detail"
        else
          apply(DesktopSetup.Devex.StatusHostSession, :run, [
            Map.put(options, :listener_module, DesktopSetup.StatusCLIFixture.Listener)
          ])
        end
      end
    }

    Process.put(:desktop_setup_status_task_test_adapters, %{
      trace: trace,
      build_bundle: fn args ->
        trace.(:bundle_build)

        if args == #{inspect(bundle_args)} do
          {:ok, %{"target" => #{inspect(target)}, "artifact_ref" => %{"path" => #{inspect(bundle_path)}}}}
        else
          {:error, :fixture_bundle_args_invalid}
        end
      end,
      target_callbacks: callbacks,
      generate_credentials: fn ->
        trace.(:credentials_generate)

        {:ok, %{
          __struct__: DesktopSetup.Devex.StatusCredentials.Session,
          certificate_der: "fixture-certificate",
          capability: String.duplicate("A", 43),
          ssl_options: [],
          directory: "/fixture-only"
        }}
      end,
      session_adapters: session_adapters
    })

    task = Mix.Tasks.Desktop.Dev.Status
    task_loaded? = Code.ensure_loaded?(task)

    if task_loaded? do
      beam_path = :code.which(task) |> List.to_string()

      beam_source =
        case :beam_lib.chunks(String.to_charlist(beam_path), [:compile_info]) do
          {:ok, {_module, chunks}} ->
            case Keyword.get(chunks, :compile_info, %{})[:source] do
              path when is_list(path) -> List.to_string(path)
              _ -> ""
            end

          _ ->
            ""
        end

      relative_beam = Path.relative_to(Path.expand(beam_path), #{inspect(build_path)})

      under_build_path? =
        Path.type(relative_beam) != :absolute and not String.starts_with?(relative_beam, "..")

      current_task_source? =
        function_exported?(task, :execute, 2) and under_build_path? and
          Path.expand(beam_source) == #{inspect(task_source_path)} and
          (:crypto.hash(:sha256, File.read!(beam_source)) |> Base.encode16(case: :lower)) ==
            #{inspect(task_source_sha256)}

      task_source_hash_matches? =
        (:crypto.hash(:sha256, File.read!(beam_source)) |> Base.encode16(case: :lower)) ==
          #{inspect(task_source_sha256)}

      adapter_hook_active? =
        function_exported?(task, :test_adapter_hook_active?, 0) and
          apply(task, :test_adapter_hook_active?, [])

      if current_task_source? and adapter_hook_active? do
        trace.(:task_beam_verified)
        task_args =
          case System.argv() do
            ["--" | args] -> args
            args -> args
          end

        Mix.Task.run("desktop.dev.status", task_args)
      else
        trace.(:task_beam_rejected)
        trace.(if function_exported?(task, :execute, 2), do: :task_execute_exported, else: :task_execute_missing)
        trace.(if under_build_path?, do: :task_beam_within_build, else: :task_beam_outside_build)
        trace.(if Path.expand(beam_source) == #{inspect(task_source_path)}, do: :task_source_matches, else: :task_source_mismatch)
        trace.(if task_source_hash_matches?, do: :task_source_hash_matches, else: :task_source_hash_mismatch)
        trace.(if adapter_hook_active?, do: :test_adapter_hook_active, else: :test_adapter_hook_inactive)
        System.halt(86)
      end
    else
      trace.(:task_beam_rejected)
      System.halt(86)
    end
    """
  end

  defp bundle_attrs do
    %{
      target: @target,
      target_arch: "ios-simulator-arm64",
      app: :desktop_setup,
      app_version: "0.2.0",
      app_build_id: String.duplicate("c", 64),
      runtime_profile: %{"database" => "none", "nifs" => "none"},
      status_module_allowlist: [RuntimeStatus]
    }
  end

  defp decode_default_preflight_json(line) do
    with true <- String.starts_with?(String.trim_leading(line), "{"),
         decoded when is_map(decoded) <- :json.decode(String.trim(line)),
         true <- decoded["operation"] == "fixture.status.default_bundle_preflight" do
      decoded
    else
      _ -> nil
    end
  rescue
    _ -> nil
  catch
    _, _ -> nil
  end

  defp dry_run_source(event_path) do
    target = @target

    """
    app = Mix.Project.config()[:app]

    Application.put_env(app, :desktop_devex_status, %{
      app_id: #{inspect(target["app_id"])},
      target_arch: "ios-simulator-arm64",
      app_build_id: String.duplicate("e", 64),
      runtime_profile: %{database: "none", nifs: "none"},
      status_module_allowlist: ["DesktopSetup.Devex.RuntimeStatus"]
    })

    trace = fn event ->
      File.write!(#{inspect(event_path)}, Atom.to_string(event) <> "\\n", [:append])
    end

    Process.put(:desktop_setup_status_task_test_adapters, %{
      trace: trace,
      build_bundle: fn _args ->
        trace.(:unexpected_bundle_build)
        {:error, :dry_run_must_not_build_bundle}
      end,
      target_callbacks: fn _target ->
        trace.(:unexpected_target_callbacks)
        %{}
      end,
      generate_credentials: fn ->
        trace.(:unexpected_credentials)
        {:error, :dry_run_must_not_create_credentials}
      end
    })

    task = Mix.Tasks.Desktop.Dev.Status
    true = Code.ensure_loaded?(task)
    true = task.test_adapter_hook_active?()

    Mix.Task.run("desktop.dev.status", [
      "--os", "ios",
      "--device", #{inspect(target["device"])},
      "--app-id", #{inspect(target["app_id"])},
      "--target-arch", "ios-simulator-arm64",
      "--dry-run"
    ])
    """
  end

  defp library_root_guard_source(event_path) do
    target = @target

    """
    task = Mix.Tasks.Desktop.Dev.Status
    true = Code.ensure_loaded?(task)
    Application.delete_env(Mix.Project.config()[:app], :desktop_devex_status)
    IO.puts("library_project_app=#{inspect(Mix.Project.config()[:app])}")

    trace = fn event ->
      File.write!(#{inspect(event_path)}, Atom.to_string(event) <> "\\n", [:append])
    end

    Process.put(:desktop_setup_status_task_test_adapters, %{
      trace: trace,
      build_bundle: fn _args ->
        trace.(:unexpected_bundle_build)
        {:error, :host_project_guard_failed}
      end,
      target_callbacks: fn _target ->
        trace.(:unexpected_target_callbacks)
        %{}
      end,
      generate_credentials: fn ->
        trace.(:unexpected_credentials)
        {:error, :host_project_guard_failed}
      end
    })

    true = task.test_adapter_hook_active?()

    try do
      Mix.Task.run("desktop.dev.status", [
        "--os", "ios",
        "--device", #{inspect(target["device"])},
        "--app-id", #{inspect(target["app_id"])},
        "--target-arch", "ios-simulator-arm64",
        "--confirm-target-access"
      ])
    rescue
      Mix.Error -> :ok
    end
    """
  end

  defp invalid_build_id_source(event_path) do
    target = @target

    """
    app = Mix.Project.config()[:app]

    Application.put_env(app, :desktop_devex_status, %{
      app_id: #{inspect(target["app_id"])},
      target_arch: "ios-simulator-arm64",
      app_build_id: "invalid-build-id",
      runtime_profile: %{database: "none", nifs: "none"},
      status_module_allowlist: ["DesktopSetup.Devex.RuntimeStatus"]
    })

    trace = fn event ->
      File.write!(#{inspect(event_path)}, Atom.to_string(event) <> "\\n", [:append])
    end

    Process.put(:desktop_setup_status_task_test_adapters, %{
      trace: trace,
      build_bundle: fn _args ->
        trace.(:unexpected_bundle_build)
        {:error, :invalid_host_config_was_not_rejected}
      end,
      target_callbacks: fn _target ->
        trace.(:unexpected_target_callbacks)
        %{}
      end,
      generate_credentials: fn ->
        trace.(:unexpected_credentials)
        {:error, :invalid_host_config_was_not_rejected}
      end
    })

    true = Mix.Tasks.Desktop.Dev.Status.test_adapter_hook_active?()

    try do
      Mix.Task.run("desktop.dev.status", [
        "--os", "ios",
        "--device", #{inspect(target["device"])},
        "--app-id", #{inspect(target["app_id"])},
        "--target-arch", "ios-simulator-arm64",
        "--dry-run"
      ])
    rescue
      Mix.Error -> :ok
    end
    """
  end

  defp run_fixture_mix(app_root, build_path, bootstrap_path, extra_env) do
    args = [
      "exec",
      "elixir@1.19.5-otp-28",
      "erlang@28.3.1",
      "--",
      "mix",
      "run",
      "--no-start",
      bootstrap_path
    ]

    env = [
      {"MIX_ENV", "dev"},
      {"MIX_TARGET", "ios"},
      {"MIX_BUILD_PATH", build_path},
      {"MIX_OS_CONCURRENCY_LOCK", "0"}
      | extra_env
    ]

    System.cmd(System.find_executable("mise") || "mise", args,
      cd: app_root,
      env: env,
      stderr_to_stdout: true
    )
  end

  defp default_bundle_preflight_source(event_path) do
    """
    alias DesktopSetup.Devex.StatusDevBundle

    target = %{
      "os" => "ios",
      "device" => "11111111-2222-3333-4444-555555555555",
      "app_id" => "com.example.StatusPreflightFixture"
    }

    app = Mix.Project.config()[:app]

    Application.put_env(app, :desktop_devex_status, %{
      app_id: target["app_id"],
      target_arch: "ios-simulator-arm64",
      app_build_id: String.duplicate("b", 64),
      runtime_profile: %{database: "none", nifs: "none"},
      status_module_allowlist: ["StatusPreflightFixtureWeb.Router"]
    })

    trace = fn event ->
      File.write!(#{inspect(event_path)}, Atom.to_string(event) <> "\\n", [:append])
    end

    callbacks = fn received_target ->
      trace.(:bundle_target_callbacks_ready)

      if received_target == target do
        %{
          stage: fn _bundle, _bootstrap, _target ->
            trace.(:unexpected_target_stage)
            :ok
          end,
          launch: fn _target ->
            trace.(:unexpected_target_launch)
            :ok
          end,
          cleanup: fn _target ->
            trace.(:unexpected_target_cleanup)
            :ok
          end
        }
      else
        %{}
      end
    end

    generate_credentials = fn ->
      trace.(:credential_generator_boundary)
      {:error, :fixture_stops_before_credentials}
    end

    Process.put(:desktop_setup_status_task_test_adapters, %{
      trace: trace,
      target_callbacks: callbacks,
      generate_credentials: generate_credentials
    })

    task = Mix.Tasks.Desktop.Dev.Status
    true = Code.ensure_loaded?(task)
    true = task.test_adapter_hook_active?()

    args = [
      "--os",
      target["os"],
      "--device",
      target["device"],
      "--app-id",
      target["app_id"],
      "--target-arch",
      "ios-simulator-arm64",
      "--confirm-target-access"
    ]

    try do
      Mix.Task.run("desktop.dev.status", args)
    rescue
      Mix.Error -> :ok
    end

    bundle_parent =
      Path.join([
        Mix.Project.build_path(),
        "dev",
        "desktop_dev",
        "status-bundles",
        "ios",
        "ios-simulator-arm64"
      ])

    bundle_dirs =
      bundle_parent
      |> Path.join("*")
      |> Path.wildcard()
      |> Enum.filter(&File.dir?/1)

    bundle =
      case bundle_dirs do
        [path] ->
          case StatusDevBundle.verify(path) do
            {:ok, verified} ->
              %{
                "verified" => true,
                "bundle_id" => verified.manifest["bundle_id"],
                "module_count" => length(verified.manifest["modules"])
              }

            _ ->
              %{"verified" => false}
          end

        _ ->
          %{"verified" => false}
      end

    events =
      case File.read(#{inspect(event_path)}) do
        {:ok, contents} -> String.split(contents, "\\n", trim: true)
        _ -> []
      end

    IO.puts(
      :json.encode(%{
        "operation" => "fixture.status.default_bundle_preflight",
        "project_app" => Atom.to_string(app),
        "mix_environment" => Atom.to_string(Mix.env()),
        "bundle_verified" => bundle["verified"],
        "bundle_id" => bundle["bundle_id"],
        "bundle_module_count" => bundle["module_count"],
        "events" => events
      })
    )
    """
  end
end
