defmodule DesktopSetup.Devex.IexControlTest do
  use ExUnit.Case, async: true

  alias DesktopSetup.Devex.{
    IexBootstrap,
    IexControl,
    IexDevBundle,
    IexSession,
    IexTLSHostListener,
    IexTargetRuntime,
    IexTLSClient,
    Observation,
    StatusCredentials
  }

  @host %{
    app: :desktop_iex_reload_acceptance,
    project_file: "/tmp/desktop_iex_reload_acceptance/mix.exs",
    config: %{
      app_id: "com.example.desktopiexreloadacceptance",
      app_build_id: String.duplicate("a", 64),
      target_arch: "ios-simulator-arm64"
    }
  }

  @multi_target_host %{
    app: :desktop_iex_reload_acceptance,
    project_file: "/tmp/desktop_iex_reload_acceptance/mix.exs",
    config: %{
      targets: %{
        "ios-simulator-arm64" => %{
          app_id: "com.example.DesktopIexReloadAcceptance",
          app_build_id: String.duplicate("b", 64)
        },
        "android-arm64-v8a" => %{
          app_id: "com.example.desktopiexreloadacceptance",
          app_build_id: String.duplicate("c", 64)
        }
      }
    }
  }

  @ios_args [
    "--os",
    "ios",
    "--device",
    "12345678-1234-1234-1234-123456789abc",
    "--app-id",
    "com.example.desktopiexreloadacceptance",
    "--target-arch",
    "ios-simulator-arm64"
  ]

  test "a plan names one exact simulator and reports that execution and credentials did not start" do
    assert {:ok, plan} = IexControl.plan(@ios_args ++ ["--plan"], "/tmp", @host)
    result = IexControl.planned_result(plan)

    assert result["status"] == "planned"
    assert result["target"]["device"] == "12345678-1234-1234-1234-123456789abc"
    assert result["target_build_id_is_independently_attested"] == false
    assert result["plan"]["support_bundle"] == "not_built"
    assert result["plan"]["credentials"] == "not_started"
    assert result["plan"]["host_listener"] == "not_started"
    assert result["plan"]["target_access"] == "not_started"
    assert result["plan"]["code_execution"] == "not_started"
    assert result["app_restart_required"] == true
    assert result["plan"]["app_restart"] == "not_started"

    json = result |> Observation.attach() |> :json.encode() |> IO.iodata_to_binary()
    assert json =~ "\"app_restart_required\":true"
  end

  test "both confirmations are required before build, credential, listener, or target callbacks" do
    parent = self()

    forbidden = fn _args ->
      send(parent, :side_effect_started)
      {:error, :unexpected}
    end

    adapters = %{
      build_bundle: fn _path, _target, _app ->
        send(parent, :bundle_build_started)
        {:error, :unexpected}
      end,
      generate_credentials: fn ->
        send(parent, :credentials_started)
        {:error, :unexpected}
      end,
      open_listener: forbidden,
      target_callbacks: forbidden
    }

    assert {:ok, result} = IexControl.execute(@ios_args, @host, adapters)
    assert result["status"] == "blocked"
    assert result["exit_code"] == 2
    assert result["cleanup"]["credentials"] == "not_started"
    refute_received :side_effect_started
    refute_received :bundle_build_started
    refute_received :credentials_started
  end

  test "the support bundle parent is created privately and refuses symlink components" do
    scratch = DesktopSetup.Test.TempDir.create!("desktop-iex-bundle-path")
    build_path = Path.join(scratch, "build")
    File.mkdir!(build_path)
    on_exit(fn -> File.rm_rf(scratch) end)

    bundle_id = String.duplicate("d", 64)

    assert {:ok, bundle_path} = IexControl.ensure_bundle_path(build_path, bundle_id)
    assert bundle_path == Path.join([build_path, "desktop_devex", "iex", bundle_id])

    for directory <- [Path.join(build_path, "desktop_devex"), Path.dirname(bundle_path)] do
      assert %{type: :directory, mode: mode} = File.stat!(directory)
      assert Bitwise.band(mode, 0o777) == 0o700
    end

    assert {:ok, ^bundle_path} = IexControl.ensure_bundle_path(build_path, bundle_id)

    unsafe_build_path = Path.join(scratch, "unsafe-build")
    outside_path = Path.join(scratch, "outside")
    File.mkdir!(unsafe_build_path)
    File.mkdir!(outside_path)
    assert :ok = File.ln_s(outside_path, Path.join(unsafe_build_path, "desktop_devex"))

    assert {:error, :unsafe_iex_bundle_parent} =
             IexControl.ensure_bundle_path(unsafe_build_path, bundle_id)

    refute File.exists?(Path.join(outside_path, "iex"))
  end

  test "app restart has a separate confirmation before any target operation" do
    parent = self()

    adapters = %{
      build_bundle: fn _path, _target, _app ->
        send(parent, :build_started)
        {:error, :unexpected}
      end
    }

    args = @ios_args ++ ["--confirm-target-access", "--confirm-code-execution"]
    assert {:ok, result} = IexControl.execute(args, @host, adapters)
    assert result["status"] == "blocked"
    assert result["error"] == "app restart confirmation is required"
    refute_received :build_started
  end

  test "code execution and target access still require restart confirmation" do
    args = @ios_args ++ ["--confirm-target-access", "--confirm-code-execution"]
    assert {:ok, result} = IexControl.execute(args, @host)
    assert result["status"] == "blocked"
    assert result["error"] == "app restart confirmation is required"
    assert result["plan"]["app_restart"] == "not_started"
  end

  test "target selection must match the host app and support only simulator or ADB reverse architectures" do
    assert {:error, :target_does_not_match_host_configuration} =
             IexControl.plan(
               List.replace_at(@ios_args, 7, "ios-device-arm64"),
               "/tmp",
               @host
             )

    assert {:error, :target_does_not_match_host_configuration} =
             IexControl.plan(
               List.replace_at(@ios_args, 1, "android"),
               "/tmp",
               @host
             )

    assert {:error, :target_does_not_match_host_configuration} =
             IexControl.plan(
               List.replace_at(@ios_args, 5, "com.example.other"),
               "/tmp",
               @host
             )
  end

  test "Android plan retains the explicit serial and architecture" do
    args = [
      "--os",
      "android",
      "--device",
      "emulator-5554",
      "--app-id",
      "com.example.desktopiexreloadacceptance",
      "--target-arch",
      "android-arm64-v8a",
      "--plan"
    ]

    host = put_in(@host, [:config, :target_arch], "android-arm64-v8a")
    assert {:ok, plan} = IexControl.plan(args, "/tmp", host)
    assert plan.target["os"] == "android"
    assert plan.target["device"] == "emulator-5554"
    assert plan.target["target_arch"] == "android-arm64-v8a"
  end

  test "one host configuration selects each platform's own app and native build identity" do
    ios_args = [
      "--os",
      "ios",
      "--device",
      "12345678-1234-1234-1234-123456789abc",
      "--app-id",
      "com.example.DesktopIexReloadAcceptance",
      "--target-arch",
      "ios-simulator-arm64",
      "--plan"
    ]

    android_args = [
      "--os",
      "android",
      "--device",
      "emulator-5554",
      "--app-id",
      "com.example.desktopiexreloadacceptance",
      "--target-arch",
      "android-arm64-v8a",
      "--plan"
    ]

    assert {:ok, ios_plan} = IexControl.plan(ios_args, "/tmp", @multi_target_host)
    assert ios_plan.target["app_build_id"] == String.duplicate("b", 64)
    assert ios_plan.target["app_id"] == "com.example.DesktopIexReloadAcceptance"

    assert {:ok, android_plan} =
             IexControl.plan(android_args, "/tmp", @multi_target_host)

    assert android_plan.target["app_build_id"] == String.duplicate("c", 64)
    assert android_plan.target["app_id"] == "com.example.desktopiexreloadacceptance"

    assert {:error, :target_does_not_match_host_configuration} =
             IexControl.plan(
               List.replace_at(android_args, 7, "android-x86_64"),
               "/tmp",
               @multi_target_host
             )
  end

  test "confirmed orchestration builds a temporary bundle and runs a synthetic target session" do
    scratch = DesktopSetup.Test.TempDir.create!("desktop-iex-control-loopback")
    bundle_path = Path.join(scratch, "support-bundle")
    task_key = {__MODULE__, :target_task}
    bootstrap_key = {__MODULE__, :bootstrap}
    output_owner = self()
    on_exit(fn -> File.rm_rf(scratch) end)

    {:ok, input} = Agent.start_link(fn -> ["6 * 7\n", "exit\n"] end)

    args =
      @ios_args ++
        ["--confirm-target-access", "--confirm-code-execution", "--confirm-app-restart"]

    adapters = %{
      build_bundle: fn _path, target, app -> IexDevBundle.build(bundle_path, target, app) end,
      target_callbacks: fn _target ->
        {:ok,
         %{
           stage: fn path, bootstrap, target ->
             assert {:ok, verified} = IexDevBundle.verify(path)
             assert verified.manifest["target"] == target
             Process.put(bootstrap_key, bootstrap)
             :ok
           end,
           launch: fn target ->
             bootstrap = Process.get(bootstrap_key)

             target_task =
               Task.async(fn ->
                 now = DateTime.utc_now()
                 assert {:ok, grant} = IexBootstrap.validate(bootstrap, target, now)
                 assert {:ok, capability} = IexBootstrap.decode_capability(grant)

                 assert {:ok, session} =
                          IexSession.open(
                            target,
                            capability,
                            IexBootstrap.session_options(grant, now),
                            now
                          )

                 assert {:ok, channel} =
                          IexTLSClient.connect(
                            grant.endpoint,
                            grant.server_certificate_sha256,
                            grant.transport,
                            5_000
                          )

                 IexTargetRuntime.serve(
                   session,
                   capability,
                   channel,
                   fn expression, binding, _session_id ->
                     {value, next_binding} = Code.eval_string(expression, binding)
                     {:ok, inspect(value), next_binding}
                   end
                 )
               end)

             Process.put(task_key, target_task)
             :ok
           end,
           cleanup: fn _target -> :ok end
         }}
      end,
      input_fun: fn ->
        Agent.get_and_update(input, fn
          [line | rest] -> {line, rest}
          [] -> {:eof, []}
        end)
      end,
      output_fun: fn event ->
        send(output_owner, {:iex_output, event})
        :ok
      end
    }

    assert {:ok, result} = IexControl.execute(args, @host, adapters)
    assert result["status"] == "succeeded"
    assert result["app_restart_required"] == true
    assert result["plan"]["app_restart"] == "terminated_and_relaunched"
    assert result["session"] == %{"evaluations" => 1, "status" => "closed"}
    assert result["target_build_id_is_independently_attested"] == false

    assert result["cleanup"] == %{
             "credentials" => "complete",
             "host_listener" => "complete",
             "target_files" => "complete"
           }

    assert {:output, "42"} = receive_output()
    assert %{status: "closed", evaluations: 1} = Task.await(Process.get(task_key), 5_000)
  end

  test "host send failures expose only a bounded transport category and confirm cleanup" do
    parent = self()

    capability = Base.url_encode64(:binary.copy(<<0x2A>>, 32), padding: false)

    credentials = %StatusCredentials.Session{
      certificate_der: "synthetic-certificate",
      certificate_sha256: String.duplicate("b", 64),
      capability: capability,
      ssl_options: [],
      directory: "/synthetic/credential-directory"
    }

    listener = %IexTLSHostListener{socket: :synthetic, port: 43_219}

    args =
      @ios_args ++
        ["--confirm-target-access", "--confirm-code-execution", "--confirm-app-restart"]

    adapters = %{
      build_bundle: fn _path, _target, _app -> {:ok, %{path: "/synthetic/iex-bundle"}} end,
      target_callbacks: fn _target ->
        {:ok,
         %{
           stage: fn _path, bootstrap, target ->
             assert bootstrap["target"] == target
             :ok
           end,
           launch: fn _target -> :ok end,
           cleanup: fn _target ->
             send(parent, :target_cleanup)
             :ok
           end
         }}
      end,
      generate_credentials: fn -> {:ok, credentials} end,
      cleanup_credentials: fn ^credentials ->
        send(parent, :credentials_cleanup)
        :ok
      end,
      open_listener: fn _ssl_options -> {:ok, listener} end,
      close_listener: fn ^listener ->
        send(parent, :listener_cleanup)
        :ok
      end,
      accept_target: fn ^listener, _transport, _timeout -> {:ok, %{socket: :synthetic}} end,
      run_host_session: fn _session, _capability, _channel, _input, _output ->
        {:error, {:iex_failure, :target_request_send_failed, :not_owner}}
      end
    }

    assert {:ok, result} = IexControl.execute(args, @host, adapters)
    assert result["status"] == "failed"
    assert result["error"] == "IEx session failed safely"
    assert result["error_code"] == "target_request_send_failed"
    assert result["failure_detail"] == "not_owner"

    assert result["cleanup"] == %{
             "credentials" => "complete",
             "host_listener" => "complete",
             "target_files" => "complete"
           }

    encoded = result |> Observation.attach() |> :json.encode() |> IO.iodata_to_binary()
    refute encoded =~ capability
    refute encoded =~ "synthetic-certificate"
    assert encoded =~ "not_owner"
    assert_received :credentials_cleanup
    assert_received :listener_cleanup
    assert_received :target_cleanup
  end

  defp receive_output do
    receive do
      {:iex_output, {:output, value}} -> {:output, value}
    after
      5_000 -> flunk("timed out waiting for the synthetic IEx output")
    end
  end
end
