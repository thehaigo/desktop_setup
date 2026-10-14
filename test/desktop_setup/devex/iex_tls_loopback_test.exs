defmodule DesktopSetup.Devex.IexTLSLoopbackTest do
  use ExUnit.Case, async: false

  alias DesktopSetup.Devex.{
    IexCredentials,
    IexHostSession,
    IexSession,
    IexTargetRuntime,
    IexTLSClient,
    IexTLSHostListener
  }

  @target %{
    "app_id" => "com.example.desktopiexreloadacceptance",
    "app_build_id" => String.duplicate("a", 64),
    "device" => "12345678-1234-1234-1234-123456789abc",
    "elixir_version" => System.version(),
    "erts_version" => List.to_string(:erlang.system_info(:version)),
    "otp_release" => System.otp_release(),
    "os" => "ios",
    "target_arch" => "ios-simulator-arm64"
  }

  test "host and synthetic target exchange IEx frames over pinned TLS on IPv4 loopback" do
    assert {:ok, credentials} = IexCredentials.generate()

    try do
      assert {:ok, listener} = IexTLSHostListener.open(credentials.ssl_options)

      transport = %{
        kind: :ios_simulator_loopback,
        host_ip: {127, 0, 0, 1},
        host_port: listener.port
      }

      try do
        assert {:ok, capability} = Base.url_decode64(credentials.capability, padding: false)
        session_id = "iex-loopback-0001"
        options = session_options(transport, session_id)
        assert {:ok, host_session} = IexSession.open(@target, capability, options)
        assert {:ok, target_session} = IexSession.open(@target, capability, options)

        parent = self()

        target_task =
          Task.async(fn ->
            assert {:ok, channel} = IexTLSHostListener.accept(listener, transport, 5_000)

            IexTargetRuntime.serve(
              target_session,
              capability,
              channel,
              fn expression, binding, _session_id ->
                {value, next_binding} =
                  Code.eval_string(expression, binding, file: "iex://loopback")

                {:ok, inspect(value), next_binding}
              end,
              fn event ->
                send(parent, {:audit, event})
                :ok
              end
            )
          end)

        endpoint = %{
          "scheme" => "tls",
          "host" => "127.0.0.1",
          "port" => listener.port,
          "path" => "/v1/iex"
        }

        assert {:ok, channel} =
                 IexTLSClient.connect(endpoint, credentials.certificate_sha256, transport, 5_000)

        {:ok, input} = Agent.start_link(fn -> ["answer = 40\n", "answer + 2\n", "exit\n"] end)

        input_fun = fn ->
          Agent.get_and_update(input, fn
            [line | rest] -> {line, rest}
            [] -> {:eof, []}
          end)
        end

        output_fun = fn event ->
          send(parent, {:output, event})
          :ok
        end

        assert {:ok, %{evaluations: 2, status: "closed"}} =
                 IexHostSession.run(host_session, capability, channel, input_fun, output_fun)

        assert %{evaluations: 2, status: "closed"} = Task.await(target_task, 5_000)
        assert_received {:output, {:output, "40"}}
        assert_received {:output, {:output, "42"}}
        assert_received {:audit, first_event}
        refute Map.has_key?(first_event, "expression")
        refute Map.has_key?(first_event, "output")
      after
        assert :ok = IexTLSHostListener.close(listener)
      end
    after
      assert :ok = IexCredentials.cleanup(credentials)
    end
  end

  test "listener rejects a non-loopback transport before accepting a peer" do
    assert {:ok, credentials} = IexCredentials.generate()

    try do
      assert {:ok, listener} = IexTLSHostListener.open(credentials.ssl_options)

      try do
        assert {:error, :accept_failed} =
                 IexTLSHostListener.accept(
                   listener,
                   %{
                     kind: :ios_simulator_loopback,
                     host_ip: {192, 168, 1, 2},
                     host_port: listener.port
                   },
                   100
                 )
      after
        assert :ok = IexTLSHostListener.close(listener)
      end
    after
      assert :ok = IexCredentials.cleanup(credentials)
    end
  end

  defp session_options(transport, session_id) do
    %{
      target_identity_verified: true,
      target_access_confirmed: true,
      code_execution_confirmed: true,
      build_configuration: :debug,
      transport: transport,
      session_id: session_id,
      session_ttl_seconds: 120,
      idle_timeout_seconds: 30,
      max_evaluations: 8
    }
  end
end
