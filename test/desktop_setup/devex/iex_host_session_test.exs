defmodule DesktopSetup.Devex.IexHostSessionTest do
  use ExUnit.Case, async: true

  alias DesktopSetup.Devex.{IexHostSession, IexProtocol, IexSession, IexTargetRuntime, IexWire}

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

  @transport %{kind: :ios_simulator_loopback, host_ip: {127, 0, 0, 1}, host_port: 43_219}
  @capability :binary.copy(<<0x2A>>, 32)

  test "runs an interactive synthetic loopback session and closes both peers" do
    now = DateTime.utc_now()
    session_id = "iex-loopback-0001"
    assert {:ok, host_session} = IexSession.open(@target, @capability, options(session_id), now)
    assert {:ok, target_session} = IexSession.open(@target, @capability, options(session_id), now)

    parent = self()
    channel_id = make_ref()
    target_channel = channel(parent, channel_id)

    target_task =
      Task.async(fn -> IexTargetRuntime.serve(target_session, @capability, target_channel) end)

    host_channel = channel(target_task.pid, channel_id)

    {:ok, input_agent} =
      Agent.start_link(fn ->
        [
          "{System.otp_release(), :erlang.system_info(:version), System.version()}",
          "answer = 41",
          "answer + 1",
          :eof
        ]
      end)

    input_fun = fn ->
      Agent.get_and_update(input_agent, fn
        [next | rest] -> {next, rest}
        [] -> {:eof, []}
      end)
    end

    output_fun = fn event ->
      send(parent, {:iex_output, event})
      :ok
    end

    assert {:ok, %{evaluations: 3, status: "closed"}} =
             IexHostSession.run(host_session, @capability, host_channel, input_fun, output_fun)

    assert %{evaluations: 3, status: "closed"} = Task.await(target_task, 2_000)
    assert_receive {:iex_output, {:output, identity}}
    assert identity =~ System.otp_release()
    assert identity =~ List.to_string(:erlang.system_info(:version))
    assert identity =~ System.version()
    assert_receive {:iex_output, {:output, "41"}}
    assert_receive {:iex_output, {:output, "42"}}
  end

  test "classifies a target disconnect after an eval request without exposing its expression" do
    now = DateTime.utc_now()
    session_id = "iex-loopback-0003"
    sentinel = "private_eval_sentinel"
    assert {:ok, host_session} = IexSession.open(@target, @capability, options(session_id), now)
    assert {:ok, target_session} = IexSession.open(@target, @capability, options(session_id), now)

    parent = self()
    channel_id = make_ref()
    target_channel = channel(parent, channel_id)

    target_task =
      Task.async(fn ->
        hello = IexProtocol.hello(target_session, @capability)

        :ok = IexWire.send_frame(target_channel.socket, hello, target_channel.send_fun)

        {:ok, welcome} = IexWire.recv_frame(target_channel.socket, 2_000, target_channel.recv_fun)
        :ok = IexProtocol.validate_welcome(target_session, welcome)

        :ok =
          IexWire.send_frame(
            target_channel.socket,
            IexProtocol.ready(target_session),
            target_channel.send_fun
          )

        {:ok, _request} =
          IexWire.recv_frame(target_channel.socket, 2_000, target_channel.recv_fun)

        target_channel.close_fun.(target_channel.socket)
      end)

    host_channel = channel(target_task.pid, channel_id)

    output_fun = fn event ->
      send(parent, {:iex_output, event})
      :ok
    end

    assert {:error, :target_disconnected} =
             IexHostSession.run(
               host_session,
               @capability,
               host_channel,
               fn -> sentinel end,
               output_fun
             )

    assert :ok = Task.await(target_task, 2_000)
    refute inspect({:target_disconnected, session_id}) =~ sentinel
    refute_received {:iex_output, _}
  end

  test "reports a bounded send-owner category when an eval frame cannot be sent" do
    now = DateTime.utc_now()
    session_id = "iex-loopback-0005"
    assert {:ok, host_session} = IexSession.open(@target, @capability, options(session_id), now)
    assert {:ok, target_session} = IexSession.open(@target, @capability, options(session_id), now)

    parent = self()
    channel_id = make_ref()
    target_channel = channel(parent, channel_id)

    target_task =
      Task.async(fn ->
        :ok =
          IexWire.send_frame(
            target_channel.socket,
            IexProtocol.hello(target_session, @capability),
            target_channel.send_fun
          )

        {:ok, welcome} = IexWire.recv_frame(target_channel.socket, 2_000, target_channel.recv_fun)
        :ok = IexProtocol.validate_welcome(target_session, welcome)

        :ok =
          IexWire.send_frame(
            target_channel.socket,
            IexProtocol.ready(target_session),
            target_channel.send_fun
          )
      end)

    host_channel = channel(target_task.pid, channel_id)
    deliver = host_channel.send_fun

    send_fun = fn socket, bytes ->
      case IexWire.decode_frame(bytes) do
        {:ok, %{"operation" => "welcome"}} -> deliver.(socket, bytes)
        _ -> {:error, :not_owner}
      end
    end

    host_channel = Map.put(host_channel, :send_fun, send_fun)

    assert {:error, {:iex_failure, :target_request_send_failed, :not_owner}} =
             IexHostSession.run(
               host_session,
               @capability,
               host_channel,
               fn -> "6 * 7" end,
               fn event ->
                 send(parent, {:iex_output, event})
                 :ok
               end
             )

    assert :ok = Task.await(target_task, 2_000)
    refute_received {:iex_output, _}
  end

  test "does not request terminal input until the target acknowledges readiness" do
    now = DateTime.utc_now()
    session_id = "iex-loopback-0006"
    assert {:ok, host_session} = IexSession.open(@target, @capability, options(session_id), now)
    assert {:ok, target_session} = IexSession.open(@target, @capability, options(session_id), now)

    parent = self()
    channel_id = make_ref()
    target_channel = channel(parent, channel_id)

    target_task =
      Task.async(fn ->
        :ok =
          IexWire.send_frame(
            target_channel.socket,
            IexProtocol.hello(target_session, @capability),
            target_channel.send_fun
          )

        {:ok, welcome} = IexWire.recv_frame(target_channel.socket, 2_000, target_channel.recv_fun)
        :ok = IexProtocol.validate_welcome(target_session, welcome)
        :ok = target_channel.close_fun.(target_channel.socket)
        :ok
      end)

    assert {:error, :target_ready_invalid} =
             IexHostSession.run(
               host_session,
               @capability,
               channel(target_task.pid, channel_id),
               fn ->
                 send(parent, :terminal_input_requested)
                 "6 * 7"
               end,
               fn _event -> :ok end
             )

    assert :ok = Task.await(target_task, 2_000)
    refute_received :terminal_input_requested
  end

  test "target rejection audit keeps the reason category and omits request contents" do
    now = DateTime.utc_now()
    session_id = "iex-loopback-0004"
    sentinel = "private_eval_sentinel"
    assert {:ok, target_session} = IexSession.open(@target, @capability, options(session_id), now)

    parent = self()
    channel_id = make_ref()
    target_channel = channel(parent, channel_id)

    audit_fun = fn event ->
      send(parent, {:iex_audit, event})
      :ok
    end

    target_task =
      Task.async(fn ->
        IexTargetRuntime.serve(
          target_session,
          @capability,
          target_channel,
          &IexTargetRuntime.evaluate/3,
          audit_fun
        )
      end)

    host_channel = channel(target_task.pid, channel_id)
    assert {:ok, hello} = IexWire.recv_frame(host_channel.socket, 2_000, host_channel.recv_fun)
    assert :ok = IexProtocol.authenticate_hello(target_session, @capability, hello)

    assert :ok =
             IexWire.send_frame(
               host_channel.socket,
               IexProtocol.welcome(target_session),
               host_channel.send_fun
             )

    assert {:ok, ready} = IexWire.recv_frame(host_channel.socket, 2_000, host_channel.recv_fun)
    assert :ok = IexProtocol.validate_ready(target_session, ready)

    assert {:ok, request} =
             IexSession.build_request(target_session, :eval, sentinel, DateTime.utc_now())

    rejected_request =
      request
      |> Map.put("sequence", 2)
      |> Map.put("request_id", "#{session_id}-2")

    assert :ok = IexWire.send_frame(host_channel.socket, rejected_request, host_channel.send_fun)
    assert {:error, :request_rejected} = Task.await(target_task, 2_000)
    assert_receive {:iex_audit, audit}
    assert audit["operation"] == "eval"
    assert audit["status"] == "blocked"
    assert audit["reason"] == "request_rejected"
    refute inspect(audit) =~ sentinel
    refute inspect(audit) =~ Base.url_encode64(@capability, padding: false)
    refute Map.has_key?(audit, "request_id")
  end

  test "rejects an incorrect capability during the target hello" do
    now = DateTime.utc_now()
    session_id = "iex-loopback-0002"
    assert {:ok, host_session} = IexSession.open(@target, @capability, options(session_id), now)
    wrong_capability = :binary.copy(<<0x7B>>, 32)

    assert {:ok, target_session} =
             IexSession.open(@target, wrong_capability, options(session_id), now)

    parent = self()
    channel_id = make_ref()
    target_channel = channel(parent, channel_id)

    target_task =
      Task.async(fn ->
        IexTargetRuntime.serve(target_session, wrong_capability, target_channel)
      end)

    host_channel = channel(target_task.pid, channel_id)

    assert {:error, :target_authentication_failed} =
             IexHostSession.run(host_session, @capability, host_channel, fn -> :eof end, fn _ ->
               :ok
             end)

    assert {:error, :receive_failed} = Task.await(target_task, 2_000)
  end

  defp options(session_id) do
    %{
      target_identity_verified: true,
      target_access_confirmed: true,
      code_execution_confirmed: true,
      build_configuration: :debug,
      transport: @transport,
      session_id: session_id,
      session_ttl_seconds: 30,
      idle_timeout_seconds: 10,
      max_evaluations: 8
    }
  end

  defp channel(peer, channel_id) do
    socket = %{peer: peer, id: channel_id}

    %{
      socket: socket,
      transport: @transport,
      tls_ready: true,
      send_fun: fn %{peer: destination, id: id}, bytes ->
        send(destination, {:iex_wire, id, bytes})
        :ok
      end,
      recv_fun: &receive_bytes/3,
      close_fun: fn %{peer: destination, id: id} ->
        send(destination, {:iex_closed, id})
        :ok
      end
    }
  end

  defp receive_bytes(%{id: id}, requested, timeout_ms) do
    buffer_key = {__MODULE__, id}
    buffer = Process.get(buffer_key, <<>>)

    if byte_size(buffer) > 0 do
      count = min(requested, byte_size(buffer))
      <<chunk::binary-size(^count), rest::binary>> = buffer
      Process.put(buffer_key, rest)
      {:ok, chunk}
    else
      receive do
        {:iex_wire, ^id, bytes} ->
          Process.put(buffer_key, bytes)
          receive_bytes(%{id: id}, requested, timeout_ms)

        {:iex_closed, ^id} ->
          {:error, :closed}
      after
        timeout_ms ->
          {:error, :timeout}
      end
    end
  end
end
