defmodule DesktopSetup.Devex.IexSessionTest do
  use ExUnit.Case, async: true

  alias DesktopSetup.Devex.IexSession

  @now ~U[2026-10-11 12:00:00Z]
  @capability :binary.copy(<<0xA5>>, 32)
  @target %{
    "app_id" => "com.example.desktopiexreloadacceptance",
    "app_build_id" => String.duplicate("a", 64),
    "device" => "12345678-1234-1234-1234-123456789abc",
    "elixir_version" => "1.20.4",
    "erts_version" => "16.2",
    "otp_release" => "28",
    "os" => "ios",
    "target_arch" => "ios-simulator-arm64"
  }
  @ios_transport %{kind: :ios_simulator_loopback, host_ip: {127, 0, 0, 1}, host_port: 43_219}
  @android_target Map.merge(@target, %{
                    "os" => "android",
                    "device" => "emulator-5554",
                    "target_arch" => "android-arm64-v8a"
                  })
  @android_transport %{
    kind: :android_adb_reverse,
    host_bind_ip: {127, 0, 0, 1},
    device_connect_ip: {127, 0, 0, 1},
    host_port: 43_219,
    device_port: 43_220,
    adb_serial: "emulator-5554"
  }

  test "opening requires explicit user confirmations and a Debug build" do
    assert {:error, :target_identity_verification_required} =
             IexSession.open(@target, @capability, options(target_identity_verified: false), @now)

    assert {:error, :target_access_confirmation_required} =
             IexSession.open(@target, @capability, options(target_access_confirmed: false), @now)

    assert {:error, :code_execution_confirmation_required} =
             IexSession.open(@target, @capability, options(code_execution_confirmed: false), @now)

    assert {:error, :debug_build_required} =
             IexSession.open(
               @target,
               @capability,
               options(build_configuration: :release),
               @now
             )
  end

  test "a session accepts only simulator loopback or exact-serial adb reverse routes" do
    assert {:ok, %{transport: @ios_transport}} =
             IexSession.open(@target, @capability, options(), @now)

    assert {:ok, %{transport: @android_transport}} =
             IexSession.open(
               @android_target,
               @capability,
               options(transport: @android_transport),
               @now
             )

    public_route = %{kind: :ios_simulator_loopback, host_ip: {192, 168, 1, 20}, host_port: 43_219}

    assert {:error, :unsupported_or_external_transport} =
             IexSession.open(@target, @capability, options(transport: public_route), @now)

    wrong_serial = Map.put(@android_transport, :adb_serial, "other-device")

    assert {:error, :unsupported_or_external_transport} =
             IexSession.open(@android_target, @capability, options(transport: wrong_serial), @now)

    extra_route = Map.put(@ios_transport, :host_name, "public.example")

    assert {:error, :unsupported_or_external_transport} =
             IexSession.open(@target, @capability, options(transport: extra_route), @now)
  end

  test "the capability is hashed in memory and absent from inspect and requests" do
    assert {:ok, session} = IexSession.open(@target, @capability, options(), @now)
    assert session.capability_hash == :crypto.hash(:sha256, @capability)
    refute inspect(session) =~ Base.encode16(@capability)

    assert {:ok, request} = IexSession.build_request(session, :eval, "1 + 1", @now)
    refute Map.has_key?(request, "capability")
    refute inspect(request) =~ Base.encode16(@capability)
  end

  test "a session evaluates a sequence, retains binding, and closes after explicit close" do
    assert {:ok, session} = IexSession.open(@target, @capability, options(), @now)

    evaluator = fn expression, binding ->
      {value, next_binding} = Code.eval_string(expression, binding, file: "iex://fixture")
      {:ok, inspect(value), next_binding}
    end

    assert {:ok, bind_request} = IexSession.build_request(session, :eval, "answer = 41", @now)

    assert {:ok, bind_response, session} =
             IexSession.handle(session, @capability, bind_request, evaluator, @now)

    assert bind_response["output"] == "41"
    assert bind_response["session_state"] == "active"

    assert {:ok, read_request} = IexSession.build_request(session, :eval, "answer + 1", @now)

    assert {:ok, read_response, session} =
             IexSession.handle(session, @capability, read_request, evaluator, @now)

    assert read_response["output"] == "42"

    assert {:ok, close_request} = IexSession.build_request(session, :close, nil, @now)

    assert {:ok, close_response, closed} =
             IexSession.handle(session, @capability, close_request, evaluator, @now)

    assert close_response["status"] == "closed"
    assert closed.state == :closed
    assert closed.capability_hash == nil
    assert closed.binding == []
    assert {:error, :session_closed} = IexSession.build_request(closed, :eval, "1", @now)
  end

  test "host accepts only the current correlated response and advances its own sequence" do
    assert {:ok, host_session} = IexSession.open(@target, @capability, options(), @now)
    target_session = host_session

    evaluator = fn expression, binding ->
      {value, next_binding} = Code.eval_string(expression, binding, file: "iex://fixture")
      {:ok, inspect(value), next_binding}
    end

    assert {:ok, request} = IexSession.build_request(host_session, :eval, "answer = 41", @now)

    assert {:ok, response, target_session} =
             IexSession.handle(target_session, @capability, request, evaluator, @now)

    assert {:ok, host_session} = IexSession.accept_response(host_session, request, response, @now)
    assert host_session.next_sequence == 2
    assert host_session.evaluation_count == 1

    assert {:ok, request} = IexSession.build_request(host_session, :eval, "answer + 1", @now)

    assert {:ok, response, _target_session} =
             IexSession.handle(target_session, @capability, request, evaluator, @now)

    assert response["output"] == "42"

    stale_response = Map.put(response, "request_id", "iex-acceptance-0001-1")

    assert {:error, :response_correlation_failed} =
             IexSession.accept_response(host_session, request, stale_response, @now)
  end

  test "host closes after accepting the exact close acknowledgement" do
    assert {:ok, session} = IexSession.open(@target, @capability, options(), @now)
    assert {:ok, request} = IexSession.build_request(session, :close, nil, @now)

    assert {:ok, response, _closed_target} =
             IexSession.handle(session, @capability, request, fn _, _ -> flunk() end, @now)

    assert {:ok, closed_host} = IexSession.accept_response(session, request, response, @now)
    assert closed_host.state == :closed
    assert closed_host.capability_hash == nil
    assert closed_host.binding == []
  end

  test "a rejected capability closes the session without evaluating" do
    assert {:ok, session} = IexSession.open(@target, @capability, options(), @now)
    assert {:ok, request} = IexSession.build_request(session, :eval, "1 + 1", @now)

    evaluator = fn _expression, _binding -> flunk("invalid capability must not evaluate") end

    assert {:error, :authentication_failed, closed} =
             IexSession.handle(session, :binary.copy(<<0x11>>, 32), request, evaluator, @now)

    assert closed.state == :closed
    assert closed.capability_hash == nil
  end

  test "target identity and sequence are exact, and replay never runs twice" do
    assert {:ok, session} = IexSession.open(@target, @capability, options(), @now)
    assert {:ok, request} = IexSession.build_request(session, :eval, "6 * 7", @now)
    parent = self()

    evaluator = fn expression, binding ->
      send(parent, {:evaluated, expression})
      {value, next_binding} = Code.eval_string(expression, binding, file: "iex://fixture")
      {:ok, inspect(value), next_binding}
    end

    wrong_target = put_in(request["target"]["app_id"], "com.example.other")

    assert {:error, :request_rejected, _closed} =
             IexSession.handle(session, @capability, wrong_target, evaluator, @now)

    refute_received {:evaluated, _}

    assert {:ok, _response, next_session} =
             IexSession.handle(session, @capability, request, evaluator, @now)

    assert_received {:evaluated, "6 * 7"}

    assert {:error, :request_rejected, closed} =
             IexSession.handle(next_session, @capability, request, evaluator, @now)

    assert closed.state == :closed
    refute_received {:evaluated, _}
  end

  test "expiry, idle timeout, expression size, and evaluation count close or bound the session" do
    assert {:ok, short_session} =
             IexSession.open(@target, @capability, options(session_ttl_seconds: 5), @now)

    assert {:error, :session_expired, expired} =
             IexSession.handle(
               short_session,
               @capability,
               %{},
               fn _, _ -> flunk("expired session must not evaluate") end,
               DateTime.add(@now, 5, :second)
             )

    assert expired.state == :closed

    assert {:ok, idle_session} =
             IexSession.open(@target, @capability, options(idle_timeout_seconds: 1), @now)

    assert {:error, :session_idle_timeout, idle_closed} =
             IexSession.handle(
               idle_session,
               @capability,
               %{},
               fn _, _ -> flunk("idle session must not evaluate") end,
               DateTime.add(@now, 1, :second)
             )

    assert idle_closed.state == :closed

    assert {:error, :invalid_expression} =
             IexSession.build_request(
               idle_session,
               :eval,
               String.duplicate("x", IexSession.max_expression_bytes() + 1),
               @now
             )

    assert {:ok, limited_session} =
             IexSession.open(@target, @capability, options(max_evaluations: 1), @now)

    assert {:ok, request} = IexSession.build_request(limited_session, :eval, "40 + 2", @now)

    evaluator = fn expression, binding ->
      {value, next_binding} = Code.eval_string(expression, binding)
      {:ok, inspect(value), next_binding}
    end

    assert {:ok, %{"session_state" => "closed", "output" => "42"}, limited_closed} =
             IexSession.handle(limited_session, @capability, request, evaluator, @now)

    assert limited_closed.state == :closed
  end

  test "request deadlines are short and evaluation output never enters the audit record" do
    assert {:ok, session} = IexSession.open(@target, @capability, options(), @now)
    assert {:ok, request} = IexSession.build_request(session, :eval, "secret_expression()", @now)
    evaluator = fn _, binding -> {:ok, "secret_output", binding} end

    assert {:error, :request_expired, closed} =
             IexSession.handle(
               session,
               @capability,
               request,
               evaluator,
               DateTime.add(@now, 11, :second)
             )

    assert closed.state == :closed

    audit =
      IexSession.audit_event(session, request, %{
        "status" => "success",
        "output" => "secret_output"
      })

    refute inspect(audit) =~ "secret_expression"
    refute inspect(audit) =~ "secret_output"
    refute Map.has_key?(audit, "capability")
  end

  test "evaluation errors and oversized output return fixed diagnostics without payloads" do
    assert {:ok, session} = IexSession.open(@target, @capability, options(), @now)

    assert {:ok, request} =
             IexSession.build_request(session, :eval, "raise \"private detail\"", @now)

    assert {:ok, error_response, session} =
             IexSession.handle(
               session,
               @capability,
               request,
               fn _, _ -> raise "private detail" end,
               @now
             )

    assert error_response["reason"] == "evaluation_failed"
    refute Map.has_key?(error_response, "output")
    refute inspect(error_response) =~ "private detail"

    assert {:ok, large_request} =
             IexSession.build_request(session, :eval, "make_large_output()", @now)

    oversized = String.duplicate("x", IexSession.max_output_bytes() + 1)

    assert {:ok, oversized_response, _session} =
             IexSession.handle(
               session,
               @capability,
               large_request,
               fn _, binding -> {:ok, oversized, binding} end,
               @now
             )

    assert oversized_response["reason"] == "output_too_large"
    refute Map.has_key?(oversized_response, "output")
  end

  test "an evaluator that exceeds the request deadline is terminated and closes the session" do
    assert {:ok, session} = IexSession.open(@target, @capability, options(), @now)
    assert {:ok, request} = IexSession.build_request(session, :eval, "wait_forever()", @now)

    assert {:ok, response, closed} =
             IexSession.handle(
               session,
               @capability,
               request,
               fn _, binding ->
                 Process.sleep(5_000)
                 {:ok, "late", binding}
               end,
               @now,
               20
             )

    assert response["reason"] == "request_timeout"
    assert response["session_state"] == "closed"
    assert closed.state == :closed
    assert closed.capability_hash == nil
    assert closed.binding == []
  end

  test "evaluation runtime is clipped to the request's remaining expiry" do
    assert {:ok, session} = IexSession.open(@target, @capability, options(), @now)
    assert {:ok, request} = IexSession.build_request(session, :eval, "wait_forever()", @now)

    request =
      request
      |> Map.put("issued_at", @now |> DateTime.add(-9_950, :millisecond) |> DateTime.to_iso8601())
      |> Map.put("expires_at", @now |> DateTime.add(50, :millisecond) |> DateTime.to_iso8601())

    started_at = System.monotonic_time(:millisecond)

    assert {:ok, response, closed} =
             IexSession.handle(
               session,
               @capability,
               request,
               fn _, binding ->
                 Process.sleep(5_000)
                 {:ok, "late", binding}
               end,
               @now,
               5_000
             )

    elapsed_ms = System.monotonic_time(:millisecond) - started_at
    assert elapsed_ms < 1_000
    assert response["reason"] == "request_timeout"
    assert closed.state == :closed
  end

  defp options(overrides \\ []) do
    Map.merge(
      %{
        target_identity_verified: true,
        target_access_confirmed: true,
        code_execution_confirmed: true,
        build_configuration: :debug,
        transport: @ios_transport,
        session_id: "iex-acceptance-0001",
        session_ttl_seconds: 300,
        idle_timeout_seconds: 60,
        max_evaluations: 64
      },
      Map.new(overrides)
    )
  end
end
