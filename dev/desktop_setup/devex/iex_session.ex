defmodule DesktopSetup.Devex.IexSession do
  @moduledoc """
  Transport-independent policy and state machine for a short development IEx
  session. This module is compiled from `dev/`; it is absent from releases.

  A caller must supply a one-time capability and explicitly attest that the
  exact target identity was verified. Opening a session also requires
  explicit target-access and code-execution confirmation, a Debug target, and
  one of the supported loopback/USB routes. This module does
  not create credentials, open sockets, persist requests, or log expressions or
  evaluation results. A transport must bind the host side to 127.0.0.1, pin its
  ephemeral TLS certificate, enforce these deadlines, and tear down its socket
  and route when the session closes.

  Expression evaluation runs with the selected app BEAM's privileges; this is
  not an Elixir sandbox. Local route confinement does not prevent an evaluated
  expression from making its own outbound network calls.
  """

  @protocol "elixir-desktop-iex-session"
  @protocol_version 1
  @max_session_seconds 300
  @max_idle_seconds 60
  @request_ttl_seconds 10
  @request_timeout_ms @request_ttl_seconds * 1_000
  @max_evaluations 64
  @max_expression_bytes 8_192
  @max_output_bytes 16_384
  @session_id ~r/\Aiex-[a-zA-Z0-9][a-zA-Z0-9-]{7,63}\z/
  @app_id ~r/\A[A-Za-z0-9-]+(?:\.[A-Za-z0-9-]+)+\z/
  @ios_udid ~r/\A[0-9A-Fa-f]{8}-[0-9A-Fa-f]{4}-[0-9A-Fa-f]{4}-[0-9A-Fa-f]{4}-[0-9A-Fa-f]{12}\z/
  @android_device ~r/\A[A-Za-z0-9][A-Za-z0-9._:-]{0,127}\z/
  @sha256 ~r/\A[0-9a-f]{64}\z/

  @enforce_keys [
    :session_id,
    :target,
    :transport,
    :capability_hash,
    :started_at,
    :expires_at,
    :last_activity_at,
    :idle_timeout_seconds,
    :max_evaluations
  ]
  @derive {Inspect,
           only: [
             :session_id,
             :started_at,
             :expires_at,
             :next_sequence,
             :evaluation_count,
             :state
           ]}
  defstruct [
    :session_id,
    :target,
    :transport,
    :capability_hash,
    :started_at,
    :expires_at,
    :last_activity_at,
    :idle_timeout_seconds,
    :max_evaluations,
    next_sequence: 1,
    evaluation_count: 0,
    binding: [],
    state: :active
  ]

  def protocol, do: @protocol
  def protocol_version, do: @protocol_version
  def max_session_seconds, do: @max_session_seconds
  def max_idle_seconds, do: @max_idle_seconds
  def max_evaluations, do: @max_evaluations
  def max_expression_bytes, do: @max_expression_bytes
  def max_output_bytes, do: @max_output_bytes

  @doc "Opens an in-memory session after explicit, target-bound confirmation."
  def open(target, capability, options, now \\ DateTime.utc_now())

  def open(target, capability, options, %DateTime{} = now)
      when is_map(target) and is_binary(capability) and is_map(options) do
    with :ok <- validate_target(target),
         :ok <- validate_confirmation(options),
         :ok <- validate_transport(target, options[:transport]),
         :ok <- validate_capability(capability),
         {:ok, session_id} <- session_id(options[:session_id]),
         {:ok, idle_timeout} <- idle_timeout(options[:idle_timeout_seconds]),
         {:ok, max_evaluations} <- evaluation_limit(options[:max_evaluations]),
         {:ok, ttl} <- session_ttl(options[:session_ttl_seconds]) do
      {:ok,
       %__MODULE__{
         session_id: session_id,
         target: target,
         transport: options[:transport],
         capability_hash: :crypto.hash(:sha256, capability),
         started_at: now,
         expires_at: DateTime.add(now, ttl, :second),
         last_activity_at: now,
         idle_timeout_seconds: idle_timeout,
         max_evaluations: max_evaluations
       }}
    end
  rescue
    _ -> {:error, :invalid_session}
  end

  def open(_, _, _, _), do: {:error, :invalid_session}

  @doc "Builds a target-bound command without embedding the capability."
  def build_request(
        %__MODULE__{state: :active} = session,
        operation,
        expression,
        %DateTime{} = now
      )
      when operation in [:eval, :close] do
    with :ok <- active_deadline(session, now),
         :ok <- request_expression(operation, expression),
         true <- session.evaluation_count < session.max_evaluations or operation == :close do
      expires_at =
        min_datetime(DateTime.add(now, @request_ttl_seconds, :second), session.expires_at)

      request = %{
        "protocol" => @protocol,
        "protocol_version" => @protocol_version,
        "session_id" => session.session_id,
        "request_id" => "#{session.session_id}-#{session.next_sequence}",
        "sequence" => session.next_sequence,
        "operation" => Atom.to_string(operation),
        "issued_at" => DateTime.to_iso8601(now),
        "expires_at" => DateTime.to_iso8601(expires_at),
        "target" => session.target
      }

      request =
        if operation == :eval, do: Map.put(request, "expression", expression), else: request

      {:ok, request}
    else
      false -> {:error, :evaluation_limit_reached}
      {:error, _reason} = error -> error
    end
  end

  def build_request(%__MODULE__{state: :closed}, _, _, _), do: {:error, :session_closed}
  def build_request(_, _, _, _), do: {:error, :invalid_request}

  @doc "Authenticates and handles one command; callers own the transport teardown."
  def handle(
        session,
        capability,
        request,
        evaluator,
        now,
        evaluation_timeout_ms \\ @request_timeout_ms
      )

  def handle(
        %__MODULE__{} = session,
        capability,
        request,
        evaluator,
        %DateTime{} = now,
        evaluation_timeout_ms
      )
      when is_binary(capability) and is_map(request) and is_function(evaluator, 2) do
    with true <-
           is_integer(evaluation_timeout_ms) and evaluation_timeout_ms in 1..@request_timeout_ms,
         :ok <- ensure_active(session),
         :ok <- active_deadline(session, now),
         :ok <- authenticated?(session, capability),
         :ok <- validate_request(request, session, now) do
      case request["operation"] do
        "eval" -> evaluate(session, request, evaluator, now, evaluation_timeout_ms)
        "close" -> close_response(session, request)
      end
    else
      false ->
        {:error, :invalid_request, close_state(session)}

      {:error, reason} ->
        {:error, reason, close_state(session)}
    end
  rescue
    _ -> {:error, :session_failed, close_state(session)}
  catch
    _, _ -> {:error, :session_failed, close_state(session)}
  end

  def handle(%__MODULE__{} = session, _, _, _, _, _),
    do: {:error, :invalid_request, close_state(session)}

  def handle(_, _, _, _, _, _), do: {:error, :invalid_session, nil}

  @doc "Accepts one correlated target reply and advances the host-side session."
  def accept_response(session, request, response, now \\ DateTime.utc_now())

  def accept_response(
        %__MODULE__{state: :active} = session,
        request,
        response,
        %DateTime{} = now
      )
      when is_map(request) and is_map(response) do
    with :ok <- active_deadline(session, now),
         :ok <- client_request_matches(request, session),
         :ok <- client_response_matches(response, request, session) do
      next = %{
        session
        | next_sequence: session.next_sequence + 1,
          evaluation_count:
            session.evaluation_count + if(request["operation"] == "eval", do: 1, else: 0),
          last_activity_at: now
      }

      if response["session_state"] == "closed" or request["operation"] == "close" do
        {:ok, close_state(next)}
      else
        {:ok, next}
      end
    else
      {:error, _reason} = error -> error
    end
  rescue
    _ -> {:error, :invalid_response}
  catch
    _, _ -> {:error, :invalid_response}
  end

  def accept_response(%__MODULE__{state: :closed}, _, _, _),
    do: {:error, :session_closed}

  def accept_response(_, _, _, _), do: {:error, :invalid_response}

  @doc "Clears in-memory authentication and evaluation bindings on teardown."
  def close(%__MODULE__{} = session) do
    close_state(session)
  end

  def close(_), do: nil

  defp close_state(%__MODULE__{} = session) do
    %{session | capability_hash: nil, binding: [], state: :closed}
  end

  defp close_state(_), do: nil

  @doc "Returns an audit-safe event; it deliberately excludes expression and output."
  def audit_event(%__MODULE__{} = session, request, outcome)
      when is_map(request) and is_map(outcome) do
    %{
      "protocol" => @protocol,
      "session_id" => session.session_id,
      "target" => Map.take(session.target, ["os", "app_id"]),
      "request_id" => request["request_id"],
      "sequence" => request["sequence"],
      "operation" => request["operation"],
      "status" => outcome["status"],
      "reason" => outcome["reason"]
    }
  end

  def audit_event(_, _, _), do: %{}

  defp evaluate(session, request, evaluator, now, evaluation_timeout_ms) do
    timeout_ms =
      min(
        evaluation_timeout_ms,
        evaluation_budget_ms(session, request, now)
      )

    result =
      if timeout_ms > 0 do
        bounded_evaluate(evaluator, request["expression"], session.binding, timeout_ms)
      else
        {:error, :request_timeout}
      end

    count = session.evaluation_count + 1

    next = %{
      session
      | next_sequence: session.next_sequence + 1,
        evaluation_count: count,
        last_activity_at: now
    }

    case result do
      {:error, :request_timeout} ->
        evaluation_timeout(session, request, next)

      {:ok, output, binding} when is_binary(output) and is_list(binding) ->
        if byte_size(output) <= @max_output_bytes do
          if count >= session.max_evaluations do
            closed = close_state(%{next | binding: binding})

            {:ok,
             %{
               "protocol" => @protocol,
               "protocol_version" => @protocol_version,
               "session_id" => session.session_id,
               "request_id" => request["request_id"],
               "sequence" => request["sequence"],
               "operation" => "eval",
               "status" => "success",
               "output" => output,
               "session_state" => "closed"
             }, closed}
          else
            {:ok,
             %{
               "protocol" => @protocol,
               "protocol_version" => @protocol_version,
               "session_id" => session.session_id,
               "request_id" => request["request_id"],
               "sequence" => request["sequence"],
               "operation" => "eval",
               "status" => "success",
               "output" => output,
               "session_state" => "active"
             }, %{next | binding: binding}}
          end
        else
          evaluation_error(session, request, next, :output_too_large)
        end

      _ ->
        evaluation_error(session, request, next, :evaluation_failed)
    end
  end

  defp evaluation_budget_ms(session, request, now) do
    with {:ok, request_expires_at, 0} <- DateTime.from_iso8601(request["expires_at"]) do
      request_remaining = DateTime.diff(request_expires_at, now, :millisecond)
      session_remaining = DateTime.diff(session.expires_at, now, :millisecond)

      idle_remaining =
        session.idle_timeout_seconds * 1_000 -
          DateTime.diff(now, session.last_activity_at, :millisecond)

      max(0, min(request_remaining, min(session_remaining, idle_remaining)))
    else
      _ -> 0
    end
  end

  defp bounded_evaluate(evaluator, expression, binding, timeout_ms) do
    caller = self()
    result_ref = make_ref()

    {worker, monitor_ref} =
      spawn_monitor(fn ->
        send(caller, {result_ref, safe_evaluate(evaluator, expression, binding)})
      end)

    receive do
      {^result_ref, result} ->
        Process.demonitor(monitor_ref, [:flush])
        result

      {:DOWN, ^monitor_ref, :process, ^worker, _reason} ->
        {:error, :evaluation_failed}
    after
      timeout_ms ->
        Process.exit(worker, :kill)

        receive do
          {:DOWN, ^monitor_ref, :process, ^worker, _reason} -> :ok
        after
          1_000 -> Process.demonitor(monitor_ref, [:flush])
        end

        receive do
          {^result_ref, _late_result} -> :ok
        after
          0 -> :ok
        end

        {:error, :request_timeout}
    end
  end

  defp evaluation_timeout(session, request, next) do
    closed = close_state(next)

    {:ok,
     %{
       "protocol" => @protocol,
       "protocol_version" => @protocol_version,
       "session_id" => session.session_id,
       "request_id" => request["request_id"],
       "sequence" => request["sequence"],
       "operation" => "eval",
       "status" => "error",
       "reason" => "request_timeout",
       "session_state" => "closed"
     }, closed}
  end

  defp evaluation_error(session, request, next, reason) do
    {:ok,
     %{
       "protocol" => @protocol,
       "protocol_version" => @protocol_version,
       "session_id" => session.session_id,
       "request_id" => request["request_id"],
       "sequence" => request["sequence"],
       "operation" => "eval",
       "status" => "error",
       "reason" => Atom.to_string(reason),
       "session_state" => "active"
     }, next}
  end

  defp close_response(session, request) do
    closed = close_state(%{session | next_sequence: session.next_sequence + 1})

    {:ok,
     %{
       "protocol" => @protocol,
       "protocol_version" => @protocol_version,
       "session_id" => session.session_id,
       "request_id" => request["request_id"],
       "sequence" => request["sequence"],
       "operation" => "close",
       "status" => "closed",
       "session_state" => "closed"
     }, closed}
  end

  defp safe_evaluate(evaluator, expression, binding) do
    case evaluator.(expression, binding) do
      {:ok, output, next_binding} -> {:ok, output, next_binding}
      {:error, _reason} -> {:error, :evaluation_failed}
      _ -> {:error, :evaluation_failed}
    end
  rescue
    _ -> {:error, :evaluation_failed}
  catch
    _, _ -> {:error, :evaluation_failed}
  end

  defp validate_request(request, session, now) do
    operation = request["operation"]
    expected_keys = request_keys(operation)

    with true <- is_list(expected_keys),
         true <- Enum.sort(Map.keys(request)) == Enum.sort(expected_keys),
         true <- request["protocol"] == @protocol,
         true <- request["protocol_version"] == @protocol_version,
         true <- request["session_id"] == session.session_id,
         true <- valid_request_id?(request["request_id"], session, request["sequence"]),
         true <- request["sequence"] == session.next_sequence,
         true <- request["target"] == session.target,
         :ok <- valid_time_window?(request, session, now),
         :ok <- request_expression(operation_atom(operation), request["expression"]) do
      :ok
    else
      false -> {:error, :request_rejected}
      {:error, _reason} = error -> error
    end
  rescue
    _ -> {:error, :request_rejected}
  end

  defp request_keys("eval"),
    do:
      ~w(protocol protocol_version session_id request_id sequence operation issued_at expires_at target expression)

  defp request_keys("close"),
    do:
      ~w(protocol protocol_version session_id request_id sequence operation issued_at expires_at target)

  defp request_keys(_), do: nil

  defp operation_atom("eval"), do: :eval
  defp operation_atom("close"), do: :close
  defp operation_atom(_), do: :invalid

  defp valid_request_id?(value, session, sequence),
    do: value == "#{session.session_id}-#{sequence}" and is_integer(sequence) and sequence > 0

  defp valid_time_window?(request, session, now) do
    with {:ok, issued_at, 0} <- DateTime.from_iso8601(request["issued_at"]),
         {:ok, expires_at, 0} <- DateTime.from_iso8601(request["expires_at"]),
         true <- DateTime.compare(issued_at, now) in [:eq, :lt],
         true <- DateTime.diff(now, issued_at, :second) in 0..@request_ttl_seconds,
         true <- DateTime.compare(expires_at, now) == :gt,
         true <- DateTime.compare(expires_at, session.expires_at) in [:eq, :lt],
         true <- DateTime.diff(expires_at, issued_at, :second) in 1..@request_ttl_seconds do
      :ok
    else
      _ -> {:error, :request_expired}
    end
  end

  defp active_deadline(session, now) do
    cond do
      DateTime.compare(now, session.expires_at) != :lt ->
        {:error, :session_expired}

      DateTime.diff(now, session.last_activity_at, :second) >= session.idle_timeout_seconds ->
        {:error, :session_idle_timeout}

      true ->
        :ok
    end
  end

  defp client_request_matches(request, session) do
    if request["session_id"] == session.session_id and
         request["sequence"] == session.next_sequence and
         request["request_id"] == "#{session.session_id}-#{session.next_sequence}" and
         request["target"] == session.target and request["operation"] in ["eval", "close"] do
      :ok
    else
      {:error, :request_correlation_failed}
    end
  end

  defp client_response_matches(response, request, session) do
    common = %{
      "protocol" => @protocol,
      "protocol_version" => @protocol_version,
      "session_id" => session.session_id,
      "request_id" => request["request_id"],
      "sequence" => request["sequence"],
      "operation" => request["operation"]
    }

    common_matches? = Enum.all?(common, fn {key, value} -> response[key] == value end)

    case {common_matches?, request["operation"], response["status"]} do
      {true, "eval", "success"} ->
        expected = Map.keys(common) ++ ["status", "output", "session_state"]

        if exact_keys?(response, expected) and is_binary(response["output"]) and
             byte_size(response["output"]) <= @max_output_bytes and
             response["session_state"] in ["active", "closed"] do
          :ok
        else
          {:error, :invalid_response}
        end

      {true, "eval", "error"} ->
        expected = Map.keys(common) ++ ["status", "reason", "session_state"]

        if exact_keys?(response, expected) and
             response["reason"] in ~w(evaluation_failed output_too_large request_timeout) and
             response["session_state"] in ["active", "closed"] do
          :ok
        else
          {:error, :invalid_response}
        end

      {true, "close", "closed"} ->
        expected = Map.keys(common) ++ ["status", "session_state"]

        if exact_keys?(response, expected) and response["session_state"] == "closed",
          do: :ok,
          else: {:error, :invalid_response}

      _ ->
        {:error, :response_correlation_failed}
    end
  end

  defp exact_keys?(map, expected),
    do: Enum.sort(Map.keys(map)) == Enum.sort(expected)

  defp ensure_active(%__MODULE__{state: :active}), do: :ok
  defp ensure_active(_), do: {:error, :session_closed}

  defp authenticated?(%__MODULE__{capability_hash: expected}, capability)
       when is_binary(expected) and byte_size(capability) == 32 do
    actual = :crypto.hash(:sha256, capability)
    if secure_equal?(expected, actual), do: :ok, else: {:error, :authentication_failed}
  end

  defp authenticated?(_, _), do: {:error, :authentication_failed}

  defp secure_equal?(left, right) when byte_size(left) == byte_size(right) do
    :crypto.hash_equals(left, right)
  rescue
    _ -> false
  end

  defp secure_equal?(_, _), do: false

  defp request_expression(:eval, expression)
       when is_binary(expression) and byte_size(expression) in 1..@max_expression_bytes do
    if :binary.match(expression, <<0>>) == :nomatch, do: :ok, else: {:error, :invalid_expression}
  end

  defp request_expression(:close, nil), do: :ok
  defp request_expression(:close, _), do: {:error, :invalid_expression}
  defp request_expression(_, _), do: {:error, :invalid_expression}

  defp validate_confirmation(options) do
    cond do
      options[:target_identity_verified] != true ->
        {:error, :target_identity_verification_required}

      options[:target_access_confirmed] != true ->
        {:error, :target_access_confirmation_required}

      options[:code_execution_confirmed] != true ->
        {:error, :code_execution_confirmation_required}

      options[:build_configuration] != :debug ->
        {:error, :debug_build_required}

      true ->
        :ok
    end
  end

  defp validate_target(target) do
    with true <- valid_os_device?(target["os"], target["device"]),
         true <- is_binary(target["app_id"]) and Regex.match?(@app_id, target["app_id"]),
         true <- valid_text?(target["target_arch"], 64),
         true <- valid_text?(target["otp_release"], 32),
         true <- valid_text?(target["erts_version"], 32),
         true <- valid_text?(target["elixir_version"], 32),
         true <-
           is_binary(target["app_build_id"]) and Regex.match?(@sha256, target["app_build_id"]),
         true <-
           Enum.sort(Map.keys(target)) ==
             Enum.sort(
               ~w(app_id app_build_id device elixir_version erts_version otp_release os target_arch)
             ) do
      :ok
    else
      _ -> {:error, :invalid_target}
    end
  rescue
    _ -> {:error, :invalid_target}
  end

  defp valid_os_device?("ios", device), do: is_binary(device) and Regex.match?(@ios_udid, device)

  defp valid_os_device?("android", device),
    do: is_binary(device) and Regex.match?(@android_device, device)

  defp valid_os_device?(_, _), do: false

  defp validate_transport(
         %{"os" => "ios"},
         %{kind: :ios_simulator_loopback, host_ip: {127, 0, 0, 1}, host_port: port} = transport
       )
       when map_size(transport) == 3 and is_integer(port) and port in 1..65_535,
       do: :ok

  defp validate_transport(
         %{"os" => "android", "device" => serial},
         %{
           kind: :android_adb_reverse,
           host_bind_ip: {127, 0, 0, 1},
           device_connect_ip: {127, 0, 0, 1},
           host_port: host_port,
           device_port: device_port,
           adb_serial: serial
         } = transport
       )
       when map_size(transport) == 6 and is_integer(host_port) and host_port in 1..65_535 and
              is_integer(device_port) and
              device_port in 1..65_535,
       do: :ok

  defp validate_transport(_, _), do: {:error, :unsupported_or_external_transport}

  defp validate_capability(capability) when byte_size(capability) == 32, do: :ok
  defp validate_capability(_), do: {:error, :invalid_capability}

  defp session_id(value) when is_binary(value) do
    if Regex.match?(@session_id, value), do: {:ok, value}, else: {:error, :invalid_session_id}
  end

  defp session_id(_), do: {:error, :invalid_session_id}

  defp idle_timeout(nil), do: {:ok, @max_idle_seconds}

  defp idle_timeout(value) when is_integer(value) and value in 1..@max_idle_seconds,
    do: {:ok, value}

  defp idle_timeout(_), do: {:error, :invalid_idle_timeout}

  defp evaluation_limit(nil), do: {:ok, @max_evaluations}

  defp evaluation_limit(value) when is_integer(value) and value in 1..@max_evaluations,
    do: {:ok, value}

  defp evaluation_limit(_), do: {:error, :invalid_evaluation_limit}

  defp session_ttl(nil), do: {:ok, @max_session_seconds}

  defp session_ttl(value) when is_integer(value) and value in 1..@max_session_seconds,
    do: {:ok, value}

  defp session_ttl(_), do: {:error, :invalid_session_ttl}

  defp valid_text?(value, max_bytes),
    do: is_binary(value) and byte_size(value) in 1..max_bytes and String.valid?(value)

  defp min_datetime(left, right),
    do: if(DateTime.compare(left, right) == :lt, do: left, else: right)
end
