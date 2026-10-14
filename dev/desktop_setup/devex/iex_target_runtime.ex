defmodule DesktopSetup.Devex.IexTargetRuntime do
  @moduledoc """
  Target half of a single Debug-only remote IEx stream.

  The native startup hook will call `run/0` only for a staged, exact-app IEx
  bootstrap. `serve/5` is transport-injected so local protocol tests can drive
  the evaluator without installing an app. Evaluated code runs with full app
  BEAM privileges and is intentionally not described as sandboxed.
  """

  alias DesktopSetup.Devex.{
    IexBootstrap,
    IexBootstrapStore,
    IexDevBundle,
    IexProtocol,
    IexSession,
    IexTLSClient,
    IexWire
  }

  @request_timeout_ms 10_000
  @app_start_timeout_ms 15_000
  @iex_root_name "desktop_dev/iex"

  @doc "Native Debug launcher entrypoint. Starts the bounded IEx exchange in its own process."
  def run do
    case iex_root() do
      {:ok, root} ->
        try do
          _pid = spawn(fn -> run(root) end)
          :ok
        rescue
          _ -> :error
        end

      :error ->
        :error
    end
  end

  @doc false
  def run(root, now \\ DateTime.utc_now())

  def run(root, %DateTime{} = requested_now) when is_binary(root) do
    with {:ok, bundle} <-
           IexDevBundle.verify(root),
         target <- bundle.manifest["target"],
         :ok <- target_runtime_matches?(target),
         {:ok, app} <- existing_app(bundle.manifest["app"]),
         :ok <- wait_for_application(app, @app_start_timeout_ms),
         current <- current_time(requested_now),
         {:ok, grant} <- IexBootstrapStore.consume(root, target, current),
         {:ok, capability} <- IexBootstrap.decode_capability(grant),
         options <- IexBootstrap.session_options(grant, current),
         {:ok, session} <- IexSession.open(target, capability, options, current),
         {:ok, connect_timeout} <- remaining_grant_timeout(grant, current),
         {:ok, channel} <-
           IexTLSClient.connect(
             grant.endpoint,
             grant.server_certificate_sha256,
             grant.transport,
             min(@request_timeout_ms, connect_timeout)
           ),
         {:ok, result} <-
           closed_session_result(
             serve(session, capability, channel, &evaluate/3, &audit_to_stderr/1)
           ) do
      {:ok, result}
    else
      {:error, _reason} -> {:error, :iex_session_failed}
      _ -> {:error, :iex_session_failed}
    end
  rescue
    _ -> {:error, :iex_session_failed}
  catch
    _, _ -> {:error, :iex_session_failed}
  end

  def run(_, _), do: {:error, :iex_session_failed}

  defp closed_session_result(%{evaluations: count, status: "closed"} = result)
       when is_integer(count) and count in 0..64,
       do: {:ok, result}

  defp closed_session_result(_result), do: {:error, :invalid_session_result}

  @doc false
  def resolve_iex_root(home, configured_root) do
    case {home, configured_root} do
      {home, root} when is_binary(home) and home != "" and is_binary(root) and root != "" ->
        expected = Path.expand(Path.join(home, @iex_root_name))
        if Path.expand(root) == expected, do: {:ok, expected}, else: :error

      {home, _root} when is_binary(home) and home != "" ->
        {:ok, Path.expand(Path.join(home, @iex_root_name))}

      _ ->
        :error
    end
  end

  @doc "Serves commands on an already established target-bound TLS channel."
  def serve(session, capability, channel, evaluator \\ &evaluate/3, audit_fun \\ fn _ -> :ok end)

  def serve(
        %IexSession{state: :active} = session,
        capability,
        channel,
        evaluator,
        audit_fun
      )
      when is_binary(capability) and is_map(channel) and is_function(evaluator, 3) and
             is_function(audit_fun, 1) do
    try do
      with :ok <- valid_channel?(channel, session),
           :ok <- send_frame(channel, IexProtocol.hello(session, capability)),
           {:ok, welcome} <- receive_frame(channel, @request_timeout_ms),
           :ok <- IexProtocol.validate_welcome(session, welcome),
           :ok <- send_frame(channel, IexProtocol.ready(session)),
           {:ok, result} <- command_loop(session, capability, channel, evaluator, audit_fun) do
        result
      end
    after
      close_channel(channel)
    end
  rescue
    _ -> {:error, :session_failed}
  catch
    _, _ -> {:error, :session_failed}
  end

  def serve(_, _, channel, _, _) do
    close_channel(channel)
    {:error, :invalid_session}
  end

  @doc "Default expression evaluator used by the target's application BEAM."
  def evaluate(expression, binding, session_id)
      when is_binary(expression) and is_list(binding) and is_binary(session_id) do
    {value, next_binding} = Code.eval_string(expression, binding, file: "iex://#{session_id}")

    output =
      inspect(value,
        limit: 100,
        printable_limit: IexSession.max_output_bytes(),
        width: 100,
        pretty: true,
        safe: true
      )

    {:ok, output, next_binding}
  rescue
    _ -> {:error, :evaluation_failed}
  catch
    _, _ -> {:error, :evaluation_failed}
  end

  def evaluate(_, _, _), do: {:error, :evaluation_failed}

  defp iex_root do
    resolve_iex_root(
      System.get_env("HOME"),
      System.get_env("ELIXIRDESKTOP_DEV_IEX_ROOT")
    )
  end

  defp target_runtime_matches?(target) do
    expected = %{
      "elixir_version" => System.version(),
      "erts_version" => List.to_string(:erlang.system_info(:version)),
      "otp_release" => System.otp_release()
    }

    identity = Map.take(target, Map.keys(expected))
    if identity == expected, do: :ok, else: {:error, :runtime_identity_mismatch}
  end

  defp current_time(requested_now) do
    actual_now = DateTime.utc_now()

    if DateTime.compare(requested_now, actual_now) == :gt,
      do: requested_now,
      else: actual_now
  end

  defp remaining_grant_timeout(grant, now) do
    case DateTime.from_iso8601(grant.expires_at) do
      {:ok, expires_at, _offset} ->
        remaining = DateTime.diff(expires_at, now, :millisecond)
        if remaining > 0, do: {:ok, remaining}, else: {:error, :grant_expired}

      _ ->
        {:error, :invalid_grant_expiry}
    end
  end

  defp audit_to_stderr(event) when is_map(event) do
    event
    |> :json.encode()
    |> IO.iodata_to_binary()
    |> then(&IO.write(:stderr, ["desktop.dev.iex.audit=", &1, "\n"]))

    :ok
  rescue
    _ -> {:error, :audit_unavailable}
  catch
    _, _ -> {:error, :audit_unavailable}
  end

  defp audit_to_stderr(_), do: {:error, :audit_unavailable}

  defp existing_app(name) when is_binary(name) do
    app = String.to_existing_atom(name)
    if Application.spec(app, :vsn), do: {:ok, app}, else: {:error, :app_unavailable}
  rescue
    _ -> {:error, :app_unavailable}
  end

  defp existing_app(_), do: {:error, :app_unavailable}

  defp wait_for_application(app, timeout_ms) do
    deadline = System.monotonic_time(:millisecond) + timeout_ms
    wait_for_application_until(app, deadline)
  end

  defp wait_for_application_until(app, deadline) do
    if Enum.any?(Application.started_applications(), fn {started, _description, _version} ->
         started == app
       end) do
      :ok
    else
      remaining = deadline - System.monotonic_time(:millisecond)

      if remaining <= 0 do
        {:error, :app_start_timeout}
      else
        Process.sleep(min(100, remaining))
        wait_for_application_until(app, deadline)
      end
    end
  end

  defp command_loop(session, capability, channel, evaluator, audit_fun) do
    case receive_frame(channel, remaining_timeout(session)) do
      {:ok, request} ->
        now = DateTime.utc_now()

        case IexSession.handle(
               session,
               capability,
               request,
               fn expression, binding -> evaluator.(expression, binding, session.session_id) end,
               now
             ) do
          {:ok, response, next_session} ->
            audit_event = IexSession.audit_event(session, request, response)
            safe_audit(audit_fun, audit_event)

            case send_frame(channel, response) do
              :ok when next_session.state == :active ->
                command_loop(next_session, capability, channel, evaluator, audit_fun)

              :ok ->
                {:ok, %{evaluations: next_session.evaluation_count, status: "closed"}}

              _ ->
                {:error, :transport_failed}
            end

          {:error, reason, _closed_session} ->
            safe_audit(audit_fun, rejection_audit_event(session, request, reason))
            {:error, :request_rejected}
        end

      {:error, :timeout} ->
        {:error, :session_idle_timeout}

      {:error, _reason} ->
        {:error, :transport_failed}
    end
  end

  defp valid_channel?(channel, session) do
    required = [:socket, :transport, :tls_ready, :send_fun, :recv_fun, :close_fun]

    if Enum.all?(required, &Map.has_key?(channel, &1)) and channel.tls_ready == true and
         channel.transport == session.transport and is_function(channel.send_fun, 2) and
         is_function(channel.recv_fun, 3) and is_function(channel.close_fun, 1) do
      :ok
    else
      {:error, :transport_unavailable}
    end
  end

  defp remaining_timeout(session) do
    now = DateTime.utc_now()
    session_remaining = DateTime.diff(session.expires_at, now, :millisecond)

    idle_remaining =
      session.idle_timeout_seconds * 1_000 -
        DateTime.diff(now, session.last_activity_at, :millisecond)

    max(1, min(@request_timeout_ms, min(session_remaining, idle_remaining)))
  end

  defp receive_frame(channel, timeout_ms),
    do: IexWire.recv_frame(channel.socket, timeout_ms, channel.recv_fun)

  defp send_frame(channel, message),
    do: IexWire.send_frame(channel.socket, message, channel.send_fun)

  defp close_channel(channel) when is_map(channel) do
    if is_function(channel[:close_fun], 1) do
      try do
        channel.close_fun.(channel[:socket])
      rescue
        _ -> :ok
      catch
        _, _ -> :ok
      end
    else
      :ok
    end
  end

  defp close_channel(_), do: :ok

  defp safe_audit(audit_fun, event) do
    _ = audit_fun.(event)
    :ok
  rescue
    _ -> :ok
  catch
    _, _ -> :ok
  end

  defp rejection_audit_event(session, request, reason) do
    %{
      "protocol" => IexSession.protocol(),
      "session_id" => session.session_id,
      "target" => Map.take(session.target, ["os", "app_id"]),
      "operation" => safe_operation(request),
      "status" => "blocked",
      "reason" => safe_rejection_reason(reason)
    }
  end

  defp safe_operation(%{"operation" => operation}) when operation in ["eval", "close"],
    do: operation

  defp safe_operation(_), do: "unknown"

  defp safe_rejection_reason(reason)
       when reason in [
              :authentication_failed,
              :invalid_request,
              :request_expired,
              :request_rejected,
              :session_closed,
              :session_expired,
              :session_idle_timeout
            ],
       do: Atom.to_string(reason)

  defp safe_rejection_reason(_), do: "request_rejected"
end
