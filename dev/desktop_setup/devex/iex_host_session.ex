defmodule DesktopSetup.Devex.IexHostSession do
  @moduledoc """
  Runs the host half of one explicitly authorized interactive IEx session.

  The caller owns listener creation and target staging. `run/5` accepts only a
  channel already established over the target-bound TLS route described by the
  session. It sends no shell command, writes no transcript, and closes the
  channel on all outcomes. Evaluated expressions execute with the target app's
  BEAM privileges; this is not a sandbox.
  """

  alias DesktopSetup.Devex.{IexProtocol, IexSession, IexWire}

  @hello_timeout_ms 10_000
  @request_timeout_ms 10_000

  @doc "Serves one target session using the supplied host input and output functions."
  def run(session, capability, channel, input_fun, output_fun)

  def run(%IexSession{state: :active} = session, capability, channel, input_fun, output_fun)
      when is_binary(capability) and is_map(channel) and is_function(input_fun, 0) and
             is_function(output_fun, 1) do
    try do
      with :ok <- phase_result(:channel_validation, valid_channel?(channel, session)),
           {:ok, hello} <-
             phase_result(:target_hello_receive, receive_frame(channel, @hello_timeout_ms)),
           :ok <-
             phase_result(
               :hello_authentication,
               IexProtocol.authenticate_hello(session, capability, hello)
             ),
           :ok <- phase_result(:welcome_send, send_frame(channel, IexProtocol.welcome(session))),
           {:ok, ready} <-
             phase_result(:target_ready_receive, receive_frame(channel, @hello_timeout_ms)),
           :ok <-
             phase_result(:target_ready_validation, IexProtocol.validate_ready(session, ready)),
           {:ok, final_session} <- prompt_loop(session, channel, input_fun, output_fun) do
        {:ok, %{evaluations: final_session.evaluation_count, status: "closed"}}
      else
        {:error, {:iex_failure, code, detail}} ->
          {:error, {:iex_failure, code, detail}}

        {:error, {:iex_failure, code}} ->
          {:error, code}

        _ ->
          {:error, :session_failed}
      end
    after
      close_channel(channel)
    end
  rescue
    _error in [ArgumentError] -> {:error, :session_failed}
  end

  def run(_, _, channel, _, _) do
    close_channel(channel)
    {:error, :invalid_session}
  end

  defp prompt_loop(session, channel, input_fun, output_fun) do
    case read_input(input_fun, input_timeout(session)) do
      {:ok, :eof} ->
        close_remote(session, channel)

      {:ok, expression} when is_binary(expression) ->
        expression = String.trim_trailing(expression, "\n") |> String.trim_trailing("\r")

        cond do
          expression in ["exit", "\q"] ->
            close_remote(session, channel)

          expression == "" ->
            prompt_loop(session, channel, input_fun, output_fun)

          true ->
            evaluate(session, channel, expression, input_fun, output_fun)
        end

      {:error, :input_timeout} ->
        {:error, {:iex_failure, :session_idle_timeout}}

      _ ->
        {:error, {:iex_failure, :terminal_input_failed}}
    end
  end

  defp evaluate(session, channel, expression, input_fun, output_fun) do
    now = DateTime.utc_now()

    with {:ok, request} <-
           phase_result(:request_build, IexSession.build_request(session, :eval, expression, now)),
         :ok <- phase_result(:request_send, send_frame(channel, request)),
         {:ok, response} <-
           phase_result(
             :response_receive,
             receive_frame(channel, request_timeout(session, request))
           ),
         {:ok, next_session} <-
           phase_result(
             :response_validation,
             IexSession.accept_response(session, request, response, DateTime.utc_now())
           ),
         :ok <- phase_result(:terminal_output, display_response(response, output_fun)) do
      if next_session.state == :closed do
        {:ok, next_session}
      else
        prompt_loop(next_session, channel, input_fun, output_fun)
      end
    else
      {:error, {:iex_failure, _code, _detail}} = error -> error
      {:error, {:iex_failure, _code}} = error -> error
    end
  end

  defp close_remote(session, channel) do
    now = DateTime.utc_now()

    with {:ok, request} <-
           phase_result(:close_request_build, IexSession.build_request(session, :close, nil, now)),
         :ok <- phase_result(:close_request_send, send_frame(channel, request)),
         {:ok, response} <-
           phase_result(:close_response_receive, receive_frame(channel, @request_timeout_ms)),
         {:ok, closed} <-
           phase_result(
             :close_response_validation,
             IexSession.accept_response(session, request, response, DateTime.utc_now())
           ) do
      {:ok, closed}
    else
      {:error, {:iex_failure, _code}} = error -> error
    end
  end

  defp display_response(%{"status" => "success", "output" => output}, output_fun)
       when is_binary(output) do
    safe_output(output_fun, {:output, output})
  end

  defp display_response(%{"status" => "error", "reason" => reason}, output_fun)
       when reason in ["evaluation_failed", "output_too_large", "request_timeout"] do
    safe_output(output_fun, {:error, reason})
  end

  defp display_response(_, _), do: {:error, :invalid_response}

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

  defp receive_frame(channel, timeout_ms),
    do: IexWire.recv_frame(channel.socket, timeout_ms, channel.recv_fun)

  defp send_frame(channel, message),
    do: IexWire.send_frame(channel.socket, message, channel.send_fun)

  defp close_channel(channel) when is_map(channel) do
    if is_function(channel[:close_fun], 1) do
      try do
        channel.close_fun.(channel[:socket])
      rescue
        _error in [ArgumentError, ErlangError] -> :ok
      catch
        :exit, _ -> :ok
        :throw, _ -> :ok
      end
    else
      :ok
    end
  end

  defp close_channel(_), do: :ok

  defp read_input(input_fun, timeout_ms) when timeout_ms > 0 do
    task = Task.async(input_fun)

    case Task.yield(task, timeout_ms) do
      {:ok, result} ->
        {:ok, result}

      {:exit, _reason} ->
        {:error, :input_failed}

      nil ->
        _ = Task.shutdown(task, :brutal_kill)
        {:error, :input_timeout}
    end
  end

  defp read_input(_input_fun, _timeout_ms), do: {:error, :input_timeout}

  defp input_timeout(session) do
    now = DateTime.utc_now()

    session_remaining = DateTime.diff(session.expires_at, now, :millisecond)

    idle_remaining =
      session.idle_timeout_seconds * 1_000 -
        DateTime.diff(now, session.last_activity_at, :millisecond)

    max(0, min(session_remaining, idle_remaining))
  end

  defp request_timeout(session, request) do
    case DateTime.from_iso8601(request["expires_at"]) do
      {:ok, request_expires, _} ->
        max(
          1,
          min(
            @request_timeout_ms,
            DateTime.diff(request_expires, DateTime.utc_now(), :millisecond)
          )
        )

      _ ->
        min(@request_timeout_ms, input_timeout(session))
    end
  end

  defp safe_output(output_fun, value) do
    case output_fun.(value) do
      :ok -> :ok
      _ -> {:error, :output_failed}
    end
  rescue
    _error in [ArgumentError, ErlangError] -> {:error, :output_failed}
  catch
    :exit, _ -> {:error, :output_failed}
    :throw, _ -> {:error, :output_failed}
  end

  defp phase_result(_phase, :ok), do: :ok
  defp phase_result(_phase, {:ok, _value} = result), do: result

  defp phase_result(:request_send, {:error, reason}),
    do: {:error, {:iex_failure, :target_request_send_failed, safe_send_failure_detail(reason)}}

  defp phase_result(phase, {:error, reason}),
    do: {:error, {:iex_failure, failure_code(phase, reason)}}

  defp safe_send_failure_detail(reason) do
    if reason in IexWire.send_failure_categories(), do: reason, else: :transport_error
  end

  defp failure_code(:channel_validation, _), do: :host_channel_invalid
  defp failure_code(:target_hello_receive, :timeout), do: :target_hello_timeout
  defp failure_code(:target_hello_receive, _), do: :target_hello_invalid
  defp failure_code(:hello_authentication, _), do: :target_authentication_failed
  defp failure_code(:welcome_send, _), do: :target_welcome_send_failed
  defp failure_code(:target_ready_receive, :timeout), do: :target_ready_timeout
  defp failure_code(:target_ready_receive, _), do: :target_ready_invalid
  defp failure_code(:target_ready_validation, _), do: :target_ready_invalid
  defp failure_code(:request_build, _), do: :host_request_invalid
  defp failure_code(:request_send, _), do: :target_request_send_failed
  defp failure_code(:response_receive, :timeout), do: :target_response_timeout
  defp failure_code(:response_receive, :receive_failed), do: :target_disconnected
  defp failure_code(:response_receive, :invalid_frame), do: :target_response_invalid
  defp failure_code(:response_receive, _), do: :target_disconnected_or_response_invalid
  defp failure_code(:response_validation, _), do: :target_response_mismatch
  defp failure_code(:terminal_output, _), do: :terminal_output_failed
  defp failure_code(:close_request_build, _), do: :host_close_request_invalid
  defp failure_code(:close_request_send, _), do: :target_close_send_failed
  defp failure_code(:close_response_receive, :timeout), do: :target_close_timeout
  defp failure_code(:close_response_receive, _), do: :target_close_response_failed
  defp failure_code(:close_response_validation, _), do: :target_close_response_invalid
  defp failure_code(_, :input_timeout), do: :session_idle_timeout
  defp failure_code(_, _), do: :session_failed
end
