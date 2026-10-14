defmodule DesktopSetup.Devex.ReplayGuard do
  @moduledoc """
  Bounded, serialized request claims for a short lived development session.

  A session accepts one operation. The exact request ID is remembered until the
  session expires, even after the shorter request TTL, so a caller cannot evade
  the one-operation limit with a fresh request ID. A target adapter must share
  one guard instance across every request for the target process. The guard is
  in-memory; when it restarts, the adapter must revoke all auth sessions issued
  under the old guard instance instead of accepting them against the empty state.
  The adapter must also revoke sessions when its pairing/authentication layer
  expires.
  """

  use GenServer

  @max_sessions 1024

  def max_sessions, do: @max_sessions

  def start_link(opts \\ []), do: GenServer.start_link(__MODULE__, :ok, opts)

  def claim(server, session_id, request_id, operation, session_expires_at, now) do
    GenServer.call(
      server,
      {:claim, session_id, request_id, operation, session_expires_at, now}
    )
  end

  @impl true
  def init(:ok), do: {:ok, %{}}

  @impl true
  def handle_call(
        {:claim, session_id, request_id, operation, session_expires_at, now},
        _from,
        sessions
      ) do
    sessions = purge_expired(sessions, now)
    expires_at = session_expires_at

    cond do
      not valid_session_id?(session_id) ->
        {:reply, {:error, :invalid_session}, sessions}

      not valid_request_id?(request_id) or operation not in ["status", "reload"] ->
        {:reply, {:error, :invalid_request}, sessions}

      not match?(%DateTime{}, expires_at) or DateTime.compare(expires_at, now) != :gt ->
        {:reply, {:error, :expired_request}, sessions}

      Map.has_key?(sessions, session_id) ->
        session = Map.fetch!(sessions, session_id)

        reason =
          cond do
            request_id in session.request_ids -> :replayed_request
            operation != session.operation -> :session_operation_mismatch
            true -> :session_consumed
          end

        {:reply, {:error, reason}, sessions}

      map_size(sessions) >= @max_sessions ->
        {:reply, {:error, :replay_guard_full}, sessions}

      true ->
        session = %{
          operation: operation,
          request_ids: MapSet.new([request_id]),
          expires_at: expires_at
        }

        {:reply, :ok, Map.put(sessions, session_id, session)}
    end
  end

  defp purge_expired(sessions, now) do
    Map.reject(sessions, fn {_session_id, session} ->
      DateTime.compare(session.expires_at, now) != :gt
    end)
  end

  defp valid_session_id?(value),
    do: is_binary(value) and Regex.match?(~r/\A[A-Za-z0-9._:-]{16,128}\z/, value)

  defp valid_request_id?(value),
    do: is_binary(value) and Regex.match?(~r/\Adevop-[0-9]+-[0-9]+\z/, value)
end
