defmodule DesktopSetup.Devex.ReplayGuardTest do
  use ExUnit.Case, async: true

  alias DesktopSetup.Devex.ReplayGuard

  test "rejects request replay and any second operation until session expiry" do
    {:ok, guard} = ReplayGuard.start_link()
    Process.unlink(guard)
    on_exit(fn -> if Process.alive?(guard), do: GenServer.stop(guard) end)

    now = ~U[2026-10-06 12:00:00Z]
    session_id = "fixture-session-expiry"
    expires_at = DateTime.add(now, 60, :second)

    assert :ok = ReplayGuard.claim(guard, session_id, "devop-1000-1", "reload", expires_at, now)

    assert {:error, :replayed_request} =
             ReplayGuard.claim(guard, session_id, "devop-1000-1", "reload", expires_at, now)

    assert {:error, :session_consumed} =
             ReplayGuard.claim(guard, session_id, "devop-1001-2", "reload", expires_at, now)

    after_expiry = DateTime.add(expires_at, 1, :second)
    renewed_expiry = DateTime.add(after_expiry, 60, :second)

    assert :ok =
             ReplayGuard.claim(
               guard,
               session_id,
               "devop-1002-3",
               "status",
               renewed_expiry,
               after_expiry
             )
  end

  test "caps retained live sessions" do
    {:ok, guard} = ReplayGuard.start_link()
    Process.unlink(guard)
    on_exit(fn -> if Process.alive?(guard), do: GenServer.stop(guard) end)

    now = ~U[2026-10-06 12:00:00Z]
    expires_at = DateTime.add(now, 60, :second)

    for index <- 1..ReplayGuard.max_sessions() do
      session_id = "fixture-session-#{String.pad_leading(Integer.to_string(index), 4, "0")}-cap"
      request_id = "devop-#{index + 2000}-#{index}"

      assert :ok = ReplayGuard.claim(guard, session_id, request_id, "status", expires_at, now)
    end

    assert {:error, :replay_guard_full} =
             ReplayGuard.claim(
               guard,
               "fixture-session-beyond-cap",
               "devop-999999-1",
               "status",
               expires_at,
               now
             )
  end
end
