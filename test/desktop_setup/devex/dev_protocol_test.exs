defmodule DesktopSetup.Devex.DevProtocolTest do
  use ExUnit.Case, async: false

  alias DesktopSetup.Devex.{DevBundle, DevProtocol}
  alias DesktopSetup.Test.DevControlFixtures, as: Fixtures

  test "status uses exact target and build runtime identity and writes a sanitized audit record" do
    bundle = bundle_with_module()
    now = ~U[2026-10-05 12:00:00Z]
    plan = plan(bundle, :status)
    request = DevProtocol.build_request(plan, now)
    target = Fixtures.target(bundle)
    callbacks = Fixtures.callbacks(bundle.payloads[plan.module])

    response =
      DevProtocol.handle(request, target, Fixtures.auth_session_for(request, now), callbacks, now)

    assert response["status"] == "success"
    assert response["target_build_id"] == target["build_id"]
    assert response["runtime_identity"]["target_arch"] == "ios-simulator-arm64"
    assert is_integer(response["vm_metrics"]["memory_bytes"]["total"])
    assert is_integer(response["vm_metrics"]["process_count"])
    assert hd(bundle.manifest["modules"])["name"] in response["allowed_modules"]
    assert_received {:desktop_dev_audit, %{"operation" => "status", "phase" => "status"} = event}
    refute inspect({request, response, event}) =~ "SENTINEL_AUTH_CREDENTIAL"
  end

  test "status rejects VM metrics outside the fixed schema" do
    bundle = bundle_with_module()
    now = ~U[2026-10-05 12:00:00Z]
    plan = plan(bundle, :status)
    request = DevProtocol.build_request(plan, now)
    target = Fixtures.target(bundle)
    target = update_in(target["vm_metrics"], &Map.put(&1, "process_name", "secret"))
    callbacks = Fixtures.callbacks(Fixtures.compile_module().beam)

    response =
      DevProtocol.handle(request, target, Fixtures.auth_session_for(request, now), callbacks, now)

    assert response["status"] == "blocked"
    assert response["reason"] == "invalid_runtime_status"
  end

  test "status blocks an OTP, ERTS, Elixir, app, architecture, or target mismatch" do
    bundle = bundle_with_module()
    now = ~U[2026-10-05 12:00:00Z]
    plan = plan(bundle, :status)
    request = DevProtocol.build_request(plan, now)

    for {field, value} <- [
          {"otp_release", "27"},
          {"erts_version", "0.0"},
          {"elixir_version", "0.0.0"},
          {"target_arch", "ios-device-arm64"},
          {"app_id", "com.example.other"}
        ] do
      target = Fixtures.target(bundle)
      target = put_in(target, ["runtime_identity", field], value)
      callbacks = Fixtures.callbacks(bundle.payloads[plan.module])

      response =
        DevProtocol.handle(
          request,
          target,
          Fixtures.auth_session_for(request, now),
          callbacks,
          now
        )

      assert response["status"] == "blocked"
      assert response["reason"] == "runtime_identity_mismatch"
      assert Fixtures.loaded_beam() == bundle.payloads[plan.module]
    end

    target = Fixtures.target(bundle)
    wrong_target = put_in(target, ["target", "device"], "00000000-0000-0000-0000-000000000000")

    response =
      DevProtocol.handle(request, wrong_target, Fixtures.auth_session_for(request, now), %{}, now)

    assert response["status"] == "blocked"
    assert response["reason"] == "target_identity_mismatch"
  end

  test "expired and unauthenticated requests stop before the code loader" do
    bundle = bundle_with_module()
    now = ~U[2026-10-05 12:00:00Z]
    plan = plan(bundle, :reload)
    request = DevProtocol.build_request(plan, now)
    old = Fixtures.compile_module(plan.module, :old)
    callbacks = Fixtures.callbacks(old.beam)
    target = Fixtures.target(bundle)

    expired = DateTime.add(now, DevProtocol.request_ttl_seconds() + 1, :second)

    response =
      DevProtocol.handle(
        request,
        target,
        Fixtures.auth_session_for(request, expired),
        callbacks,
        expired
      )

    assert response["status"] == "blocked"
    assert response["reason"] == "expired_request"
    assert Fixtures.loaded_beam() == old.beam

    response =
      DevProtocol.handle(
        request,
        target,
        Fixtures.auth_session_for(request, now, authenticated: false),
        callbacks,
        now
      )

    assert response["status"] == "blocked"
    assert response["reason"] == "authentication_required"
    assert Fixtures.loaded_beam() == old.beam

    long_session =
      Fixtures.auth_session_for(request, now, expires_at: DateTime.add(now, 301, :second))

    response = DevProtocol.handle(request, target, long_session, callbacks, now)
    assert response["status"] == "blocked"
    assert response["reason"] == "authentication_expired"
    assert Fixtures.loaded_beam() == old.beam
  end

  test "auth session lifetime rejects even a one microsecond excess over 300 seconds" do
    bundle = bundle_with_module()
    now = ~U[2026-10-05 12:00:00.000000Z]
    request = DevProtocol.build_request(plan(bundle, :status), now)
    target = Fixtures.target(bundle)
    module = hd(bundle.manifest["modules"])["name"]
    callbacks = Fixtures.callbacks(bundle.payloads[module])

    at_limit =
      Fixtures.auth_session_for(request, now,
        expires_at: DateTime.add(now, 300_000_000, :microsecond)
      )

    accepted = DevProtocol.handle(request, target, at_limit, callbacks, now)
    assert accepted["status"] == "success"

    over_limit =
      Fixtures.auth_session_for(request, now,
        expires_at: DateTime.add(now, 300_000_001, :microsecond)
      )

    rejected = DevProtocol.handle(request, target, over_limit, callbacks, now)
    assert rejected["status"] == "blocked"
    assert rejected["reason"] == "authentication_expired"
  end

  test "request lifetime is capped at 20 seconds to microsecond precision" do
    bundle = bundle_with_module()
    now = ~U[2026-10-05 12:00:00.123456Z]
    request = DevProtocol.build_request(plan(bundle, :status), now)
    target = Fixtures.target(bundle)
    module = hd(bundle.manifest["modules"])["name"]
    callbacks = Fixtures.callbacks(bundle.payloads[module])

    at_limit =
      DevProtocol.handle(
        request,
        target,
        Fixtures.auth_session_for(request, now),
        callbacks,
        now
      )

    assert at_limit["status"] == "success"

    over_limit =
      Map.put(
        request,
        "expires_at",
        DateTime.add(now, DevProtocol.request_ttl_seconds() * 1_000_000 + 1, :microsecond)
        |> DateTime.to_iso8601()
      )

    rejected =
      DevProtocol.handle(
        over_limit,
        target,
        Fixtures.auth_session_for(over_limit, now),
        callbacks,
        now
      )

    assert rejected["status"] == "blocked"
    assert rejected["reason"] == "expired_request"
  end

  test "authentication scope is bound to exact target, app, and reload module" do
    bundle = bundle_with_module()
    module = hd(bundle.manifest["modules"])["name"]
    now = ~U[2026-10-05 12:00:00Z]
    request = DevProtocol.build_request(plan(bundle, :reload), now)
    target = Fixtures.target(bundle)
    old = Fixtures.compile_module(module, :old)
    callbacks = Fixtures.callbacks(old.beam)
    other_target = put_in(request, ["target", "device"], "00000000-0000-0000-0000-000000000000")

    for {field, value, reason} <- [
          {:authorized_target, other_target, "target_not_authorized"},
          {:authorized_app_id, "com.example.other", "app_not_authorized"},
          {:authorized_module, "DesktopDevFixture.OtherModule", "module_not_authorized"}
        ] do
      auth = Fixtures.auth_session_for(request, now, %{field => value})
      response = DevProtocol.handle(request, target, auth, callbacks, now)
      assert response["status"] == "blocked"
      assert response["reason"] == reason
    end

    assert Fixtures.loaded_beam() == old.beam
    refute_received {:desktop_dev_load, _}
  end

  test "a status authorization cannot be reused for a reload operation" do
    bundle = bundle_with_module()
    module = hd(bundle.manifest["modules"])["name"]
    now = ~U[2026-10-05 12:00:00Z]
    request = DevProtocol.build_request(plan(bundle, :reload), now)
    target = Fixtures.target(bundle)
    old = Fixtures.compile_module(module, :old)
    callbacks = Fixtures.callbacks(old.beam)
    auth = Fixtures.auth_session_for(request, now, authorized_operation: "status")

    response = DevProtocol.handle(request, target, auth, callbacks, now)

    assert response["status"] == "blocked"
    assert response["reason"] == "operation_not_authorized"
    assert Fixtures.loaded_beam() == old.beam
    refute_received {:desktop_dev_load, _}
  end

  test "reload applies only a verified allowlisted payload and records its hash and size" do
    bundle = bundle_with_module()
    module = hd(bundle.manifest["modules"])["name"]
    new_beam = bundle.payloads[module]
    old = Fixtures.compile_module(module, :old)
    now = ~U[2026-10-05 12:00:00Z]
    plan = plan(bundle, :reload)
    request = DevProtocol.build_request(plan, now)
    target = Fixtures.target(bundle)
    callbacks = Fixtures.callbacks(old.beam)
    auth = Fixtures.auth_session_for(request, now)

    response = DevProtocol.handle(request, target, auth, callbacks, now)

    assert response["status"] == "success"
    assert response["module"] == module
    assert response["payload_sha256"] == sha256(new_beam)
    assert response["payload_size_bytes"] == byte_size(new_beam)
    assert response["rollback"] == %{"status" => "not_needed"}
    assert response["restart_required"] == false
    assert response["target_state"] == "reloaded"
    assert Fixtures.loaded_beam() == new_beam
    assert_received {:desktop_dev_audit, %{"phase" => "reload_start", "payload_sha256" => digest}}
    assert digest == sha256(new_beam)
    assert_received {:desktop_dev_audit, %{"phase" => "reload_complete"}}
    refute inspect({request, response}) =~ "SENTINEL_AUTH_CREDENTIAL"

    replay = DevProtocol.handle(request, target, auth, callbacks, now)
    assert replay["status"] == "blocked"
    assert replay["reason"] == "replayed_request"
    assert_received {:desktop_dev_load, ^new_beam}
    refute_received {:desktop_dev_load, _}
  end

  test "a fresh request ID cannot reuse a consumed single-operation session" do
    bundle = bundle_with_module()
    module = hd(bundle.manifest["modules"])["name"]
    now = ~U[2026-10-05 12:00:00Z]
    plan = plan(bundle, :status)
    first_request = DevProtocol.build_request(plan, now)
    second_request = DevProtocol.build_request(plan, DateTime.add(now, 1, :second))
    target = Fixtures.target(bundle)
    auth = Fixtures.auth_session_for(first_request, now)
    callbacks = Fixtures.callbacks(bundle.payloads[module])

    first = DevProtocol.handle(first_request, target, auth, callbacks, now)

    second =
      DevProtocol.handle(second_request, target, auth, callbacks, DateTime.add(now, 1, :second))

    assert first["status"] == "success"
    assert second["status"] == "blocked"
    assert second["reason"] == "session_consumed"
  end

  test "a fresh authenticated retry is acknowledged without loading an already applied hash" do
    bundle = bundle_with_module()
    module = hd(bundle.manifest["modules"])["name"]
    new_beam = bundle.payloads[module]
    now = ~U[2026-10-05 12:00:00Z]
    request = DevProtocol.build_request(plan(bundle, :reload), now)
    target = put_in(Fixtures.target(bundle), ["loaded_module_hashes", module], sha256(new_beam))
    callbacks = Fixtures.callbacks(new_beam, fail_load: true)

    response =
      DevProtocol.handle(request, target, Fixtures.auth_session_for(request, now), callbacks, now)

    assert response["status"] == "success"
    assert response["target_state"] == "already_applied"
    assert response["payload_sha256"] == sha256(new_beam)
    assert Fixtures.loaded_beam() == new_beam
    refute_received {:desktop_dev_load, _}
    assert_received {:desktop_dev_audit, %{"phase" => "reload_already_applied"}}
  end

  test "stale loaded-module metadata contradicting the actual snapshot is blocked" do
    bundle = bundle_with_module()
    module = hd(bundle.manifest["modules"])["name"]
    new_beam = bundle.payloads[module]
    old = Fixtures.compile_module(module, :old)
    now = ~U[2026-10-05 12:00:00Z]
    request = DevProtocol.build_request(plan(bundle, :reload), now)
    target = put_in(Fixtures.target(bundle), ["loaded_module_hashes", module], sha256(new_beam))
    callbacks = Fixtures.callbacks(old.beam)

    response =
      DevProtocol.handle(request, target, Fixtures.auth_session_for(request, now), callbacks, now)

    assert response["status"] == "blocked"
    assert response["reason"] == "loaded_module_snapshot_mismatch"
    assert Fixtures.loaded_beam() == old.beam
    refute_received {:desktop_dev_load, _}
    refute_received {:desktop_dev_audit, %{"phase" => "reload_already_applied"}}
  end

  test "bounds encoded BEAM bytes and the full request before decoding payloads" do
    bundle = bundle_with_module()
    module = hd(bundle.manifest["modules"])["name"]
    old = Fixtures.compile_module(module, :old)
    now = ~U[2026-10-05 12:00:00Z]
    request = DevProtocol.build_request(plan(bundle, :reload), now)
    target = Fixtures.target(bundle)

    too_long_encoded =
      put_in(
        request,
        ["payload", "beam_base64"],
        String.duplicate("A", DevBundle.max_encoded_module_bytes() + 1)
      )

    callbacks = Fixtures.callbacks(old.beam)

    response =
      DevProtocol.handle(
        too_long_encoded,
        target,
        Fixtures.auth_session_for(request, now),
        callbacks,
        now
      )

    assert response["status"] == "blocked"
    assert response["reason"] == "module_not_allowlisted_or_payload_invalid"
    refute_received {:desktop_dev_load, _}

    oversized_request =
      Map.put(
        DevProtocol.build_request(plan(bundle, :status), now),
        "padding",
        String.duplicate("x", DevProtocol.max_request_bytes())
      )

    response =
      DevProtocol.handle(
        oversized_request,
        target,
        Fixtures.auth_session_for(oversized_request, now),
        callbacks,
        now
      )

    assert response["status"] == "blocked"
    assert response["reason"] == "request_too_large"
  end

  test "rejects changed payload, another module, stale target build, and restart-only modules without loading" do
    bundle = bundle_with_module()
    module = hd(bundle.manifest["modules"])["name"]
    old = Fixtures.compile_module(module, :old)
    now = ~U[2026-10-05 12:00:00Z]
    plan = plan(bundle, :reload)
    request = DevProtocol.build_request(plan, now)
    target = Fixtures.target(bundle)

    changed_payload = put_in(request, ["payload", "beam_base64"], Base.encode64(<<1, 2, 3>>))
    callbacks = Fixtures.callbacks(old.beam)

    response =
      DevProtocol.handle(
        changed_payload,
        target,
        Fixtures.auth_session_for(request, now),
        callbacks,
        now
      )

    assert response["status"] == "blocked"
    assert Fixtures.loaded_beam() == old.beam

    other_module = "DesktopDevFixture.OtherModule"
    callbacks = Fixtures.callbacks(old.beam)

    response =
      DevProtocol.handle(
        %{request | "module" => other_module},
        target,
        Fixtures.auth_session_for(request, now),
        callbacks,
        now
      )

    assert response["status"] == "blocked"
    assert Fixtures.loaded_beam() == old.beam

    stale_target = %{target | "build_id" => String.duplicate("c", 64)}
    callbacks = Fixtures.callbacks(old.beam)

    response =
      DevProtocol.handle(
        request,
        stale_target,
        Fixtures.auth_session_for(request, now),
        callbacks,
        now
      )

    assert response["status"] == "blocked"
    assert response["reason"] == "target_build_changed"
    assert Fixtures.loaded_beam() == old.beam

    restart_target =
      put_in(target, ["allowlist", module, "restart_required"], true)

    callbacks = Fixtures.callbacks(old.beam)

    response =
      DevProtocol.handle(
        request,
        restart_target,
        Fixtures.auth_session_for(request, now),
        callbacks,
        now
      )

    assert response["status"] == "blocked"
    assert response["reason"] == "module_requires_restart"
    assert Fixtures.loaded_beam() == old.beam
  end

  test "reload failure attempts rollback and marks a failed rollback as uncertain" do
    bundle = bundle_with_module()
    module = hd(bundle.manifest["modules"])["name"]
    old = Fixtures.compile_module(module, :old)
    now = ~U[2026-10-05 12:00:00Z]
    request = DevProtocol.build_request(plan(bundle, :reload), now)
    target = Fixtures.target(bundle)

    callbacks = Fixtures.callbacks(old.beam, fail_load: true)

    response =
      DevProtocol.handle(request, target, Fixtures.auth_session_for(request, now), callbacks, now)

    assert response["status"] == "failure"
    assert response["rollback"]["status"] == "success"
    assert response["target_state"] == "rolled_back"
    assert response["restart_required"]
    assert Fixtures.loaded_beam() == old.beam

    assert_received {:desktop_dev_audit,
                     %{"phase" => "reload_rollback", "decision" => "rolled_back"}}

    callbacks = Fixtures.callbacks(old.beam, fail_load: true, fail_restore: true)

    response =
      DevProtocol.handle(request, target, Fixtures.auth_session_for(request, now), callbacks, now)

    assert response["status"] == "failure"
    assert response["rollback"]["status"] == "failed"
    assert response["target_state"] == "uncertain"
    assert response["restart_required"]

    assert_received {:desktop_dev_audit,
                     %{"phase" => "reload_rollback", "decision" => "uncertain"}}
  end

  test "audit failure before load blocks mutation and completion-audit failure rolls back" do
    bundle = bundle_with_module()
    module = hd(bundle.manifest["modules"])["name"]
    old = Fixtures.compile_module(module, :old)
    now = ~U[2026-10-05 12:00:00Z]
    request = DevProtocol.build_request(plan(bundle, :reload), now)
    target = Fixtures.target(bundle)

    callbacks = Fixtures.callbacks(old.beam, fail_start_audit: true)

    response =
      DevProtocol.handle(request, target, Fixtures.auth_session_for(request, now), callbacks, now)

    assert response["status"] == "blocked"
    assert response["reason"] == "audit_unavailable"
    assert Fixtures.loaded_beam() == old.beam

    callbacks = Fixtures.callbacks(old.beam, fail_completion_audit: true)

    response =
      DevProtocol.handle(request, target, Fixtures.auth_session_for(request, now), callbacks, now)

    assert response["status"] == "failure"
    assert response["target_state"] == "rolled_back"
    assert response["reason"] == "audit_completion_failed"
    assert Fixtures.loaded_beam() == old.beam
  end

  test "status and reload request shapes contain no credential or raw shell command fields" do
    bundle = bundle_with_module()
    status_request = DevProtocol.build_request(plan(bundle, :status), ~U[2026-10-05 12:00:00Z])
    reload_request = DevProtocol.build_request(plan(bundle, :reload), ~U[2026-10-05 12:00:00Z])

    refute Map.has_key?(status_request, "cookie")
    refute Map.has_key?(status_request, "token")
    refute Map.has_key?(status_request, "expression")
    refute inspect({status_request, reload_request}) =~ "SENTINEL_AUTH_CREDENTIAL"

    assert reload_request["payload"]["size_bytes"] ==
             byte_size(bundle.payloads[reload_request["module"]])
  end

  defp bundle_with_module do
    written = Fixtures.write_bundle()
    ExUnit.Callbacks.on_exit(fn -> Fixtures.cleanup_bundle(written) end)
    {:ok, verified} = DevBundle.verify(written.path)
    verified
  end

  defp plan(bundle, operation) do
    module = hd(bundle.manifest["modules"])["name"]

    %{
      operation: operation,
      os: :ios,
      device: "C815636D-EC97-4443-8184-A35C80BAAF30",
      app_id: bundle.manifest["identity"]["app_id"],
      bundle: bundle,
      module: if(operation == :reload, do: module, else: nil),
      expected_target_build_id: String.duplicate("b", 64)
    }
  end

  defp sha256(binary), do: :crypto.hash(:sha256, binary) |> Base.encode16(case: :lower)
end
