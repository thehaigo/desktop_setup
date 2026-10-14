defmodule DesktopSetup.Devex.DevControlTest do
  use ExUnit.Case, async: false

  alias DesktopSetup.Devex.{DevBundle, DevControl, DevProtocol}
  alias DesktopSetup.Test.DevControlFixtures, as: Fixtures

  @device "C815636D-EC97-4443-8184-A35C80BAAF30"

  test "requires a verified dev bundle and exact explicit platform target" do
    written = Fixtures.write_bundle()
    on_exit(fn -> Fixtures.cleanup_bundle(written) end)

    assert {:error, _} = DevControl.plan(["--operation", "status", "--os", "ios"])

    assert {:error, _} =
             DevControl.plan(args(written.path, ["--device", "not-a-simulator-id"]))

    assert {:error, _} =
             DevControl.plan(args(written.path, ["--app-id", "com.example.other"]))

    assert {:error, _} =
             DevControl.plan(args(written.path, ["--os", "android", "--device", "emulator-5554"]))

    assert {:ok, plan} = DevControl.plan(args(written.path, ["--plan"]))
    assert plan.device == @device
    assert plan.app_id == "com.example.desktopdevfixture"
    assert plan.operation == :status
  end

  test "plan is non-executing, redacted, and names the compatibility/restart requirements" do
    written = Fixtures.write_bundle()
    on_exit(fn -> Fixtures.cleanup_bundle(written) end)
    {:ok, plan} = DevControl.plan(args(written.path, ["--plan"]))
    result = DevControl.run(plan)
    encoded = :json.encode(result) |> IO.iodata_to_binary()

    assert result["status"] == "planned"
    assert result["steps"] |> hd() |> Map.fetch!("transport") == "not_configured"
    assert result["target_identity_requirements"]["otp_release"] == System.otp_release()
    assert result["target_identity_requirements"]["target_arch"] == "ios-simulator-arm64"
    refute encoded =~ "SENTINEL_AUTH_CREDENTIAL"
    refute encoded =~ "beam_base64"
    refute encoded =~ "cookie"
  end

  test "actual status blocks absent confirmation and stays unsupported without a transport" do
    written = Fixtures.write_bundle()
    on_exit(fn -> Fixtures.cleanup_bundle(written) end)

    {:ok, no_confirmation} = DevControl.plan(args(written.path, []))

    blocked =
      DevControl.run(no_confirmation, fn _, _ -> flunk("transport must not be called") end)

    assert blocked["status"] == "blocked"

    {:ok, confirmed} = DevControl.plan(args(written.path, ["--confirm-target-access"]))
    unsupported = DevControl.run(confirmed)
    assert unsupported["status"] == "unsupported"
    assert unsupported["error"] =~ "no authenticated development transport"
  end

  test "fake authenticated transport returns status only after OTP/ERTS/Elixir and target checks" do
    written = Fixtures.write_bundle()
    on_exit(fn -> Fixtures.cleanup_bundle(written) end)
    {:ok, bundle} = DevBundle.verify(written.path)

    {:ok, plan} =
      DevControl.plan(args(written.path, ["--confirm-target-access"]))

    fake_transport = fn request, _timeout ->
      now = request["issued_at"] |> DateTime.from_iso8601() |> elem(1)
      auth = Fixtures.auth_session_for(request, now)
      target = Fixtures.target(bundle)
      callbacks = Fixtures.callbacks(Fixtures.compile_module().beam)
      response = DevProtocol.handle(request, target, auth, callbacks, now)

      {:ok,
       Map.merge(response, %{
         "allowed_modules" => ["SENTINEL_AUTH_CREDENTIAL", hd(bundle.manifest["modules"])["name"]],
         "loaded_module_hashes" => %{
           "SENTINEL_AUTH_CREDENTIAL" => "SENTINEL_AUTH_CREDENTIAL",
           hd(bundle.manifest["modules"])["name"] => String.duplicate("f", 64)
         }
       })}
    end

    result = DevControl.run(plan, fake_transport)
    encoded = :json.encode(result) |> IO.iodata_to_binary()

    assert result["status"] == "succeeded"
    assert result["target_build_id"] == String.duplicate("b", 64)
    assert result["runtime_identity"]["elixir_version"] == System.version()
    assert is_integer(result["vm_metrics"]["memory_bytes"]["total"])
    assert is_integer(result["vm_metrics"]["process_count"])
    assert result["audit_ref"] =~ "devop-"
    assert result["allowed_modules"] == [hd(bundle.manifest["modules"])["name"]]

    assert result["loaded_module_hashes"] == %{
             hd(bundle.manifest["modules"])["name"] => String.duplicate("f", 64)
           }

    refute encoded =~ "SENTINEL_AUTH_CREDENTIAL"
    refute encoded =~ "credential_sentinel"
  end

  test "fake authenticated transport reloads one allowlisted module and verifies the acknowledgement" do
    written = Fixtures.write_bundle()
    on_exit(fn -> Fixtures.cleanup_bundle(written) end)
    {:ok, bundle} = DevBundle.verify(written.path)
    module = hd(bundle.manifest["modules"])["name"]
    new_beam = bundle.payloads[module]
    old = Fixtures.compile_module(module, :old)

    {:ok, plan} =
      DevControl.plan(
        args(written.path, [
          "--operation",
          "reload",
          "--module",
          module,
          "--expected-target-build-id",
          String.duplicate("b", 64),
          "--confirm-target-access",
          "--confirm-code-execution"
        ])
      )

    fake_transport = fn request, _timeout ->
      now = request["issued_at"] |> DateTime.from_iso8601() |> elem(1)
      auth = Fixtures.auth_session_for(request, now)
      target = Fixtures.target(bundle)
      callbacks = Fixtures.callbacks(old.beam)
      response = DevProtocol.handle(request, target, auth, callbacks, now)
      {:ok, Map.put(response, "candidate_bundle_id_label", String.duplicate("c", 64))}
    end

    result = DevControl.run(plan, fake_transport)
    encoded = :json.encode(result) |> IO.iodata_to_binary()

    assert result["status"] == "succeeded"
    assert result["module"] == module
    assert result["payload_sha256"] == sha256(new_beam)
    assert result["payload_size_bytes"] == byte_size(new_beam)
    assert result["restart_required"] == false
    refute encoded =~ Base.encode64(new_beam)
    refute encoded =~ "SENTINEL_AUTH_CREDENTIAL"
  end

  test "refuses reload without fresh target build identity or code execution confirmation" do
    written = Fixtures.write_bundle()
    on_exit(fn -> Fixtures.cleanup_bundle(written) end)
    module = hd(written.manifest["modules"])["name"]

    missing_identity =
      args(written.path, [
        "--operation",
        "reload",
        "--module",
        module,
        "--confirm-target-access",
        "--confirm-code-execution"
      ])

    assert {:error, _} = DevControl.plan(missing_identity)

    {:ok, plan} =
      DevControl.plan(
        args(written.path, [
          "--operation",
          "reload",
          "--module",
          module,
          "--expected-target-build-id",
          String.duplicate("b", 64)
        ])
      )

    blocked = DevControl.run(plan, fn _, _ -> flunk("reload must be blocked") end)
    assert blocked["status"] == "blocked"
    assert blocked["error"] == "target access confirmation is required"
  end

  test "rejects response correlation, target, runtime, and module/hash mismatches" do
    written = Fixtures.write_bundle()
    on_exit(fn -> Fixtures.cleanup_bundle(written) end)
    module = hd(written.manifest["modules"])["name"]
    {:ok, plan} = DevControl.plan(args(written.path, ["--confirm-target-access"]))

    bad_response = fn request, _ ->
      {:ok,
       %{
         "protocol" => "elixir-desktop-dev-control",
         "protocol_version" => DevProtocol.protocol_version(),
         "request_id" => "devop-1-2",
         "operation" => "status",
         "status" => "success",
         "target" => request["target"]
       }}
    end

    assert DevControl.run(plan, bad_response)["status"] == "failure"

    wrong_operation = fn request, _ ->
      {:ok,
       %{
         "protocol" => "elixir-desktop-dev-control",
         "protocol_version" => DevProtocol.protocol_version(),
         "request_id" => request["request_id"],
         "operation" => "reload",
         "status" => "success",
         "target" => request["target"]
       }}
    end

    assert DevControl.run(plan, wrong_operation)["status"] == "failure"

    {:ok, reload_plan} =
      DevControl.plan(
        args(written.path, [
          "--operation",
          "reload",
          "--module",
          module,
          "--expected-target-build-id",
          String.duplicate("b", 64),
          "--confirm-target-access",
          "--confirm-code-execution"
        ])
      )

    wrong_target = fn request, _ ->
      {:ok,
       %{
         "protocol" => "elixir-desktop-dev-control",
         "protocol_version" => DevProtocol.protocol_version(),
         "request_id" => request["request_id"],
         "operation" => "reload",
         "status" => "success",
         "target" => Map.put(request["target"], "device", "00000000-0000-0000-0000-000000000000"),
         "runtime_identity" => %{},
         "module" => module,
         "payload_sha256" => String.duplicate("0", 64),
         "payload_size_bytes" => 1,
         "target_state" => "reloaded",
         "restart_required" => false
       }}
    end

    assert DevControl.run(reload_plan, wrong_target)["status"] == "blocked"
  end

  defp args(bundle_path, extra) do
    {operation, extra} = pop_option(extra, "--operation", "status")

    [
      "--operation",
      operation,
      "--os",
      "ios",
      "--device",
      @device,
      "--app-id",
      "com.example.desktopdevfixture",
      "--bundle",
      bundle_path
      | extra
    ]
  end

  defp pop_option(["--operation", value | rest], "--operation", _default), do: {value, rest}

  defp pop_option([value | rest], option, default) when value == option do
    {default, rest}
  end

  defp pop_option([value | rest], option, default) do
    {operation, rest} = pop_option(rest, option, default)
    {operation, [value | rest]}
  end

  defp pop_option([], _option, default), do: {default, []}

  defp sha256(binary), do: :crypto.hash(:sha256, binary) |> Base.encode16(case: :lower)
end
