defmodule DesktopSetup.Devex.IexBootstrapTest do
  use ExUnit.Case, async: true

  alias DesktopSetup.Devex.{IexBootstrap, IexBootstrapStore}

  @capability :binary.copy(<<0x31>>, 32)

  test "validates exact Debug grant, loopback route, expiry, and capability secrecy" do
    now = DateTime.utc_now()
    target = target()
    bootstrap = bootstrap(target, now)

    assert {:ok, grant} = IexBootstrap.validate(bootstrap, target, now)
    assert grant.target == target
    assert grant.transport.host_ip == {127, 0, 0, 1}
    assert {:ok, @capability} = IexBootstrap.decode_capability(grant)
    assert IexBootstrap.session_options(grant, now).session_ttl_seconds == 100
    refute inspect(grant) =~ bootstrap["capability"]

    assert {:error, :invalid_endpoint} =
             IexBootstrap.validate(
               put_in(bootstrap, ["endpoint", "host"], "192.168.1.2"),
               target,
               now
             )

    wrong_target = Map.put(target, "device", "87654321-1234-1234-1234-123456789abc")
    assert {:error, :target_mismatch} = IexBootstrap.validate(bootstrap, wrong_target, now)

    assert {:error, :invalid_or_expired_grant} =
             IexBootstrap.validate(
               Map.put(
                 bootstrap,
                 "expires_at",
                 DateTime.add(now, 301, :second) |> DateTime.to_iso8601()
               ),
               target,
               now
             )
  end

  test "Android route is bound to the exact selected ADB serial" do
    now = DateTime.utc_now()

    target =
      target()
      |> Map.merge(%{
        "os" => "android",
        "device" => "emulator-5554",
        "target_arch" => "android-arm64-v8a"
      })

    bootstrap = bootstrap(target, now)

    route = %{
      "kind" => "android_adb_reverse",
      "host_bind_ip" => "127.0.0.1",
      "device_connect_ip" => "127.0.0.1",
      "host_port" => 43_219,
      "device_port" => 43_220,
      "adb_serial" => "emulator-5554"
    }

    bootstrap = Map.put(bootstrap, "transport", route)
    assert {:ok, grant} = IexBootstrap.validate(bootstrap, target, now)
    assert grant.transport.adb_serial == "emulator-5554"

    wrong_serial = put_in(bootstrap, ["transport", "adb_serial"], "other-device")

    assert {:error, :unsupported_or_external_transport} =
             IexBootstrap.validate(wrong_serial, target, now)
  end

  test "bootstrap store consumes a grant once and deletes it before returning" do
    now = DateTime.utc_now()
    root = DesktopSetup.Test.TempDir.create!("desktop-iex-bootstrap")
    File.chmod!(root, 0o700)
    on_exit(fn -> File.rm_rf(root) end)
    target = target()
    bootstrap = bootstrap(target, now)

    assert :ok = IexBootstrapStore.write(root, bootstrap, target, now)
    assert File.exists?(IexBootstrapStore.bootstrap_path(root))
    assert {:ok, grant} = IexBootstrapStore.consume(root, target, now)
    refute File.exists?(IexBootstrapStore.bootstrap_path(root))
    assert {:error, :bootstrap_missing} = IexBootstrapStore.consume(root, target, now)
    assert {:ok, @capability} = IexBootstrap.decode_capability(grant)
  end

  defp target do
    %{
      "app_id" => "com.example.desktopiexreloadacceptance",
      "app_build_id" => String.duplicate("a", 64),
      "device" => "12345678-1234-1234-1234-123456789abc",
      "elixir_version" => System.version(),
      "erts_version" => List.to_string(:erlang.system_info(:version)),
      "otp_release" => System.otp_release(),
      "os" => "ios",
      "target_arch" => "ios-simulator-arm64"
    }
  end

  defp bootstrap(target, now) do
    transport = %{
      "kind" => "ios_simulator_loopback",
      "host_ip" => "127.0.0.1",
      "host_port" => 43_219
    }

    %{
      "schema_version" => 1,
      "operation" => "iex",
      "build_configuration" => "debug",
      "target_identity_verified" => true,
      "target_access_confirmed" => true,
      "code_execution_confirmed" => true,
      "session_id" => "iex-bootstrap-0001",
      "target" => target,
      "endpoint" => %{
        "scheme" => "tls",
        "host" => "127.0.0.1",
        "port" => 43_219,
        "path" => "/v1/iex"
      },
      "transport" => transport,
      "server_certificate_sha256" => String.duplicate("b", 64),
      "capability" => Base.url_encode64(@capability, padding: false),
      "issued_at" => DateTime.add(now, -5, :second) |> DateTime.to_iso8601(),
      "expires_at" => DateTime.add(now, 100, :second) |> DateTime.to_iso8601(),
      "idle_timeout_seconds" => 60,
      "max_evaluations" => 64
    }
  end
end
