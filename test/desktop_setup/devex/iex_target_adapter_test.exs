defmodule DesktopSetup.Devex.IexTargetAdapterTest do
  use ExUnit.Case, async: true

  alias DesktopSetup.Devex.{IexDevBundle, StatusTargetAdapter}

  @ios_target %{
    "app_id" => "com.example.desktopiexreloadacceptance",
    "app_build_id" => String.duplicate("a", 64),
    "device" => "12345678-1234-1234-1234-123456789abc",
    "elixir_version" => System.version(),
    "erts_version" => List.to_string(:erlang.system_info(:version)),
    "otp_release" => System.otp_release(),
    "os" => "ios",
    "target_arch" => "ios-simulator-arm64"
  }

  test "stages and removes only the exact iOS Simulator IEx root" do
    scratch = DesktopSetup.Test.TempDir.create!("desktop-iex-ios-adapter")
    container = Path.join(scratch, "container")
    bundle_path = Path.join(scratch, "bundle")
    File.mkdir_p!(Path.join(container, "Library/#{@ios_target["app_id"]}"))
    sibling = Path.join(container, "Library/#{@ios_target["app_id"]}/app-data.txt")
    File.write!(sibling, "preserve")
    on_exit(fn -> File.rm_rf(scratch) end)

    assert {:ok, _bundle} =
             IexDevBundle.build(bundle_path, @ios_target, :desktop_iex_reload_acceptance)

    command = fn "xcrun", ["simctl", "get_app_container", _device, _app_id, "data"], _timeout ->
      {:ok, 0, container}
    end

    callbacks = StatusTargetAdapter.callbacks(@ios_target, operation: :iex, command: command)
    iex_root = Path.join([container, "Library", @ios_target["app_id"], "desktop_dev", "iex"])
    bootstrap = bootstrap(@ios_target, :ios)

    assert :ok = callbacks.stage.(bundle_path, bootstrap, @ios_target)
    assert {:ok, verified} = IexDevBundle.verify(iex_root)
    assert map_size(verified.modules) == length(IexDevBundle.support_modules())
    assert File.stat!(iex_root).mode |> Bitwise.band(0o777) == 0o700
    assert File.stat!(Path.join(iex_root, "bootstrap.json")).mode |> Bitwise.band(0o777) == 0o600
    assert {:error, :diagnostic_unavailable} = callbacks.diagnostic.(@ios_target)

    assert :ok = callbacks.cleanup.(@ios_target)
    refute File.exists?(iex_root)
    assert File.read!(sibling) == "preserve"
    File.rm_rf!(scratch)
  end

  test "Android stream stages the capability only through exact-app stdin and scopes reverse to the serial" do
    scratch = DesktopSetup.Test.TempDir.create!("desktop-iex-android-adapter")
    bundle_path = Path.join(scratch, "bundle")

    target =
      Map.merge(@ios_target, %{
        "device" => "emulator-5554",
        "os" => "android",
        "target_arch" => "android-arm64-v8a"
      })

    app_id = target["app_id"]

    on_exit(fn -> File.rm_rf(scratch) end)

    assert {:ok, _bundle} =
             IexDevBundle.build(bundle_path, target, :desktop_iex_reload_acceptance)

    parent = self()
    capability = Base.url_encode64(:binary.copy(<<0x5A>>, 32), padding: false)

    command = fn "adb", args, _timeout ->
      send(parent, {:adb_command, args})

      case args do
        ["-s", "emulator-5554", "shell", "-T", "run-as", ^app_id, "pwd"] ->
          {:ok, 0, "/data/user/0/#{app_id}\n"}

        ["-s", "emulator-5554", "shell", "-T", "run-as", ^app_id, "sh", "-c", script] ->
          output = if String.contains?(script, "printf '%s' \"$created_dev\""), do: "1", else: ""
          {:ok, 0, output}

        _ ->
          {:ok, 0, ""}
      end
    end

    stream = fn "adb", args, bytes, _cwd ->
      Process.put({__MODULE__, :streamed}, [
        {args, bytes} | Process.get({__MODULE__, :streamed}, [])
      ])

      :ok
    end

    callbacks =
      StatusTargetAdapter.callbacks(target, operation: :iex, command: command, stream: stream)

    bootstrap = bootstrap(target, :android)

    assert :ok = callbacks.stage.(bundle_path, bootstrap, target)

    adapter_state =
      Enum.find_value(Process.get(), fn {_key, value} ->
        if is_map(value) and Map.get(value, :os) == "android" and Map.get(value, :owned) == true,
          do: value
      end)

    assert adapter_state[:port] == 43_129
    assert adapter_state[:root_name] == "iex"

    streamed = Process.get({__MODULE__, :streamed}, [])
    assert length(streamed) == length(IexDevBundle.support_modules()) + 2
    assert Enum.any?(streamed, fn {_args, bytes} -> bytes =~ capability end)

    assert Enum.all?(streamed, fn {args, _bytes} ->
             Enum.join(args, " ") =~ target["app_id"] and
               Enum.join(args, " ") =~ "/files/desktop_dev/iex/"
           end)

    assert_received {:adb_command, ["-s", "emulator-5554", "reverse", "tcp:43129", "tcp:43129"]}
    assert :ok = callbacks.cleanup.(target)
    assert_received {:adb_command, ["-s", "emulator-5554", "reverse", "--remove", "tcp:43129"]}
  end

  defp bootstrap(target, os) do
    now = DateTime.utc_now()
    capability = Base.url_encode64(:binary.copy(<<0x5A>>, 32), padding: false)

    transport =
      if os == :ios do
        %{"kind" => "ios_simulator_loopback", "host_ip" => "127.0.0.1", "host_port" => 43_129}
      else
        %{
          "kind" => "android_adb_reverse",
          "host_bind_ip" => "127.0.0.1",
          "device_connect_ip" => "127.0.0.1",
          "host_port" => 43_129,
          "device_port" => 43_129,
          "adb_serial" => target["device"]
        }
      end

    %{
      "schema_version" => 1,
      "operation" => "iex",
      "build_configuration" => "debug",
      "target_identity_verified" => true,
      "target_access_confirmed" => true,
      "code_execution_confirmed" => true,
      "session_id" => "iex-adapter-0001",
      "target" => target,
      "endpoint" => %{
        "scheme" => "tls",
        "host" => "127.0.0.1",
        "port" => 43_129,
        "path" => "/v1/iex"
      },
      "transport" => transport,
      "server_certificate_sha256" => String.duplicate("b", 64),
      "capability" => capability,
      "issued_at" => DateTime.add(now, -1, :second) |> DateTime.to_iso8601(),
      "expires_at" => DateTime.add(now, 100, :second) |> DateTime.to_iso8601(),
      "idle_timeout_seconds" => 60,
      "max_evaluations" => 64
    }
  end
end
