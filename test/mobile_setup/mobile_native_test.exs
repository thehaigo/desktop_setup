Code.require_file("../../priv/plugin_runtime/mobile_native.ex", __DIR__)

defmodule MobileSetup.MobileNativeTest do
  use ExUnit.Case, async: false

  @token String.duplicate("ab", 32)
  @tcp_opts [:binary, ip: {127, 0, 0, 1}, packet: 4, active: false]

  setup do
    previous = Map.take(System.get_env(), ["BRIDGE_PORT", "MOBILE_PLUGIN_TOKEN"])
    {:ok, listener} = :gen_tcp.listen(0, @tcp_opts)
    {:ok, port} = :inet.port(listener)
    System.put_env(%{"BRIDGE_PORT" => Integer.to_string(port), "MOBILE_PLUGIN_TOKEN" => @token})

    on_exit(fn ->
      if pid = Process.whereis(MobileNative), do: GenServer.stop(pid)
      Enum.each(["BRIDGE_PORT", "MOBILE_PLUGIN_TOKEN"], &System.delete_env/1)
      System.put_env(previous)
    end)

    %{listener: listener}
  end

  test "returns a correlated async result after native acknowledgement", %{listener: listener} do
    assert {:ok, id} = MobileNative.request("photo_picker", "pick", %{"limit" => 1})
    {:ok, socket} = :gen_tcp.accept(listener, 1_000)
    ref = assert_request(socket, id, %{"limit" => 1})

    send_result(socket, id, %{"status" => "ok", "value" => "premature"})
    send_frame(socket, ref, "accepted")
    send_result(socket, "old-request", %{"status" => "ok", "value" => "stale"})

    result = %{"path" => "/synthetic/photo.jpg", "mime_type" => "image/jpeg"}
    response = %{"status" => "ok", "value" => result}
    send_result(socket, id, response)
    send_result(socket, id, response)

    assert_receive {:native_result, ^id, {:ok, ^result}}, 1_000
    refute_receive {:native_result, _, _}
  end

  test "returns a native rejection without waiting for a result", %{listener: listener} do
    assert {:ok, id} = MobileNative.request("photo_picker", "pick")
    {:ok, socket} = :gen_tcp.accept(listener, 1_000)
    send_frame(socket, assert_request(socket, id), "unsupported")
    assert_receive {:native_result, ^id, {:error, :unsupported}}, 1_000
  end

  test "native cancellation delivers the cancelled result", %{listener: listener} do
    assert {:ok, id} = MobileNative.request("photo_picker", "pick")
    {:ok, socket} = :gen_tcp.accept(listener, 1_000)
    send_frame(socket, assert_request(socket, id), "accepted")
    send_result(socket, id, %{"status" => "error", "code" => "cancelled"})
    assert_receive {:native_result, ^id, {:error, :cancelled}}, 1_000
  end

  test "ignores a result after the deadline or cancellation", %{listener: listener} do
    assert {:ok, expired_id} = MobileNative.request("photo_picker", "pick", %{}, timeout: 100)
    {:ok, socket} = :gen_tcp.accept(listener, 1_000)
    send_frame(socket, assert_request(socket, expired_id), "accepted")
    assert_receive {:native_result, ^expired_id, {:error, :timeout}}, 1_000

    assert {:ok, cancelled_id} = MobileNative.request("photo_picker", "pick")
    send_frame(socket, assert_request(socket, cancelled_id), "accepted")
    assert :ok = MobileNative.cancel(cancelled_id)

    for id <- [expired_id, cancelled_id] do
      send_result(socket, id, %{"status" => "ok", "value" => "late"})
    end

    refute_receive {:native_result, _, _}
  end

  test "old requests are never replayed after a socket reconnect", %{listener: listener} do
    assert {:ok, id} = MobileNative.request("photo_picker", "pick")
    {:ok, socket} = :gen_tcp.accept(listener, 1_000)
    send_frame(socket, assert_request(socket, id), "accepted")
    :ok = :gen_tcp.close(socket)
    assert_receive {:native_result, ^id, {:error, :disconnected}}, 1_000

    assert {:ok, new_id} = MobileNative.request("photo_picker", "pick")
    {:ok, new_socket} = :gen_tcp.accept(listener, 1_000)
    send_frame(new_socket, assert_request(new_socket, new_id), "accepted")
    send_result(new_socket, new_id, %{"status" => "ok", "value" => 12})
    assert_receive {:native_result, ^new_id, {:ok, 12}}, 1_000
    refute_receive {:native_result, ^id, _}
  end

  test "refuses unbounded or unsupported calls" do
    large = String.duplicate("x", 16_384)
    assert {:error, :input_too_large} = MobileNative.request("photo_picker", "pick", %{s: large})
    assert {:error, :invalid_request} = MobileNative.request("PhotoPicker", "pick")

    assert {:error, :invalid_request} =
             MobileNative.request("photo_picker", "pick", %{pid: self()})

    assert {:error, :invalid_request} =
             MobileNative.request("photo_picker", "pick", %{}, timeout: 0)

    System.delete_env("MOBILE_PLUGIN_TOKEN")
    assert {:error, :unsupported_platform} = MobileNative.request("photo_picker", "pick")
  end

  defp assert_request(socket, id, input \\ %{}) do
    assert {:ok, <<ref::64, json::binary>>} = :gen_tcp.recv(socket, 0, 1_000)

    assert [":mobile_plugin", ":request", ["photo_picker", "pick", ^id, encoded, @token]] =
             :json.decode(json)

    assert encoded |> Base.decode64!() |> :json.decode() == input
    ref
  end

  defp send_result(socket, id, payload) do
    send_frame(socket, 0, ["mobile_plugin.result", id, payload |> encode() |> Base.encode64()])
  end

  defp send_frame(socket, ref, payload) do
    assert :ok = :gen_tcp.send(socket, [<<ref::64>>, encode(payload)])
  end

  defp encode(payload), do: payload |> :json.encode() |> IO.iodata_to_binary()
end
