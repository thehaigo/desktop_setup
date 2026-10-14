defmodule DesktopSetup.Devex.IexWireTest do
  use ExUnit.Case, async: true

  alias DesktopSetup.Devex.IexWire

  test "round trips one bounded JSON map and rejects trailing or malformed bytes" do
    message = %{"operation" => "eval", "sequence" => 1, "expression" => "1 + 1"}
    assert {:ok, frame} = IexWire.encode_frame(message)
    assert {:ok, ^message} = IexWire.decode_frame(frame)
    assert {:error, :invalid_frame} = IexWire.decode_frame(frame <> <<0>>)
    assert {:error, :invalid_frame} = IexWire.decode_frame(<<0, 0, 0, 0>>)
    assert {:error, :invalid_frame} = IexWire.decode_frame(<<0, 0, 0, 1, ?[>>)
  end

  test "bounds a frame before encoding or receiving its body" do
    large = %{"payload" => String.duplicate("x", IexWire.max_frame_bytes())}
    assert {:error, :frame_too_large} = IexWire.encode_frame(large)

    oversized_header = <<IexWire.max_frame_bytes() + 1::unsigned-big-32>>

    recv_fun = fn _socket, 4, _timeout ->
      {:ok, oversized_header}
    end

    assert {:error, :invalid_frame} = IexWire.recv_frame(:synthetic, 100, recv_fun)
  end

  test "reads a frame in short loopback-style chunks under one deadline" do
    message = %{"operation" => "close", "sequence" => 8}
    assert {:ok, frame} = IexWire.encode_frame(message)
    ref = make_ref()
    Process.put(ref, frame)

    recv_fun = fn _socket, requested, _timeout ->
      remaining = Process.get(ref)
      count = min(requested, 2)
      <<chunk::binary-size(^count), tail::binary>> = remaining
      Process.put(ref, tail)
      {:ok, chunk}
    end

    assert {:ok, ^message} = IexWire.recv_frame(:synthetic_loopback, 500, recv_fun)
    assert Process.get(ref) == <<>>
  end

  test "reports a bounded timeout and rejects empty or non-map frames" do
    timeout_fun = fn _socket, _length, _timeout -> {:error, :timeout} end
    assert {:error, :timeout} = IexWire.recv_frame(:synthetic, 100, timeout_fun)

    empty_body = <<0, 0, 0, 1, ?0>>
    ref = make_ref()
    Process.put(ref, empty_body)

    recv_fun = fn _socket, requested, _timeout ->
      <<chunk::binary-size(^requested), tail::binary>> = Process.get(ref)
      Process.put(ref, tail)
      {:ok, chunk}
    end

    assert {:error, :invalid_frame} = IexWire.recv_frame(:synthetic, 100, recv_fun)
  end

  test "classifies send failures without retaining transport error details" do
    cases = [
      {:peer_closed, {:error, :closed}},
      {:not_owner, {:error, :not_owner}},
      {:not_connected, {:error, :enotconn}},
      {:timeout, {:error, :timeout}},
      {:tls_alert, {:error, {:tls_alert, {:fatal, {:internal_error, "private-detail"}}}}},
      {:transport_error, {:error, {:private_transport_reason, "private-detail"}}},
      {:invalid_return, {:private_return, "private-detail"}}
    ]

    for {category, send_result} <- cases do
      send_fun = fn _socket, _bytes -> send_result end

      result = IexWire.send_frame(:synthetic, %{"operation" => "eval"}, send_fun)
      assert result == {:error, category}
      refute inspect(result) =~ "private-detail"
    end

    assert {:error, :send_exception} =
             IexWire.send_frame(:synthetic, %{"operation" => "eval"}, fn _socket, _bytes ->
               raise "private-detail"
             end)

    assert {:error, :frame_too_large} =
             IexWire.send_frame(
               :synthetic,
               %{"payload" => String.duplicate("x", IexWire.max_frame_bytes())},
               fn _socket, _bytes -> :ok end
             )

    assert {:error, :invalid_frame} = IexWire.send_frame(:synthetic, :not_a_map)
    assert {:error, :invalid_arguments} = IexWire.send_frame(:synthetic, %{}, :not_a_function)
  end
end
