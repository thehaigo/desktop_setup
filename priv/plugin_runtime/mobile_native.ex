defmodule MobileNative do
  @moduledoc """
  Calls an installed mobile plugin from the embedded Elixir application.

  Calls return immediately after sending the request. Handle
  `{:native_result, request_id, result}` in the calling process. On a host
  without a native bridge, `request/4` returns `{:error, :unsupported_platform}`.
  """

  use GenServer

  @max_json_bytes 16_384
  @max_encoded_bytes 4 * div(@max_json_bytes + 2, 3)
  @max_pending 16
  @default_timeout 120_000
  @name_pattern ~r/\A[a-z][a-z0-9_]{0,31}\z/
  @error_pattern ~r/\A[A-Za-z0-9_-]{1,64}\z/
  @token_pattern ~r/\A[0-9a-f]{64}\z/
  @errors %{
    "busy" => :busy,
    "cancelled" => :cancelled,
    "invalid_request" => :invalid_request,
    "invalid_response" => :invalid_response,
    "native_error" => :native_error,
    "unauthorized" => :unauthorized,
    "unavailable" => :unavailable,
    "unsupported" => :unsupported
  }

  @doc """
  Sends a request whose result is delivered to the calling process.

  The input is a JSON object. `:timeout` sets the deadline in milliseconds
  (1 to 300,000; default 120,000). Successful results are `{:ok, value}`;
  errors are atoms for common bridge errors or `{:native, code}` for plugin
  errors. Responses from other requests are never delivered to this caller.
  """
  def request(plugin, action, input \\ %{}, opts \\ [])

  def request(plugin, action, input, opts)
      when is_binary(plugin) and is_binary(action) and is_map(input) and is_list(opts) do
    with true <- Keyword.keyword?(opts),
         timeout when is_integer(timeout) and timeout in 1..300_000 <-
           Keyword.get(opts, :timeout, @default_timeout),
         true <- Regex.match?(@name_pattern, plugin) and Regex.match?(@name_pattern, action),
         {:ok, json} <- encode_json(input),
         true <- byte_size(json) <= @max_json_bytes || {:error, :input_too_large},
         {:ok, port} <- bridge_port(),
         :ok <- ensure_started() do
      GenServer.call(__MODULE__, {:request, plugin, action, json, timeout, port})
    else
      {:error, _} = error -> error
      _ -> {:error, :invalid_request}
    end
  end

  def request(_, _, _, _), do: {:error, :invalid_request}

  @doc """
  Stops delivery of a pending request owned by the calling process.
  This does not dismiss a system dialog already presented by the plugin.
  """
  def cancel(id) when is_binary(id) do
    case Process.whereis(__MODULE__) do
      nil -> :ok
      pid -> GenServer.call(pid, {:cancel, id})
    end
  end

  defp ensure_started do
    if Process.whereis(__MODULE__), do: :ok, else: start()
  end

  defp start do
    case GenServer.start(__MODULE__, nil, name: __MODULE__) do
      {:ok, _pid} -> :ok
      {:error, {:already_started, _pid}} -> :ok
      {:error, _reason} -> {:error, :unavailable}
    end
  end

  @impl true
  def init(nil), do: {:ok, %{socket: nil, pending: %{}, references: %{}}}

  @impl true
  def handle_call({:request, _, _, _, _, _}, _from, state)
      when map_size(state.pending) >= @max_pending do
    {:reply, {:error, :busy}, state}
  end

  def handle_call({:request, plugin, action, json, timeout, port}, {owner, _}, state) do
    token = System.get_env("MOBILE_PLUGIN_TOKEN")
    id = Base.encode16(:crypto.strong_rand_bytes(16), case: :lower)
    ref = System.unique_integer([:positive, :monotonic])

    payload =
      :json.encode([
        ":mobile_plugin",
        ":request",
        [plugin, action, id, Base.encode64(json), token]
      ])

    case connect(state, port) do
      {:error, reason} ->
        {:reply, {:error, reason}, state}

      {:ok, state} ->
        case :gen_tcp.send(state.socket, [<<ref::64>>, payload]) do
          :ok ->
            entry = %{
              owner: owner,
              monitor: Process.monitor(owner),
              timer: Process.send_after(self(), {:deadline, id}, timeout),
              ref: ref,
              accepted: false
            }

            {:reply, {:ok, id},
             %{
               state
               | pending: Map.put(state.pending, id, entry),
                 references: Map.put(state.references, ref, id)
             }}

          {:error, _reason} ->
            {:reply, {:error, :disconnected}, disconnect(state)}
        end
    end
  end

  def handle_call({:cancel, id}, {owner, _}, state) do
    case state.pending[id] do
      %{owner: ^owner} -> {:reply, :ok, finish(state, id, nil)}
      _ -> {:reply, :ok, state}
    end
  end

  @impl true
  def handle_info({:tcp, socket, frame}, %{socket: socket} = state) do
    state = handle_frame(frame, state)

    case :inet.setopts(socket, active: :once) do
      :ok -> {:noreply, state}
      {:error, _reason} -> {:noreply, disconnect(state)}
    end
  end

  def handle_info({:tcp_closed, socket}, %{socket: socket} = state),
    do: {:noreply, disconnect(state)}

  def handle_info({:tcp_error, socket, _reason}, %{socket: socket} = state),
    do: {:noreply, disconnect(state)}

  def handle_info({:deadline, id}, state), do: {:noreply, finish(state, id, {:error, :timeout})}

  def handle_info({:DOWN, monitor, :process, _pid, _reason}, state) do
    case Enum.find(state.pending, fn {_id, req} -> req.monitor == monitor end) do
      {id, _} -> {:noreply, finish(state, id, nil)}
      nil -> {:noreply, state}
    end
  end

  def handle_info(_event, state), do: {:noreply, state}

  defp connect(%{socket: nil} = state, port) do
    opts = [:binary, packet: 4, packet_size: 32_768, active: :once, send_timeout: 500]

    case :gen_tcp.connect({127, 0, 0, 1}, port, opts, 500) do
      {:ok, socket} -> {:ok, %{state | socket: socket}}
      {:error, _reason} -> {:error, :unavailable}
    end
  end

  defp connect(state, _port), do: {:ok, state}

  defp handle_frame(<<0::64, payload::binary>>, state) do
    with {:ok, ["mobile_plugin.result", id, encoded]} <- decode_json(payload),
         %{accepted: true} <- state.pending[id] do
      finish(state, id, decode_result(encoded))
    else
      _ -> state
    end
  end

  defp handle_frame(<<ref::64, payload::binary>>, state) do
    id = state.references[ref]

    case state.pending[id] do
      %{accepted: false} = entry ->
        case decode_json(payload) do
          {:ok, "accepted"} ->
            %{state | pending: Map.put(state.pending, id, %{entry | accepted: true})}

          {:ok, status} when status in ["unsupported", "unauthorized", "invalid_request"] ->
            finish(state, id, {:error, Map.fetch!(@errors, status)})

          _ ->
            finish(state, id, {:error, :invalid_response})
        end

      _ ->
        state
    end
  end

  defp handle_frame(_frame, state), do: state

  defp decode_result(encoded)
       when is_binary(encoded) and byte_size(encoded) <= @max_encoded_bytes do
    with {:ok, bytes} when byte_size(bytes) <= @max_json_bytes <- Base.decode64(encoded),
         {:ok, decoded} <- decode_json(bytes) do
      case decoded do
        %{"status" => "ok", "value" => value} ->
          {:ok, value}

        %{"status" => "error", "code" => code} when is_binary(code) ->
          if Regex.match?(@error_pattern, code),
            do: {:error, Map.get(@errors, code, {:native, code})},
            else: {:error, :invalid_response}

        _ ->
          {:error, :invalid_response}
      end
    else
      _ -> {:error, :invalid_response}
    end
  end

  defp decode_result(_), do: {:error, :invalid_response}

  defp finish(state, id, result) do
    case Map.pop(state.pending, id) do
      {nil, _pending} ->
        state

      {entry, pending} ->
        Process.demonitor(entry.monitor, [:flush])
        Process.cancel_timer(entry.timer)
        if result, do: send(entry.owner, {:native_result, id, result})
        %{state | pending: pending, references: Map.delete(state.references, entry.ref)}
    end
  end

  defp disconnect(state) do
    :gen_tcp.close(state.socket)

    Enum.reduce(Map.keys(state.pending), %{state | socket: nil}, fn id, state ->
      finish(state, id, {:error, :disconnected})
    end)
  end

  defp bridge_port do
    with token when is_binary(token) <- System.get_env("MOBILE_PLUGIN_TOKEN"),
         true <- Regex.match?(@token_pattern, token),
         port when is_binary(port) <- System.get_env("BRIDGE_PORT"),
         {port, ""} when port in 1..65_535 <- Integer.parse(port) do
      {:ok, port}
    else
      _ -> {:error, :unsupported_platform}
    end
  end

  defp encode_json(value) do
    {:ok, :json.encode(value) |> IO.iodata_to_binary()}
  rescue
    ErlangError -> {:error, :invalid_request}
  end

  defp decode_json(bytes) do
    {:ok, :json.decode(bytes)}
  rescue
    ErlangError -> {:error, :invalid_response}
  end
end
