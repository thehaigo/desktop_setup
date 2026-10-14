defmodule DesktopSetup.Devex.IexProtocol do
  @moduledoc "Target-bound hello and acceptance messages for an IEx stream."

  alias DesktopSetup.Devex.IexSession

  @hello_keys ~w(protocol protocol_version operation session_id target capability)
  @welcome_keys ~w(protocol protocol_version operation session_id target status)
  @ready_keys @welcome_keys

  def hello(%IexSession{} = session, capability) when is_binary(capability) do
    %{
      "protocol" => IexSession.protocol(),
      "protocol_version" => IexSession.protocol_version(),
      "operation" => "hello",
      "session_id" => session.session_id,
      "target" => session.target,
      "capability" => Base.url_encode64(capability, padding: false)
    }
  end

  def hello(_, _), do: %{}

  def authenticate_hello(%IexSession{} = session, capability, hello)
      when is_binary(capability) and is_map(hello) do
    with true <- exact_keys?(hello, @hello_keys),
         true <- hello["protocol"] == IexSession.protocol(),
         true <- hello["protocol_version"] == IexSession.protocol_version(),
         true <- hello["operation"] == "hello",
         true <- hello["session_id"] == session.session_id,
         true <- hello["target"] == session.target,
         {:ok, offered} <- Base.url_decode64(hello["capability"], padding: false),
         true <- secure_equal?(offered, capability) do
      :ok
    else
      _ -> {:error, :authentication_failed}
    end
  rescue
    _ -> {:error, :authentication_failed}
  catch
    _, _ -> {:error, :authentication_failed}
  end

  def authenticate_hello(_, _, _), do: {:error, :authentication_failed}

  def welcome(%IexSession{} = session) do
    %{
      "protocol" => IexSession.protocol(),
      "protocol_version" => IexSession.protocol_version(),
      "operation" => "welcome",
      "session_id" => session.session_id,
      "target" => session.target,
      "status" => "accepted"
    }
  end

  def welcome(_), do: %{}

  def validate_welcome(%IexSession{} = session, welcome) when is_map(welcome) do
    expected = welcome(session)

    if exact_keys?(welcome, @welcome_keys) and welcome == expected,
      do: :ok,
      else: {:error, :target_mismatch}
  end

  def validate_welcome(_, _), do: {:error, :target_mismatch}

  def ready(%IexSession{} = session) do
    %{
      "protocol" => IexSession.protocol(),
      "protocol_version" => IexSession.protocol_version(),
      "operation" => "ready",
      "session_id" => session.session_id,
      "target" => session.target,
      "status" => "ready"
    }
  end

  def ready(_), do: %{}

  def validate_ready(%IexSession{} = session, message) when is_map(message) do
    expected = ready(session)

    if exact_keys?(message, @ready_keys) and message == expected,
      do: :ok,
      else: {:error, :target_mismatch}
  end

  def validate_ready(_, _), do: {:error, :target_mismatch}

  defp exact_keys?(map, keys), do: Enum.sort(Map.keys(map)) == Enum.sort(keys)

  defp secure_equal?(left, right)
       when is_binary(left) and byte_size(left) == 32 and is_binary(right) and
              byte_size(right) == 32 do
    :crypto.hash_equals(left, right)
  rescue
    _ -> false
  end

  defp secure_equal?(_, _), do: false
end
