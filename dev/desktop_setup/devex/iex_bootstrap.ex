defmodule DesktopSetup.Devex.IexBootstrap do
  @moduledoc """
  Validates a single-use, exact-target IEx grant staged in an app-private
  Debug directory. The capability is deliberately omitted from inspection.
  """

  @enforce_keys [
    :session_id,
    :target,
    :endpoint,
    :transport,
    :server_certificate_sha256,
    :capability,
    :issued_at,
    :expires_at,
    :idle_timeout_seconds,
    :max_evaluations
  ]
  @derive {Inspect,
           only: [
             :session_id,
             :target,
             :endpoint,
             :transport,
             :server_certificate_sha256,
             :issued_at,
             :expires_at,
             :idle_timeout_seconds,
             :max_evaluations
           ]}
  defstruct @enforce_keys

  @max_lifetime_seconds 300
  @bootstrap_keys ~w(schema_version operation build_configuration target_identity_verified target_access_confirmed code_execution_confirmed session_id target endpoint transport server_certificate_sha256 capability issued_at expires_at idle_timeout_seconds max_evaluations)
  @target_keys ~w(app_build_id app_id device elixir_version erts_version otp_release os target_arch)
  @endpoint_keys ~w(host path port scheme)
  @ios_route_keys ~w(host_ip host_port kind)
  @android_route_keys ~w(adb_serial device_connect_ip device_port host_bind_ip host_port kind)
  @app_id ~r/\A[A-Za-z0-9-]+(?:\.[A-Za-z0-9-]+)+\z/
  @ios_udid ~r/\A[0-9A-Fa-f]{8}-[0-9A-Fa-f]{4}-[0-9A-Fa-f]{4}-[0-9A-Fa-f]{4}-[0-9A-Fa-f]{12}\z/
  @device_id ~r/\A[A-Za-z0-9][A-Za-z0-9._:-]{0,127}\z/
  @sha256 ~r/\A[0-9a-f]{64}\z/
  @capability ~r/\A[A-Za-z0-9_-]{43}\z/
  @session_id ~r/\Aiex-[a-zA-Z0-9][a-zA-Z0-9-]{7,63}\z/

  def max_lifetime_seconds, do: @max_lifetime_seconds

  def validate(bootstrap, expected_target, now \\ DateTime.utc_now())

  def validate(bootstrap, expected_target, %DateTime{} = now)
      when is_map(bootstrap) and is_map(expected_target) do
    with :ok <- exact_keys(bootstrap, @bootstrap_keys),
         :ok <- validate_target(bootstrap["target"]),
         :ok <- validate_target(expected_target),
         :ok <- target_matches(bootstrap["target"], expected_target),
         :ok <- validate_endpoint(bootstrap["endpoint"]),
         {:ok, transport} <- validate_transport(bootstrap["transport"], bootstrap["target"]),
         :ok <- validate_digest(bootstrap["server_certificate_sha256"]),
         :ok <- validate_capability(bootstrap["capability"]),
         :ok <- validate_session_id(bootstrap["session_id"]),
         :ok <- validate_times(bootstrap["issued_at"], bootstrap["expires_at"], now),
         true <- bootstrap["schema_version"] == 1,
         true <- bootstrap["operation"] == "iex",
         true <- bootstrap["build_configuration"] == "debug",
         true <- bootstrap["target_identity_verified"] == true,
         true <- bootstrap["target_access_confirmed"] == true,
         true <- bootstrap["code_execution_confirmed"] == true,
         idle <- bootstrap["idle_timeout_seconds"],
         true <- is_integer(idle) and idle in 1..60,
         limit <- bootstrap["max_evaluations"],
         true <- is_integer(limit) and limit in 1..64 do
      {:ok,
       %__MODULE__{
         session_id: bootstrap["session_id"],
         target: bootstrap["target"],
         endpoint: bootstrap["endpoint"],
         transport: transport,
         server_certificate_sha256: bootstrap["server_certificate_sha256"],
         capability: bootstrap["capability"],
         issued_at: bootstrap["issued_at"],
         expires_at: bootstrap["expires_at"],
         idle_timeout_seconds: idle,
         max_evaluations: limit
       }}
    else
      false -> {:error, :invalid_bootstrap}
      {:error, _reason} = error -> error
    end
  rescue
    _ -> {:error, :invalid_bootstrap}
  catch
    _, _ -> {:error, :invalid_bootstrap}
  end

  def validate(_, _, _), do: {:error, :invalid_bootstrap}

  def session_options(grant, now \\ DateTime.utc_now())

  def session_options(%__MODULE__{} = grant, %DateTime{} = now) do
    ttl =
      with {:ok, expires, _offset} <- parse_time(grant.expires_at),
           true <- DateTime.compare(expires, now) == :gt do
        DateTime.diff(expires, now, :second)
      else
        _ -> 0
      end

    %{
      target_identity_verified: true,
      target_access_confirmed: true,
      code_execution_confirmed: true,
      build_configuration: :debug,
      transport: grant.transport,
      session_id: grant.session_id,
      session_ttl_seconds: ttl,
      idle_timeout_seconds: grant.idle_timeout_seconds,
      max_evaluations: grant.max_evaluations
    }
  rescue
    _ -> %{}
  end

  def session_options(_, _), do: %{}

  def decode_capability(%__MODULE__{capability: encoded}) do
    case Base.url_decode64(encoded, padding: false) do
      {:ok, raw} when byte_size(raw) == 32 -> {:ok, raw}
      _ -> {:error, :invalid_capability}
    end
  rescue
    _ -> {:error, :invalid_capability}
  end

  def decode_capability(_), do: {:error, :invalid_capability}

  defp validate_target(target) when is_map(target) do
    with :ok <- exact_keys(target, @target_keys),
         true <- Regex.match?(@app_id, target["app_id"]),
         true <- valid_device?(target["os"], target["device"]),
         true <-
           target["target_arch"] in [
             "ios-simulator-arm64",
             "ios-simulator-x86_64",
             "ios-device-arm64",
             "android-arm64-v8a",
             "android-armeabi-v7a",
             "android-x86_64"
           ],
         true <- Regex.match?(@sha256, target["app_build_id"]),
         true <- valid_identity_text?(target["elixir_version"], 32),
         true <- valid_identity_text?(target["erts_version"], 32),
         true <- valid_identity_text?(target["otp_release"], 32),
         true <- arch_matches_os?(target["os"], target["target_arch"]) do
      :ok
    else
      _ -> {:error, :invalid_target}
    end
  end

  defp validate_target(_), do: {:error, :invalid_target}

  defp target_matches(target, expected_target) do
    if target == expected_target, do: :ok, else: {:error, :target_mismatch}
  end

  defp validate_endpoint(endpoint) when is_map(endpoint) do
    with :ok <- exact_keys(endpoint, @endpoint_keys),
         true <- endpoint["scheme"] == "tls",
         true <- endpoint["host"] == "127.0.0.1",
         true <- endpoint["path"] == "/v1/iex",
         true <- is_integer(endpoint["port"]) and endpoint["port"] in 1..65_535 do
      :ok
    else
      _ -> {:error, :invalid_endpoint}
    end
  end

  defp validate_endpoint(_), do: {:error, :invalid_endpoint}

  defp validate_transport(route, %{"os" => "ios"}) when is_map(route) do
    with :ok <- exact_keys(route, @ios_route_keys),
         true <- route["kind"] == "ios_simulator_loopback",
         true <- route["host_ip"] == "127.0.0.1",
         true <- is_integer(route["host_port"]) and route["host_port"] in 1..65_535 do
      {:ok,
       %{
         kind: :ios_simulator_loopback,
         host_ip: {127, 0, 0, 1},
         host_port: route["host_port"]
       }}
    else
      _ -> {:error, :unsupported_or_external_transport}
    end
  end

  defp validate_transport(route, %{"os" => "android", "device" => serial})
       when is_map(route) do
    with :ok <- exact_keys(route, @android_route_keys),
         true <- route["kind"] == "android_adb_reverse",
         true <- route["host_bind_ip"] == "127.0.0.1",
         true <- route["device_connect_ip"] == "127.0.0.1",
         true <- route["adb_serial"] == serial,
         true <- is_integer(route["host_port"]) and route["host_port"] in 1..65_535,
         true <- is_integer(route["device_port"]) and route["device_port"] in 1..65_535 do
      {:ok,
       %{
         kind: :android_adb_reverse,
         host_bind_ip: {127, 0, 0, 1},
         device_connect_ip: {127, 0, 0, 1},
         adb_serial: serial,
         host_port: route["host_port"],
         device_port: route["device_port"]
       }}
    else
      _ -> {:error, :unsupported_or_external_transport}
    end
  end

  defp validate_transport(_, _), do: {:error, :unsupported_or_external_transport}

  defp validate_digest(value),
    do:
      if(is_binary(value) and Regex.match?(@sha256, value),
        do: :ok,
        else: {:error, :invalid_certificate_pin}
      )

  defp validate_capability(value) when is_binary(value) do
    with true <- Regex.match?(@capability, value),
         {:ok, decoded} <- Base.url_decode64(value, padding: false),
         true <- byte_size(decoded) == 32 do
      :ok
    else
      _ -> {:error, :invalid_capability}
    end
  end

  defp validate_capability(_), do: {:error, :invalid_capability}

  defp validate_session_id(value) when is_binary(value) do
    if Regex.match?(@session_id, value), do: :ok, else: {:error, :invalid_session_id}
  end

  defp validate_session_id(_), do: {:error, :invalid_session_id}

  defp validate_times(issued_at, expires_at, now) do
    with {:ok, issued, _issued_offset} <- parse_time(issued_at),
         {:ok, expires, _expires_offset} <- parse_time(expires_at),
         true <- DateTime.compare(issued, now) != :gt,
         true <- DateTime.compare(expires, now) == :gt,
         lifetime <- DateTime.diff(expires, issued, :microsecond),
         true <- lifetime in 1..(@max_lifetime_seconds * 1_000_000) do
      :ok
    else
      _ -> {:error, :invalid_or_expired_grant}
    end
  end

  defp parse_time(value) when is_binary(value), do: DateTime.from_iso8601(value)
  defp parse_time(_), do: {:error, :invalid_time}

  defp valid_device?("ios", device), do: is_binary(device) and Regex.match?(@ios_udid, device)

  defp valid_device?("android", device),
    do: is_binary(device) and Regex.match?(@device_id, device)

  defp valid_device?(_, _), do: false

  defp arch_matches_os?("ios", "ios-" <> _), do: true
  defp arch_matches_os?("android", "android-" <> _), do: true
  defp arch_matches_os?(_, _), do: false

  defp valid_identity_text?(value, max_bytes),
    do:
      is_binary(value) and byte_size(value) in 1..max_bytes and
        not String.contains?(value, ["\r", "\n", <<0>>])

  defp exact_keys(map, keys),
    do:
      if(is_map(map) and Enum.sort(Map.keys(map)) == Enum.sort(keys),
        do: :ok,
        else: {:error, :invalid_bootstrap}
      )
end
