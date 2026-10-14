defmodule DesktopSetup.Devex.StatusBootstrap do
  @moduledoc """
  Validates a one-shot, status-only bootstrap received from a platform adapter.

  This module does not create credentials, read or write app containers, open a
  listener, or make a network request. A future adapter must authenticate the
  capability over standard TLS and turn the verified grant into the session
  accepted by `DevProtocol`.
  """

  @enforce_keys [
    :target,
    :endpoint,
    :server_certificate_sha256,
    :capability,
    :issued_at,
    :expires_at
  ]
  @derive {Inspect,
           only: [
             :target,
             :endpoint,
             :server_certificate_sha256,
             :issued_at,
             :expires_at
           ]}
  defstruct @enforce_keys

  @max_lifetime_seconds 60
  @bootstrap_keys ~w(
    schema_version
    operation
    target
    endpoint
    server_certificate_sha256
    capability
    issued_at
    expires_at
  )
  @target_keys ~w(app_id os device)
  @endpoint_keys ~w(scheme host port path)
  @app_id ~r/\A[A-Za-z0-9-]+(?:\.[A-Za-z0-9-]+)+\z/
  @device_id ~r/\A[A-Za-z0-9][A-Za-z0-9._:-]{0,127}\z/
  @ios_udid ~r/\A[0-9A-Fa-f]{8}-[0-9A-Fa-f]{4}-[0-9A-Fa-f]{4}-[0-9A-Fa-f]{4}-[0-9A-Fa-f]{12}\z/
  @sha256 ~r/\A[0-9a-f]{64}\z/
  @capability ~r/\A[A-Za-z0-9_-]{43}\z/

  def max_lifetime_seconds, do: @max_lifetime_seconds

  @doc "Validates a decoded bootstrap against the exact selected target and time."
  def validate(bootstrap, expected_target, now \\ DateTime.utc_now())

  def validate(bootstrap, expected_target, %DateTime{} = now)
      when is_map(bootstrap) and is_map(expected_target) do
    with :ok <- exact_keys(bootstrap, @bootstrap_keys),
         :ok <- valid_target(bootstrap["target"]),
         :ok <- target_matches(bootstrap["target"], expected_target),
         :ok <- valid_endpoint(bootstrap["endpoint"]),
         :ok <- valid_certificate_pin(bootstrap["server_certificate_sha256"]),
         :ok <- valid_capability(bootstrap["capability"]),
         :ok <- validate_grant_time(bootstrap["issued_at"], bootstrap["expires_at"], now),
         true <- bootstrap["schema_version"] == 1,
         true <- bootstrap["operation"] == "status" do
      {:ok,
       %__MODULE__{
         target: bootstrap["target"],
         endpoint: bootstrap["endpoint"],
         server_certificate_sha256: bootstrap["server_certificate_sha256"],
         capability: bootstrap["capability"],
         issued_at: bootstrap["issued_at"],
         expires_at: bootstrap["expires_at"]
       }}
    else
      false -> {:error, :invalid_bootstrap}
      {:error, reason} -> {:error, reason}
    end
  rescue
    _ -> {:error, :invalid_bootstrap}
  end

  def validate(_, _, _), do: {:error, :invalid_bootstrap}

  defp exact_keys(map, keys) do
    if Enum.sort(Map.keys(map)) == Enum.sort(keys), do: :ok, else: {:error, :invalid_bootstrap}
  end

  defp valid_target(target) when is_map(target) do
    with :ok <- exact_keys(target, @target_keys),
         true <- target["os"] in ["ios", "android"],
         true <- is_binary(target["device"]),
         true <- valid_device?(target["os"], target["device"]),
         true <- is_binary(target["app_id"]),
         true <- Regex.match?(@app_id, target["app_id"]) do
      :ok
    else
      _ -> {:error, :invalid_target}
    end
  end

  defp valid_target(_), do: {:error, :invalid_target}

  defp valid_device?("ios", device), do: Regex.match?(@ios_udid, device)
  defp valid_device?("android", device), do: Regex.match?(@device_id, device)

  defp target_matches(target, expected_target) do
    with :ok <- valid_target(expected_target),
         true <- target == expected_target do
      :ok
    else
      _ -> {:error, :target_mismatch}
    end
  end

  defp valid_endpoint(endpoint) when is_map(endpoint) do
    with :ok <- exact_keys(endpoint, @endpoint_keys),
         true <- endpoint["scheme"] == "https",
         true <- endpoint["host"] == "127.0.0.1",
         true <- is_integer(endpoint["port"]) and endpoint["port"] in 1..65_535,
         true <- endpoint["path"] == "/v1/status" do
      :ok
    else
      _ -> {:error, :invalid_endpoint}
    end
  end

  defp valid_endpoint(_), do: {:error, :invalid_endpoint}

  defp valid_certificate_pin(value) when is_binary(value) do
    if Regex.match?(@sha256, value), do: :ok, else: {:error, :invalid_certificate_pin}
  end

  defp valid_certificate_pin(_), do: {:error, :invalid_certificate_pin}

  defp valid_capability(value) when is_binary(value) do
    if Regex.match?(@capability, value), do: :ok, else: {:error, :invalid_capability}
  end

  defp valid_capability(_), do: {:error, :invalid_capability}

  defp validate_grant_time(issued_at, expires_at, now) do
    with {:ok, issued, _} <- DateTime.from_iso8601(issued_at),
         {:ok, expires, _} <- DateTime.from_iso8601(expires_at),
         true <- DateTime.compare(issued, now) != :gt,
         true <- DateTime.compare(expires, now) == :gt,
         lifetime <- DateTime.diff(expires, issued, :microsecond),
         true <- lifetime in 1..(@max_lifetime_seconds * 1_000_000) do
      :ok
    else
      _ -> {:error, :invalid_or_expired_grant}
    end
  end
end
