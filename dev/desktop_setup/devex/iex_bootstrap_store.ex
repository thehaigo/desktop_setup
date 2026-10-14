defmodule DesktopSetup.Devex.IexBootstrapStore do
  @moduledoc """
  Writes and atomically consumes one private IEx bootstrap.

  A grant is deleted before validation or network activity, so it cannot be
  replayed after an app crash or failed TLS handshake. The caller owns and
  removes the `desktop_dev/iex` directory during teardown.
  """

  alias DesktopSetup.Devex.IexBootstrap

  @filename "bootstrap.json"
  @max_bytes 16_384

  def bootstrap_path(root) when is_binary(root), do: Path.join(root, @filename)
  def max_bytes, do: @max_bytes

  def write(root, bootstrap, expected_target, now \\ DateTime.utc_now())

  def write(root, bootstrap, expected_target, %DateTime{} = now)
      when is_binary(root) and is_map(bootstrap) and is_map(expected_target) do
    root = Path.expand(root)
    path = bootstrap_path(root)
    bytes = :json.encode(bootstrap) |> IO.iodata_to_binary()

    with :ok <- private_directory(root),
         {:ok, _grant} <- IexBootstrap.validate(bootstrap, expected_target, now),
         true <- byte_size(bytes) in 1..@max_bytes,
         :ok <- write_new(path, bytes) do
      :ok
    else
      _ -> {:error, :bootstrap_stage_failed}
    end
  rescue
    _ -> {:error, :bootstrap_stage_failed}
  catch
    _, _ -> {:error, :bootstrap_stage_failed}
  end

  def write(_, _, _, _), do: {:error, :bootstrap_stage_failed}

  def consume(root, expected_target, now \\ DateTime.utc_now())

  def consume(root, expected_target, %DateTime{} = now)
      when is_binary(root) and is_map(expected_target) do
    root = Path.expand(root)
    source = bootstrap_path(root)

    with :ok <- private_directory(root),
         {:ok, claimed} <- claim(source, root),
         {:ok, bytes} <- read_and_remove(claimed),
         bootstrap when is_map(bootstrap) <- :json.decode(bytes),
         {:ok, grant} <- IexBootstrap.validate(bootstrap, expected_target, now) do
      {:ok, grant}
    else
      {:error, :bootstrap_missing} -> {:error, :bootstrap_missing}
      {:error, :bootstrap_already_consumed} -> {:error, :bootstrap_already_consumed}
      _ -> {:error, :invalid_or_expired_bootstrap}
    end
  rescue
    _ -> {:error, :invalid_or_expired_bootstrap}
  catch
    _, _ -> {:error, :invalid_or_expired_bootstrap}
  end

  def consume(_, _, _), do: {:error, :invalid_or_expired_bootstrap}

  defp private_directory(path) do
    case File.lstat(path) do
      {:ok, %{type: :directory}} -> :ok
      _ -> {:error, :unsafe_iex_directory}
    end
  end

  defp write_new(path, bytes) do
    case File.open(path, [:write, :binary, :exclusive]) do
      {:ok, io} ->
        result =
          with :ok <- File.chmod(path, 0o600),
               :ok <- IO.binwrite(io, bytes) do
            :ok
          end

        close_result = File.close(io)
        if result == :ok and close_result == :ok, do: :ok, else: {:error, :write_failed}

      _ ->
        {:error, :write_failed}
    end
  end

  defp claim(source, root) do
    case File.lstat(source) do
      {:ok, %{type: :regular, size: size}} when size in 1..@max_bytes ->
        suffix = :crypto.strong_rand_bytes(12) |> Base.url_encode64(padding: false)
        claimed = Path.join(root, ".bootstrap-consumed-#{suffix}")

        case File.rename(source, claimed) do
          :ok -> {:ok, claimed}
          {:error, :enoent} -> {:error, :bootstrap_already_consumed}
          _ -> {:error, :bootstrap_claim_failed}
        end

      {:ok, %{type: :regular}} ->
        _ = File.rm(source)
        {:error, :invalid_bootstrap_file}

      {:ok, _} ->
        {:error, :invalid_bootstrap_file}

      {:error, :enoent} ->
        {:error, :bootstrap_missing}

      _ ->
        {:error, :bootstrap_claim_failed}
    end
  end

  defp read_and_remove(path) do
    try do
      case File.read(path) do
        {:ok, bytes} when byte_size(bytes) in 1..@max_bytes -> {:ok, bytes}
        _ -> {:error, :invalid_bootstrap_file}
      end
    after
      _ = File.rm(path)
    end
  end
end
