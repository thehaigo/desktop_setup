defmodule DesktopSetup.Devex.StatusBootstrapStore do
  @moduledoc """
  Atomically consumes a status bootstrap from an app-private status directory.

  The file is renamed out of the well-known location before it is read and is
  deleted before validation or networking completes. This makes retries fail
  closed even when the JSON is invalid or the later TLS exchange fails.
  """

  alias DesktopSetup.Devex.{StatusBootstrap, StatusDiagnostic}

  @filename "bootstrap.json"
  @diagnostic_filename "diagnostic.json"
  @max_bytes 16_384
  @max_diagnostic_bytes 512

  def bootstrap_path(root) when is_binary(root), do: Path.join(root, @filename)

  @doc "Writes one validated bootstrap into an already private, empty status directory."
  def write(root, bootstrap, expected_target, now \\ DateTime.utc_now())

  def write(root, bootstrap, expected_target, %DateTime{} = now)
      when is_binary(root) and is_map(bootstrap) and is_map(expected_target) do
    path = bootstrap_path(Path.expand(root))

    with :ok <- safe_status_directory(Path.dirname(path)),
         {:ok, _grant} <- StatusBootstrap.validate(bootstrap, expected_target, now),
         bytes <- :json.encode(bootstrap) |> IO.iodata_to_binary(),
         true <- byte_size(bytes) in 1..@max_bytes,
         :ok <- write_private_new(path, bytes) do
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

    with :ok <- safe_status_directory(root),
         {:ok, claimed} <- claim_once(source, root),
         {:ok, contents} <- read_and_remove(claimed),
         bootstrap when is_map(bootstrap) <- :json.decode(contents),
         {:ok, _grant} <- StatusBootstrap.validate(bootstrap, expected_target, now) do
      {:ok, bootstrap}
    else
      {:error, :bootstrap_missing} -> {:error, :bootstrap_missing}
      {:error, :bootstrap_already_consumed} -> {:error, :bootstrap_already_consumed}
      {:error, _reason} -> {:error, :invalid_or_expired_bootstrap}
      _ -> {:error, :invalid_or_expired_bootstrap}
    end
  rescue
    _ -> {:error, :invalid_or_expired_bootstrap}
  catch
    _, _ -> {:error, :invalid_or_expired_bootstrap}
  end

  def consume(_, _, _), do: {:error, :invalid_or_expired_bootstrap}

  def max_bytes, do: @max_bytes

  @doc "Atomically stores one bounded stage/reason diagnostic in the private status root."
  def write_diagnostic(root, stage, reason, source \\ :target)

  def write_diagnostic(root, stage, reason, source) when is_binary(root) do
    document = StatusDiagnostic.new(stage, reason, source)
    bytes = :json.encode(document) |> IO.iodata_to_binary()

    with true <- byte_size(bytes) in 1..StatusDiagnostic.max_bytes(),
         :ok <- safe_status_directory(Path.expand(root)),
         path <- Path.join(Path.expand(root), @diagnostic_filename),
         :ok <- replace_diagnostic(path, bytes) do
      :ok
    else
      _ -> {:error, :diagnostic_write_failed}
    end
  rescue
    _ -> {:error, :diagnostic_write_failed}
  catch
    _, _ -> {:error, :diagnostic_write_failed}
  end

  def write_diagnostic(_, _, _, _), do: {:error, :diagnostic_write_failed}

  @doc "Reads only the fixed status diagnostic schema; never returns arbitrary file content."
  def read_diagnostic(root) when is_binary(root) do
    case read_diagnostic_result(root) do
      {:ok, diagnostic} -> {:ok, diagnostic}
      {:error, _reason} -> {:error, :diagnostic_unavailable}
    end
  rescue
    _ -> {:error, :diagnostic_unavailable}
  catch
    _, _ -> {:error, :diagnostic_unavailable}
  end

  def read_diagnostic(_), do: {:error, :diagnostic_unavailable}

  @doc "Reads a diagnostic marker and returns only a finite marker-state reason on failure."
  def read_diagnostic_result(root) when is_binary(root) do
    root = Path.expand(root)
    path = Path.join(root, @diagnostic_filename)

    case File.lstat(root) do
      {:ok, %{type: :directory}} -> read_diagnostic_file(path)
      {:error, :enoent} -> {:error, :root_missing}
      _ -> {:error, :marker_read_failed}
    end
  rescue
    _ -> {:error, :marker_read_failed}
  catch
    _, _ -> {:error, :marker_read_failed}
  end

  def read_diagnostic_result(_), do: {:error, :marker_read_failed}

  def diagnostic_path(root) when is_binary(root),
    do: Path.join(root, @diagnostic_filename)

  defp safe_status_directory(root) do
    case File.lstat(root) do
      {:ok, %{type: :directory}} -> :ok
      {:ok, _} -> {:error, :unsafe_status_directory}
      {:error, :enoent} -> {:error, :bootstrap_missing}
      {:error, _} -> {:error, :unsafe_status_directory}
    end
  end

  defp read_diagnostic_file(path) do
    case File.lstat(path) do
      {:error, :enoent} ->
        {:error, :marker_missing}

      {:ok, %{type: :regular, size: size}} when size in 1..@max_diagnostic_bytes ->
        case File.read(path) do
          {:ok, bytes} -> decode_diagnostic(bytes)
          {:error, _reason} -> {:error, :marker_read_failed}
        end

      {:ok, _} ->
        {:error, :marker_invalid}

      {:error, _reason} ->
        {:error, :marker_read_failed}
    end
  end

  defp decode_diagnostic(bytes) do
    with document when is_map(document) <- :json.decode(bytes),
         {:ok, diagnostic} <- StatusDiagnostic.validate(document) do
      {:ok, diagnostic}
    else
      _ -> {:error, :marker_invalid}
    end
  rescue
    _ -> {:error, :marker_invalid}
  catch
    _, _ -> {:error, :marker_invalid}
  end

  defp claim_once(source, root) do
    case File.lstat(source) do
      {:ok, %{type: :regular, size: size}} when size in 1..@max_bytes ->
        suffix = :crypto.strong_rand_bytes(12) |> Base.url_encode64(padding: false)
        claimed = Path.join(root, ".bootstrap-consumed-#{suffix}")

        case File.rename(source, claimed) do
          :ok -> {:ok, claimed}
          {:error, :enoent} -> {:error, :bootstrap_already_consumed}
          {:error, _} -> {:error, :unsafe_bootstrap_file}
        end

      {:ok, %{type: :regular}} ->
        _ = File.rm(source)
        {:error, :unsafe_bootstrap_file}

      {:ok, _} ->
        {:error, :unsafe_bootstrap_file}

      {:error, :enoent} ->
        {:error, :bootstrap_missing}

      {:error, _} ->
        {:error, :unsafe_bootstrap_file}
    end
  end

  defp read_and_remove(path) do
    try do
      case File.read(path) do
        {:ok, contents} when byte_size(contents) in 1..@max_bytes -> {:ok, contents}
        _ -> {:error, :invalid_bootstrap_file}
      end
    after
      _ = File.rm(path)
    end
  end

  defp write_private_new(path, bytes) do
    case File.open(path, [:write, :binary, :exclusive]) do
      {:ok, io} ->
        result =
          with :ok <- File.chmod(path, 0o600),
               :ok <- IO.binwrite(io, bytes) do
            :ok
          end

        close = File.close(io)
        if result == :ok and close == :ok, do: :ok, else: {:error, :bootstrap_write_failed}

      {:error, _reason} ->
        {:error, :bootstrap_write_failed}
    end
  end

  defp replace_diagnostic(path, bytes) do
    root = Path.dirname(path)
    temp = Path.join(root, ".diagnostic-#{System.unique_integer([:positive])}")

    existing_result =
      case File.lstat(path) do
        {:error, :enoent} -> :ok
        {:ok, %{type: :regular, size: size}} when size in 0..@max_diagnostic_bytes -> :ok
        _ -> {:error, :unsafe_diagnostic_file}
      end

    with :ok <- existing_result,
         :ok <- write_private_new(temp, bytes),
         :ok <- File.rename(temp, path) do
      :ok
    else
      _ ->
        _ = File.rm(temp)
        {:error, :diagnostic_write_failed}
    end
  end
end
