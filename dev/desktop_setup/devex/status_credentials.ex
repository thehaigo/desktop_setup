defmodule DesktopSetup.Devex.StatusCredentials do
  @moduledoc """
  Creates short-lived, local credentials for one explicitly confirmed status session.

  The private key lives in a mode-0700 temporary directory and is removed after
  the one-request listener closes. The returned struct intentionally omits key
  material from Inspect output.
  """

  alias DesktopSetup.Devex.CommandRunner

  @compile {:no_warn_undefined, :public_key}

  @directory_prefix "elixir-desktop-status-"
  @timeout_seconds 20
  @capture_bytes 8_192

  defmodule Session do
    @derive {Inspect, only: [:certificate_sha256, :directory]}
    defstruct [:certificate_der, :certificate_sha256, :capability, :ssl_options, :directory]
  end

  @doc "Generate a P-256 loopback TLS certificate and a one-time 256-bit capability."
  def generate(opts \\ [])

  def generate(opts) when is_list(opts) do
    tmp_root = Path.expand(System.tmp_dir!())
    runner = Keyword.get(opts, :runner, &run_openssl/3)
    keys = Keyword.keys(opts)

    with true <- safe_tmp_root?(tmp_root),
         true <- length(keys) == length(Enum.uniq(keys)),
         true <- Enum.all?(keys, &(&1 == :runner)),
         true <- is_function(runner, 3),
         :ok <- ensure_public_key_started(),
         {:ok, directory} <- create_private_directory(tmp_root),
         {:ok, credential} <- generate_in_directory(directory, runner) do
      {:ok, credential}
    else
      _ ->
        {:error, :status_credentials_unavailable}
    end
  rescue
    _ -> {:error, :status_credentials_unavailable}
  catch
    _, _ -> {:error, :status_credentials_unavailable}
  end

  def generate(_), do: {:error, :status_credentials_unavailable}

  @doc "Remove a directory created by `generate/1`; never follows a replaced symlink."
  def cleanup(%Session{directory: directory}) when is_binary(directory) do
    root = Path.expand(System.tmp_dir!())
    path = Path.expand(directory)
    name = Path.basename(path)

    if Path.dirname(path) == root and
         Regex.match?(~r/\Aelixir-desktop-status-[0-9A-F]{32}\z/, name) do
      case File.lstat(path) do
        {:ok, %{type: :directory}} ->
          case File.rm_rf(path) do
            {:ok, _removed_paths} -> :ok
            {:error, _reason, _failed_path} -> {:error, :status_credentials_cleanup_failed}
          end

        {:error, :enoent} ->
          :ok

        _ ->
          {:error, :status_credentials_cleanup_failed}
      end
    else
      {:error, :status_credentials_cleanup_failed}
    end
  rescue
    _ -> {:error, :status_credentials_cleanup_failed}
  end

  def cleanup(_), do: {:error, :status_credentials_cleanup_failed}

  defp generate_in_directory(directory, runner) do
    certfile = Path.join(directory, "server-cert.pem")
    keyfile = Path.join(directory, "server-key.pem")

    key_args = ["ecparam", "-genkey", "-name", "prime256v1", "-noout", "-out", keyfile]

    certificate_args = [
      "req",
      "-x509",
      "-new",
      "-key",
      keyfile,
      "-days",
      "1",
      "-subj",
      "/CN=127.0.0.1",
      "-addext",
      "subjectAltName=IP:127.0.0.1",
      "-out",
      certfile
    ]

    with :ok <- runner.("openssl", key_args, directory),
         :ok <- File.chmod(keyfile, 0o600),
         :ok <- runner.("openssl", certificate_args, directory),
         :ok <- File.chmod(certfile, 0o600),
         {:ok, certificate_der} <- read_certificate_der(certfile),
         :ok <- validate_private_key(keyfile),
         {:ok, capability} <- new_capability() do
      {:ok,
       %Session{
         certificate_der: certificate_der,
         certificate_sha256: sha256(certificate_der),
         capability: capability,
         ssl_options: [
           certfile: String.to_charlist(certfile),
           keyfile: String.to_charlist(keyfile)
         ],
         directory: directory
       }}
    else
      _ ->
        _ = File.rm_rf(directory)
        {:error, :status_credentials_unavailable}
    end
  end

  defp create_private_directory(root) do
    suffix = :crypto.strong_rand_bytes(16) |> Base.encode16(case: :upper)
    path = Path.join(root, @directory_prefix <> suffix)

    case File.mkdir(path) do
      :ok ->
        case File.chmod(path, 0o700) do
          :ok ->
            {:ok, path}

          _ ->
            _ = File.rmdir(path)
            {:error, :status_credentials_unavailable}
        end

      _ ->
        {:error, :status_credentials_unavailable}
    end
  end

  defp read_certificate_der(path) do
    with {:ok, pem} <- File.read(path),
         [{:Certificate, der, :not_encrypted}] <- :public_key.pem_decode(pem),
         true <- is_binary(der) and byte_size(der) in 1..65_536 do
      {:ok, der}
    else
      _ -> {:error, :invalid_status_certificate}
    end
  rescue
    _ -> {:error, :invalid_status_certificate}
  end

  defp validate_private_key(path) do
    with {:ok, pem} <- File.read(path),
         [{:ECPrivateKey, _der, :not_encrypted}] <- :public_key.pem_decode(pem) do
      :ok
    else
      _ -> {:error, :invalid_status_private_key}
    end
  rescue
    _ -> {:error, :invalid_status_private_key}
  end

  defp new_capability do
    case :crypto.strong_rand_bytes(32) |> Base.url_encode64(padding: false) do
      value when is_binary(value) and byte_size(value) == 43 -> {:ok, value}
      _ -> {:error, :status_capability_unavailable}
    end
  rescue
    _ -> {:error, :status_capability_unavailable}
  end

  defp safe_tmp_root?(root) do
    case File.lstat(root) do
      {:ok, %{type: :directory}} -> true
      _ -> false
    end
  end

  defp ensure_public_key_started do
    case Application.ensure_all_started(:public_key) do
      {:ok, _started_apps} -> :ok
      {:error, _reason} -> {:error, :status_credentials_unavailable}
    end
  end

  defp run_openssl(executable, args, cwd) do
    with path when is_binary(path) <- System.find_executable(executable),
         command <- %{executable: path, args: args, cwd: cwd},
         {:ok, 0, _output, _summary} <-
           CommandRunner.run_capture_bounded(command, @timeout_seconds, 32, @capture_bytes) do
      :ok
    else
      _ -> {:error, :status_certificate_generation_failed}
    end
  rescue
    _ -> {:error, :status_certificate_generation_failed}
  end

  defp sha256(bytes), do: :crypto.hash(:sha256, bytes) |> Base.encode16(case: :lower)
end
