defmodule DesktopSetup.Devex.StatusTargetRuntime do
  @moduledoc """
  Fixed status-only BEAM startup entrypoint for an external dev bundle.

  Native launchers call only `run/0` when the private status bootstrap exists.
  It verifies the target-specific bundle, consumes and deletes the bootstrap,
  captures an allowlisted live-VM snapshot, then uses `fetch_live_tls/6`. It
  stores only a fixed stage/reason diagnostic and never logs status values.
  """

  alias DesktopSetup.Devex.{StatusBootstrapStore, StatusClient, StatusDevBundle, StatusDiagnostic}

  @status_root_name "desktop_dev/status"

  @doc "Fixed native launcher entrypoint; failures are deliberately non-verbal."
  def run do
    case status_root() do
      {:ok, root} ->
        case run(root) do
          {:ok, _safe_status} -> :ok
          {:error, _reason} -> :error
        end

      :error ->
        :error
    end
  end

  @doc false
  def run(root, now \\ DateTime.utc_now())

  def run(root, %DateTime{} = now) when is_binary(root) do
    case diagnostic(root, :target_bootstrap, :entrypoint_started) do
      :ok ->
        case run_status(root, now) do
          {:ok, status} ->
            _ = diagnostic(root, :response_validation, :complete)
            {:ok, status}

          {:error, :diagnostic_written} ->
            {:error, :status_exchange_failed}

          {:error, stage, reason} ->
            _ = diagnostic(root, stage, reason)
            {:error, :status_exchange_failed}
        end

      {:error, :diagnostic_write_failed} ->
        {:error, diagnostic_write_failed()}
    end
  rescue
    _ ->
      _ = diagnostic(root, :target_bootstrap, :bundle_invalid)
      {:error, :status_exchange_failed}
  catch
    _, _ ->
      _ = diagnostic(root, :target_bootstrap, :bundle_invalid)
      {:error, :status_exchange_failed}
  end

  def run(_, _), do: {:error, :status_exchange_failed}

  @doc false
  def resolve_status_root(home, configured_root) do
    case {home, configured_root} do
      {home, root} when is_binary(home) and home != "" and is_binary(root) and root != "" ->
        expected = Path.expand(Path.join(home, @status_root_name))
        if Path.expand(root) == expected, do: {:ok, expected}, else: :error

      {home, _root} when is_binary(home) and home != "" ->
        {:ok, Path.expand(Path.join(home, @status_root_name))}

      _ ->
        :error
    end
  end

  defp run_status(root, now) do
    with {:ok, bundle} <- verify_bundle(root),
         target <- bundle.manifest["target"],
         {:ok, bootstrap} <- consume_bootstrap(root, target, now),
         {:ok, app} <- resolve_app(bundle.manifest["app"]),
         :ok <- diagnostic(root, :vm_capture, :started),
         result <-
           StatusClient.fetch_live_tls(
             bootstrap,
             target,
             app,
             runtime_config(bundle.manifest),
             now,
             &diagnostic(root, &1, &2)
           ) do
      case result do
        {:ok, status} -> {:ok, status}
        {:error, _reason} -> {:error, :diagnostic_written}
      end
    else
      {:error, stage, reason} -> {:error, stage, reason}
      {:error, :diagnostic_write_failed} -> {:error, :vm_capture, :snapshot_unavailable}
    end
  end

  defp verify_bundle(root) do
    case StatusDevBundle.verify(root) do
      {:ok, bundle} ->
        _ = diagnostic(root, :target_bootstrap, :bundle_verified)
        {:ok, bundle}

      _ ->
        {:error, :target_bootstrap, :bundle_invalid}
    end
  end

  defp consume_bootstrap(root, target, now) do
    _ = diagnostic(root, :bootstrap_consumption, :started)

    case StatusBootstrapStore.consume(root, target, now) do
      {:ok, bootstrap} ->
        _ = diagnostic(root, :bootstrap_consumption, :consumed)
        {:ok, bootstrap}

      {:error, :bootstrap_missing} ->
        {:error, :bootstrap_consumption, :missing}

      _ ->
        {:error, :bootstrap_consumption, :invalid}
    end
  end

  defp resolve_app(name) do
    case existing_app(name) do
      {:ok, app} -> {:ok, app}
      _ -> {:error, :target_bootstrap, :app_unavailable}
    end
  end

  defp diagnostic(root, stage, reason),
    do: StatusBootstrapStore.write_diagnostic(root, stage, reason, :target)

  defp diagnostic_write_failed do
    diagnostic = StatusDiagnostic.new(:target_bootstrap, :diagnostic_write_failed, :target)

    case StatusDiagnostic.with_observation(diagnostic, :write_failed) do
      {:ok, observed} -> observed
      _ -> diagnostic
    end
  end

  defp status_root do
    resolve_status_root(
      System.get_env("HOME"),
      System.get_env("ELIXIRDESKTOP_DEV_STATUS_ROOT")
    )
  end

  defp existing_app(name) when is_binary(name) do
    app = String.to_existing_atom(name)

    case Application.spec(app, :vsn) do
      nil -> {:error, :app_unavailable}
      _version -> {:ok, app}
    end
  rescue
    _ -> {:error, :app_unavailable}
  end

  defp existing_app(_), do: {:error, :app_unavailable}

  defp runtime_config(manifest) do
    %{
      app_id: manifest["target"]["app_id"],
      target_arch: manifest["target_arch"],
      app_build_id: manifest["app_build_id"],
      runtime_profile: manifest["runtime_profile"],
      status_module_allowlist: manifest["status_module_allowlist"]
    }
  end
end
