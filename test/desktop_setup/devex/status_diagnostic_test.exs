defmodule DesktopSetup.Devex.StatusDiagnosticTest do
  use ExUnit.Case, async: true

  alias DesktopSetup.Devex.{StatusBootstrapStore, StatusDiagnostic}

  test "accepts only the finite stage, reason, source, and schema keys" do
    diagnostic = StatusDiagnostic.new(:tls_handshake, :handshake_failed, :target)

    assert {:ok, ^diagnostic} = StatusDiagnostic.validate(diagnostic)

    assert {:error, :invalid_status_diagnostic} =
             StatusDiagnostic.validate(Map.put(diagnostic, "detail", "raw error"))

    assert {:error, :invalid_status_diagnostic} =
             StatusDiagnostic.validate(%{diagnostic | "reason" => "arbitrary exception"})
  end

  test "adds only finite diagnostic observations" do
    diagnostic = StatusDiagnostic.new(:target_bootstrap, :entrypoint_not_observed, :host)

    assert {:ok, observed} = StatusDiagnostic.with_observation(diagnostic, :marker_read)
    assert observed["observation"] == "marker_read"
    assert {:ok, ^observed} = StatusDiagnostic.validate(observed)

    assert {:error, :invalid_status_diagnostic} =
             StatusDiagnostic.with_observation(diagnostic, :raw_error)

    assert {:error, :invalid_status_diagnostic} =
             StatusDiagnostic.validate(Map.put(diagnostic, "observation", "raw error"))
  end

  test "atomically stores and reads a bounded diagnostic without arbitrary detail" do
    root = temp_dir!()
    diagnostic = StatusDiagnostic.new(:vm_capture, :snapshot_unavailable, :target)

    assert :ok = StatusBootstrapStore.write_diagnostic(root, :vm_capture, :snapshot_unavailable)
    assert {:ok, ^diagnostic} = StatusBootstrapStore.read_diagnostic(root)
    assert {:ok, ^diagnostic} = StatusBootstrapStore.read_diagnostic_result(root)

    stat = File.lstat!(StatusBootstrapStore.diagnostic_path(root))
    assert stat.type == :regular
    assert Bitwise.band(stat.mode, 0o777) == 0o600

    assert File.stat!(StatusBootstrapStore.diagnostic_path(root)).size <=
             StatusDiagnostic.max_bytes()
  end

  test "classifies missing and malformed diagnostic markers without returning file contents" do
    root = temp_dir!()

    assert {:error, :marker_missing} = StatusBootstrapStore.read_diagnostic_result(root)
    assert {:error, :diagnostic_unavailable} = StatusBootstrapStore.read_diagnostic(root)

    path = StatusBootstrapStore.diagnostic_path(root)
    File.mkdir!(path)

    assert {:error, :marker_invalid} = StatusBootstrapStore.read_diagnostic_result(root)
    assert {:error, :diagnostic_unavailable} = StatusBootstrapStore.read_diagnostic(root)
  end

  test "refuses a symlinked diagnostic path without changing its external target" do
    root = temp_dir!()
    outside = Path.join(root, "outside.json")
    path = StatusBootstrapStore.diagnostic_path(root)
    sentinel = "preserve diagnostic sentinel"

    File.write!(outside, sentinel)
    File.ln_s!(outside, path)

    assert {:error, :diagnostic_write_failed} =
             StatusBootstrapStore.write_diagnostic(root, :vm_capture, :snapshot_unavailable)

    assert File.read!(outside) == sentinel
  end

  defp temp_dir! do
    path =
      Path.join(
        System.tmp_dir!(),
        "desktop-status-diagnostic-#{System.os_time(:microsecond)}-#{System.unique_integer([:positive])}"
      )

    File.mkdir_p!(path)
    ExUnit.Callbacks.on_exit(fn -> File.rm_rf!(path) end)
    path
  end
end
