defmodule DesktopSetup.Devex.StatusTargetRuntimeTest do
  use ExUnit.Case, async: true

  alias DesktopSetup.Devex.{
    RuntimeStatus,
    StatusBootstrapStore,
    StatusDevBundle,
    StatusTargetRuntime
  }

  @now ~U[2026-10-06 12:00:00Z]
  @target %{
    "os" => "ios",
    "device" => "C815636D-EC97-4443-8184-A35C80BAAF30",
    "app_id" => "com.example.desktopdevfixture"
  }

  test "records bundle verification failure using only the fixed diagnostic schema" do
    root = temp_dir!()

    assert {:error, :status_exchange_failed} =
             StatusTargetRuntime.run(root, ~U[2026-10-06 12:00:00Z])

    assert {:ok,
            %{
              "stage" => "target_bootstrap",
              "reason" => "bundle_invalid",
              "source" => "target"
            }} = StatusBootstrapStore.read_diagnostic(root)

    refute File.exists?(StatusBootstrapStore.bootstrap_path(root))
  end

  test "distinguishes a verified entrypoint with an unconsumed bootstrap" do
    scratch = temp_dir!()
    root = Path.join(scratch, "status")

    assert {:ok, _bundle} = StatusDevBundle.build(root, bundle_attrs())

    assert {:error, :status_exchange_failed} = StatusTargetRuntime.run(root, @now)

    assert {:ok,
            %{
              "stage" => "bootstrap_consumption",
              "reason" => "missing",
              "source" => "target"
            }} = StatusBootstrapStore.read_diagnostic(root)

    refute File.exists?(StatusBootstrapStore.bootstrap_path(root))
  end

  test "returns the fixed startup failure when the entrypoint marker cannot be written" do
    scratch = temp_dir!()
    root = Path.join(scratch, "status")
    File.mkdir_p!(root)
    File.mkdir!(StatusBootstrapStore.diagnostic_path(root))

    assert {:error,
            %{
              "stage" => "target_bootstrap",
              "reason" => "diagnostic_write_failed",
              "source" => "target",
              "observation" => "write_failed"
            }} = StatusTargetRuntime.run(root, @now)

    refute File.exists?(StatusBootstrapStore.bootstrap_path(root))
    assert File.dir?(StatusBootstrapStore.diagnostic_path(root))
  end

  test "resolves the same app-private status root from HOME and validates the native override" do
    home = Path.join(temp_dir!(), "Library Container With Spaces")
    expected = Path.join(home, "desktop_dev/status") |> Path.expand()

    assert {:ok, ^expected} = StatusTargetRuntime.resolve_status_root(home, nil)
    assert {:ok, ^expected} = StatusTargetRuntime.resolve_status_root(home, expected)
    assert :error = StatusTargetRuntime.resolve_status_root(home, Path.join(home, "elsewhere"))
    assert :error = StatusTargetRuntime.resolve_status_root(nil, nil)
  end

  defp bundle_attrs do
    %{
      target: @target,
      target_arch: "ios-simulator-arm64",
      app: :desktop_setup,
      app_version: "0.2.0",
      app_build_id: String.duplicate("b", 64),
      runtime_profile: %{"database" => "none", "nifs" => "none"},
      status_module_allowlist: [RuntimeStatus]
    }
  end

  defp temp_dir! do
    path =
      Path.join(
        System.tmp_dir!(),
        "desktop-status-target-runtime-#{System.os_time(:microsecond)}-#{System.unique_integer([:positive])}"
      )

    File.mkdir_p!(path)
    ExUnit.Callbacks.on_exit(fn -> File.rm_rf!(path) end)
    path
  end
end
