defmodule DesktopSetup.Devex.RuntimeStatusTest do
  use ExUnit.Case, async: false

  alias DesktopSetup.Devex.RuntimeStatus

  @target %{
    "os" => "ios",
    "device" => "C815636D-EC97-4443-8184-A35C80BAAF30",
    "app_id" => "com.example.desktopdevfixture"
  }
  @build_id String.duplicate("b", 64)

  setup do
    previous = Application.get_env(:desktop_setup, :desktop_devex_status)

    Application.put_env(:desktop_setup, :desktop_devex_status, %{
      app_id: @target["app_id"],
      target_arch: "ios-simulator-arm64",
      app_build_id: @build_id,
      runtime_profile: %{"database" => "sqlite", "nifs" => "exqlite"},
      status_module_allowlist: [RuntimeStatus]
    })

    on_exit(fn ->
      if is_nil(previous),
        do: Application.delete_env(:desktop_setup, :desktop_devex_status),
        else: Application.put_env(:desktop_setup, :desktop_devex_status, previous)
    end)

    :ok
  end

  test "captures actual VM identity and only the configured runtime status allowlist" do
    assert {:ok, snapshot} = RuntimeStatus.capture(:desktop_setup, @target)

    assert snapshot["runtime_identity"]["otp_release"] == System.otp_release()

    assert snapshot["runtime_identity"]["erts_version"] ==
             List.to_string(:erlang.system_info(:version))

    assert snapshot["runtime_identity"]["elixir_version"] == System.version()
    assert snapshot["target_build_id"] == @build_id
    assert snapshot["runtime_status"]["app_build_id"] == @build_id

    assert snapshot["runtime_status"]["app_version"] ==
             to_string(Application.spec(:desktop_setup, :vsn))

    assert snapshot["runtime_status"]["loaded_module_count"] in 1..length(:code.all_loaded())
    assert snapshot["allowed_modules"] == ["DesktopSetup.Devex.RuntimeStatus"]

    metrics = snapshot["vm_metrics"]
    assert metrics["memory_bytes"]["total"] >= 0
    assert metrics["memory_bytes"]["processes"] >= 0
    assert metrics["process_count"] <= metrics["process_limit"]
    assert metrics["schedulers"]["normal_online"] <= metrics["schedulers"]["normal_total"]
    assert metrics["capture_duration_us"] >= 0

    assert Map.keys(snapshot) |> Enum.sort() ==
             ~w(allowed_modules loaded_module_hashes runtime_identity runtime_status target target_build_id vm_metrics)

    assert Map.keys(metrics) |> Enum.sort() ==
             ~w(capture_duration_us memory_bytes process_count process_limit schedulers)

    assert Map.keys(metrics["memory_bytes"]) |> Enum.sort() == ~w(processes total)

    assert Map.keys(metrics["schedulers"]) |> Enum.sort() ==
             ~w(dirty_cpu_online dirty_cpu_total dirty_io_total normal_online normal_total)

    assert :ok = RuntimeStatus.validate_snapshot(snapshot, @target)

    encoded = snapshot |> :json.encode() |> IO.iodata_to_binary()
    refute encoded =~ "cookie"
    refute encoded =~ "environment"
    refute encoded =~ "process_names"
    refute encoded =~ "pids"
    refute encoded =~ "user_state"
  end

  test "VM metric schema rejects extra fields, unbounded values, and impossible scheduler counts" do
    assert {:ok, snapshot} = RuntimeStatus.capture(:desktop_setup, @target)
    metrics = snapshot["vm_metrics"]

    assert {:error, :invalid_vm_metrics} =
             RuntimeStatus.normalize_vm_metrics(Map.put(metrics, "cookie", "secret"))

    assert {:error, :invalid_vm_metrics} =
             RuntimeStatus.normalize_vm_metrics(
               put_in(metrics, ["memory_bytes", "processes"], -1)
             )

    assert {:error, :invalid_vm_metrics} =
             RuntimeStatus.normalize_vm_metrics(
               put_in(
                 metrics,
                 ["schedulers", "normal_online"],
                 metrics["schedulers"]["normal_total"] + 1
               )
             )
  end

  test "rejects mismatched target, malformed profile, and forbidden extra status fields" do
    assert {:ok, snapshot} = RuntimeStatus.capture(:desktop_setup, @target)
    other_target = Map.put(@target, "device", "different-device")

    assert {:error, :invalid_runtime_snapshot} =
             RuntimeStatus.validate_snapshot(snapshot, other_target)

    bad_status = put_in(snapshot, ["runtime_status", "processes"], [])

    assert {:error, :invalid_runtime_snapshot} =
             RuntimeStatus.validate_snapshot(bad_status, @target)

    config = Application.get_env(:desktop_setup, :desktop_devex_status)

    Application.put_env(
      :desktop_setup,
      :desktop_devex_status,
      put_in(config, [:runtime_profile, "database"], "unknown")
    )

    assert {:error, :invalid_dev_status_config} = RuntimeStatus.capture(:desktop_setup, @target)
  end
end
