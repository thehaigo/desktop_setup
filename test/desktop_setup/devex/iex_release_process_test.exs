defmodule DesktopSetup.Devex.IexReleaseProcessTest do
  use ExUnit.Case, async: false

  alias DesktopSetup.Devex.{IexBootstrapStore, IexControl, IexDevBundle}

  @target %{
    "app_id" => "com.example.DesktopIexReloadAcceptance",
    "app_build_id" => String.duplicate("a", 64),
    "device" => "12345678-1234-1234-1234-123456789abc",
    "elixir_version" => System.version(),
    "erts_version" => List.to_string(:erlang.system_info(:version)),
    "otp_release" => System.otp_release(),
    "os" => "ios",
    "target_arch" => "ios-simulator-arm64"
  }

  test "host accepts on its own CLI process while a release-like target BEAM runs the real bootstrap path" do
    scratch = DesktopSetup.Test.TempDir.create!("desktop-iex-target-vm")
    target_root = Path.join([scratch, "target-home", "desktop_dev", "iex"])
    host_bundle = Path.join(scratch, "host-iex-bundle")
    port_key = {__MODULE__, :target_vm_port}
    target_result_key = {__MODULE__, :target_vm_result}
    output_owner = self()
    on_exit(fn -> File.rm_rf(scratch) end)

    {:ok, input} = Agent.start_link(fn -> ["6 * 7\n", "exit\n"] end)

    host = %{
      app: :desktop_iex_reload_acceptance,
      project_file: Path.join(scratch, "mix.exs"),
      config: %{
        app_id: @target["app_id"],
        app_build_id: @target["app_build_id"],
        target_arch: @target["target_arch"]
      }
    }

    args =
      [
        "--os",
        "ios",
        "--device",
        @target["device"],
        "--app-id",
        @target["app_id"],
        "--target-arch",
        @target["target_arch"],
        "--confirm-target-access",
        "--confirm-code-execution",
        "--confirm-app-restart"
      ]

    adapters = %{
      build_bundle: fn _path, target, app -> IexDevBundle.build(host_bundle, target, app) end,
      target_callbacks: fn _target ->
        {:ok,
         %{
           stage: fn host_bundle_path, bootstrap, target ->
             assert {:ok, host_bundle_info} = IexDevBundle.verify(host_bundle_path)
             assert host_bundle_info.manifest["target"] == target
             stage_target_bundle!(host_bundle_path, target_root)
             assert {:ok, target_bundle_info} = IexDevBundle.verify(target_root)
             assert target_bundle_info.manifest == host_bundle_info.manifest
             assert :ok = IexBootstrapStore.write(target_root, bootstrap, target)
             :ok
           end,
           launch: fn _target ->
             Process.put(port_key, start_target_vm(target_root))
             :ok
           end,
           cleanup: fn _target ->
             cleanup_result = await_target_vm(Process.get(port_key), 10_000)
             Process.put(target_result_key, cleanup_result)
             file_result = File.rm_rf(target_root)

             if cleanup_result == :ok and match?({:ok, _}, file_result),
               do: :ok,
               else: {:error, :target_fixture_cleanup_failed}
           end
         }}
      end,
      accept_target: fn listener, transport, timeout ->
        DesktopSetup.Devex.IexTLSHostListener.accept(listener, transport, min(timeout, 5_000))
      end,
      input_fun: fn ->
        Agent.get_and_update(input, fn
          [line | rest] -> {line, rest}
          [] -> {:eof, []}
        end)
      end,
      output_fun: fn event ->
        send(output_owner, {:release_process_iex_output, event})
        :ok
      end
    }

    try do
      assert {:ok, result} = IexControl.execute(args, host, adapters)

      assert result["status"] == "succeeded",
             "safe IEx result: status=#{inspect(result["status"])} " <>
               "error=#{inspect(result["error"])} error_code=#{inspect(result["error_code"])} " <>
               "cleanup=#{inspect(result["cleanup"])} " <>
               "plan=#{inspect(Map.take(result["plan"] || %{}, ["credentials", "host_listener", "target_access"]))} " <>
               "target_vm=#{inspect(Process.get(target_result_key))}"

      assert result["session"] == %{"evaluations" => 1, "status" => "closed"}

      assert result["cleanup"] == %{
               "credentials" => "complete",
               "host_listener" => "complete",
               "target_files" => "complete"
             }

      assert_receive {:release_process_iex_output, {:output, "42"}}
    after
      close_target_vm(Process.get(port_key))
      Agent.stop(input)
      File.rm_rf(target_root)
    end
  end

  defp stage_target_bundle!(host_bundle, target_root) do
    File.mkdir_p!(Path.dirname(target_root))
    File.mkdir!(target_root)
    File.chmod!(target_root, 0o700)
    File.cp!(Path.join(host_bundle, "manifest.json"), Path.join(target_root, "manifest.json"))
    File.cp_r!(Path.join(host_bundle, "ebin"), Path.join(target_root, "ebin"))
    File.chmod!(Path.join(target_root, "ebin"), 0o700)
  end

  defp start_target_vm(target_root) do
    executable = System.find_executable("elixir")

    if is_nil(executable), do: raise("Elixir executable is unavailable")

    runner = Path.expand("../../support/iex_target_vm_child.exs", __DIR__)

    build_path = Mix.Project.build_path()

    code_paths =
      [Path.join([build_path, "lib", "desktop_setup", "ebin"])] ++
        Path.wildcard(Path.join([build_path, "lib", "*", "ebin"]))

    args =
      Enum.flat_map(code_paths, &["-pa", &1]) ++ [runner, target_root]

    Port.open(
      {:spawn_executable, String.to_charlist(executable)},
      [
        :binary,
        :exit_status,
        :use_stdio,
        :stderr_to_stdout,
        {:args, Enum.map(args, &String.to_charlist/1)}
      ]
    )
  end

  defp await_target_vm(port, timeout_ms) when is_port(port) do
    deadline = System.monotonic_time(:millisecond) + timeout_ms
    do_await_target_vm(port, deadline)
  end

  defp await_target_vm(_, _), do: {:error, :target_vm_not_started}

  defp do_await_target_vm(port, deadline) do
    remaining = max(deadline - System.monotonic_time(:millisecond), 0)

    receive do
      {^port, {:data, data}} ->
        if marker = target_result_marker(data),
          do: Process.put({__MODULE__, :target_vm_marker}, marker)

        do_await_target_vm(port, deadline)

      {^port, {:exit_status, 0}} ->
        if Process.get({__MODULE__, :target_vm_marker}) == "closed",
          do: :ok,
          else: {:error, {:target_vm_exit, 0, Process.get({__MODULE__, :target_vm_marker})}}

      {^port, {:exit_status, status}} ->
        {:error, {:target_vm_exit, status, Process.get({__MODULE__, :target_vm_marker})}}

      {:EXIT, ^port, _reason} ->
        {:error, {:target_vm_exit, :closed, Process.get({__MODULE__, :target_vm_marker})}}
    after
      remaining -> {:error, :target_vm_timeout}
    end
  end

  defp target_result_marker(data) when is_binary(data) do
    with [_, marker] <- Regex.run(~r/TARGET_RESULT=([a-z0-9_]+)/, data),
         true <- marker in target_result_categories() do
      marker
    else
      _ -> nil
    end
  end

  defp target_result_marker(_), do: nil

  defp target_result_categories do
    ~w(closed invalid_arguments child_start_failed support_ebin_missing support_ebin_unavailable synthetic_app_load_failed synthetic_app_start_failed target_runtime_start_failed)
  end

  defp close_target_vm(port) when is_port(port) do
    if Port.info(port), do: Port.close(port), else: :ok
  rescue
    ArgumentError -> :ok
  end

  defp close_target_vm(_), do: :ok
end
