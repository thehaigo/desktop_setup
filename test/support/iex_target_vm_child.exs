defmodule DesktopSetup.Test.IexTargetVmChild do
  @moduledoc false

  @failure_categories [
    :invalid_arguments,
    :child_start_failed,
    :support_ebin_missing,
    :support_ebin_unavailable,
    :synthetic_app_load_failed,
    :synthetic_app_start_failed,
    :target_runtime_start_failed
  ]

  def run do
    case System.argv() do
      [root | _] -> run_target(root)
      _ -> fail(:invalid_arguments)
    end
  rescue
    _ -> fail(:child_start_failed)
  catch
    _, _ -> fail(:child_start_failed)
  end

  defp run_target(root) do
    app = :desktop_iex_reload_acceptance
    support_ebin = Path.join(root, "ebin")

    cond do
      not File.dir?(support_ebin) ->
        fail(:support_ebin_missing)

      not :code.add_patha(String.to_charlist(support_ebin)) ->
        fail(:support_ebin_unavailable)

      load_synthetic_target_app(app) != :ok ->
        fail(:synthetic_app_load_failed)

      match?({:error, _}, Application.ensure_all_started(app)) ->
        fail(:synthetic_app_start_failed)

      run_unlinked_target_worker(root) != :ok ->
        fail(:target_runtime_start_failed)

      true ->
        IO.puts("TARGET_RESULT=closed")
        0
    end
  end

  defp run_unlinked_target_worker(root) do
    parent = self()

    {pid, monitor} =
      spawn_monitor(fn ->
        send(parent, {:target_run_result, DesktopSetup.Devex.IexTargetRuntime.run(root)})
      end)

    receive do
      {:target_run_result, {:ok, %{status: "closed"}}} ->
        Process.demonitor(monitor, [:flush])
        :ok

      {:target_run_result, _failure} ->
        Process.demonitor(monitor, [:flush])
        {:error, :target_runtime_start_failed}

      {:DOWN, ^monitor, :process, ^pid, _reason} ->
        {:error, :target_runtime_start_failed}
    after
      15_000 ->
        Process.demonitor(monitor, [:flush])
        {:error, :target_runtime_start_failed}
    end
  end

  defp load_synthetic_target_app(app) do
    spec =
      {:application, app,
       [
         description: 'Synthetic target app for an isolated IEx protocol test',
         vsn: ~c"1.0.0",
         modules: [],
         registered: [],
         applications: [:kernel, :stdlib, :elixir]
       ]}

    case :application.load(spec) do
      :ok -> :ok
      {:error, {:already_loaded, ^app}} -> :ok
      _ -> {:error, :synthetic_app_load_failed}
    end
  end

  defp fail(category) when category in @failure_categories do
    IO.puts("TARGET_RESULT=#{category}")
    1
  end
end

System.halt(DesktopSetup.Test.IexTargetVmChild.run())
