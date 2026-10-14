defmodule Mix.Tasks.Desktop.Dev do
  @moduledoc "Plans or runs a development-only status, reload, or IEx operation."
  use Mix.Task

  alias DesktopSetup.Devex.{DevControl, Observation}

  @requirements ["app.config"]
  @shortdoc "Control an explicitly selected development target."

  @impl Mix.Task
  def run(args) do
    if iex_operation?(args) do
      Mix.Task.run("desktop.dev.iex", remove_iex_operation(args))
    else
      run_control(args)
    end
  end

  defp run_control(args) do
    result =
      if Mix.env() == :dev do
        case DevControl.plan(args) do
          {:ok, %{plan_only: true} = plan} -> DevControl.planned_result(plan)
          {:ok, plan} -> DevControl.run(plan)
          {:error, message} -> DevControl.error_result(message)
        end
      else
        DevControl.error_result("Development control requires MIX_ENV=dev.")
      end

    result
    |> Observation.attach()
    |> :json.encode()
    |> IO.iodata_to_binary()
    |> IO.puts()

    if result["exit_code"] != 0 do
      Mix.raise("desktop.dev #{result["status"]} (exit code #{result["exit_code"]}).")
    end

    :ok
  end

  defp iex_operation?(args), do: has_iex_operation?(args)

  defp has_iex_operation?(["--operation", "iex" | _rest]), do: true
  defp has_iex_operation?(["--operation=iex" | _rest]), do: true
  defp has_iex_operation?([_arg | rest]), do: has_iex_operation?(rest)
  defp has_iex_operation?([]), do: false

  defp remove_iex_operation(["--operation", "iex" | rest]), do: remove_iex_operation(rest)
  defp remove_iex_operation(["--operation=iex" | rest]), do: remove_iex_operation(rest)
  defp remove_iex_operation([arg | rest]), do: [arg | remove_iex_operation(rest)]
  defp remove_iex_operation([]), do: []
end
