defmodule Mix.Tasks.Desktop.Run do
  @moduledoc "Installs and launches an explicit native artifact on one selected target."
  use Mix.Task

  alias DesktopSetup.Devex.{Observation, Run}

  @requirements ["app.config"]
  @shortdoc "Install and launch an ElixirDesktop artifact on a selected target."

  @impl Mix.Task
  def run(args) do
    result =
      case Run.plan(args) do
        {:ok, %{plan_only: true} = plan} -> Run.planned_result(plan)
        {:ok, plan} -> Run.run(plan)
        {:error, message} -> Run.error_result(message)
      end

    result
    |> Observation.attach()
    |> :json.encode()
    |> IO.iodata_to_binary()
    |> IO.puts()

    if result["exit_code"] != 0 do
      Mix.raise("desktop.run #{result["status"]} (exit code #{result["exit_code"]}).")
    end

    :ok
  end
end
