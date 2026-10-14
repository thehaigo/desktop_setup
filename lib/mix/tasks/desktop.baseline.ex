defmodule Mix.Tasks.Desktop.Baseline do
  @moduledoc "Runs a bounded iOS Simulator launch and LiveView event baseline."
  use Mix.Task

  alias DesktopSetup.Devex.{Baseline, Observation}

  @requirements ["app.config"]
  @shortdoc "Measure an explicit iOS Simulator app baseline."

  @impl Mix.Task
  def run(args) do
    result =
      case Baseline.plan(args) do
        {:ok, %{plan_only: true} = plan} -> Baseline.planned_result(plan)
        {:ok, plan} -> Baseline.run(plan)
        {:error, message} -> Baseline.error_result(message)
      end

    result =
      if is_map(result) and is_map(result["observation"]),
        do: result,
        else: Observation.attach(result)

    result
    |> :json.encode()
    |> IO.iodata_to_binary()
    |> IO.puts()

    if result["exit_code"] != 0 do
      Mix.raise("desktop.baseline #{result["status"]} (exit code #{result["exit_code"]}).")
    end

    :ok
  end
end
