defmodule Mix.Tasks.Desktop.Baseline.Compare do
  @moduledoc "Runs a fixed, interleaved iOS Simulator A/B baseline comparison."
  use Mix.Task

  alias DesktopSetup.Devex.{BaselineComparison, Observation}

  @requirements ["app.config"]
  @shortdoc "Compare two iOS app artifacts with interleaved cold-launch and idle-RSS trials."

  @impl Mix.Task
  def run(args) do
    result =
      case BaselineComparison.plan(args) do
        {:ok, %{plan_only: true} = plan} -> BaselineComparison.planned_result(plan)
        {:ok, plan} -> BaselineComparison.run(plan)
        {:error, message} -> BaselineComparison.error_result(message)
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
      Mix.raise(
        "desktop.baseline.compare #{result["status"]} (exit code #{result["exit_code"]})."
      )
    end

    :ok
  end
end
