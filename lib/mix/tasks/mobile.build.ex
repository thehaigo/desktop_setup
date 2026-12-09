defmodule Mix.Tasks.Mobile.Build do
  @moduledoc "Builds the elixir-mobile release bundle for the selected platform."
  use Mix.Task

  alias MobileSetup.Devex.{Build, Observation}

  @requirements ["app.config"]
  @shortdoc "Build an elixir-mobile release bundle."

  @impl Mix.Task
  def run(args) do
    result =
      case Build.plan(args) do
        {:ok, %{plan_only: true} = plan} -> Build.planned_result(plan)
        {:ok, plan} -> Build.run(plan)
        {:error, message} -> Build.error_result(message)
      end

    result
    |> Observation.attach()
    |> :json.encode()
    |> IO.iodata_to_binary()
    |> IO.puts()

    if result["exit_code"] != 0 do
      Mix.raise("mobile.build #{result["status"]} (exit code #{result["exit_code"]}).")
    end

    :ok
  end
end
