defmodule Mix.Tasks.Desktop.Dev.Iex do
  @moduledoc "Runs one explicitly confirmed target-side IEx session."
  use Mix.Task

  alias DesktopSetup.Devex.{IexControl, Observation}

  @requirements ["app.config"]
  @shortdoc "Open a short, target-bound IEx session in a Debug app"

  @impl Mix.Task
  def run(args) do
    result =
      if Mix.env() == :dev do
        {:ok, result} = IexControl.execute(args)
        result
      else
        %{
          "schema_version" => 1,
          "operation" => "dev.iex",
          "status" => "blocked",
          "exit_code" => 2,
          "target" => :null,
          "error" => "Target IEx requires MIX_ENV=dev."
        }
      end

    result
    |> Observation.attach()
    |> :json.encode()
    |> IO.iodata_to_binary()
    |> IO.puts()

    if result["exit_code"] != 0 do
      Mix.raise("desktop.dev.iex #{result["status"]} (exit code #{result["exit_code"]}).")
    end

    :ok
  end
end
