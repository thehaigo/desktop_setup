defmodule Mix.Tasks.Desktop.Deploy do
  @moduledoc """
  Builds or uploads a mobile store artifact with an explicit local deploy.yml profile.
  Use --plan to inspect the selected action without invoking tools.
  """
  use Mix.Task

  @shortdoc "Build or upload a mobile store artifact."

  @impl Mix.Task
  def run(args) do
    case DesktopSetup.Devex.Deploy.execute(args, File.cwd!()) do
      {:ok, result} ->
        result |> :json.encode() |> IO.iodata_to_binary() |> IO.puts()

      {:error, message} ->
        Mix.raise(message)
    end
  end
end
