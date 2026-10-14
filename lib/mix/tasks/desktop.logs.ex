defmodule Mix.Tasks.Desktop.Logs do
  @moduledoc "Reads bounded app-scoped logs; output is sanitized by default and raw output requires --raw."
  use Mix.Task

  alias DesktopSetup.Devex.{LogSanitizer, Logs, Observation}

  @requirements ["app.config"]
  @shortdoc "Read logs from an explicitly selected ElixirDesktop target."

  @impl Mix.Task
  def run(args) do
    result =
      case Logs.plan(args) do
        {:ok, %{plan_only: true} = plan} -> Logs.planned_result(plan)
        {:ok, plan} -> Logs.run(plan)
        {:error, message} -> Logs.error_result(message)
      end

    {raw_output, result} = Map.pop(result, "raw_output")
    if is_binary(raw_output), do: IO.binwrite(:stderr, raw_output)

    result
    |> attach_parsed_log_records()
    |> :json.encode()
    |> IO.iodata_to_binary()
    |> IO.puts()

    if result["exit_code"] != 0 do
      Mix.raise("desktop.logs #{result["status"]} (exit code #{result["exit_code"]}).")
    end

    :ok
  end

  defp attach_parsed_log_records(%{"log_records" => records} = result) when is_list(records) do
    attached = Observation.attach(result)

    trusted_records =
      records
      |> Enum.map(&LogSanitizer.sanitize_record/1)
      |> Enum.reject(&is_nil/1)

    attached
    |> Map.put("log_records", trusted_records)
    |> Map.update!("observation", &Map.put(&1, "log_records", trusted_records))
  end

  defp attach_parsed_log_records(result), do: Observation.attach(result)
end
