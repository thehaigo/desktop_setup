defmodule DesktopSetup.Devex.Logs do
  @moduledoc "Plans and retrieves app-scoped logs from an explicitly selected target."

  alias DesktopSetup.Devex.{CommandRunner, LogSanitizer}

  @default_timeout_seconds 30
  @max_timeout_seconds 300
  @default_lines 1000
  @max_lines 100_000
  @default_max_bytes 1_048_576
  @max_bytes 1_048_576
  @device_id ~r/\A[A-Za-z0-9][A-Za-z0-9._:-]{0,127}\z/
  @process_name ~r/\A[A-Za-z0-9][A-Za-z0-9._-]{0,127}\z/
  @log_filter ~r/\A[A-Za-z0-9][A-Za-z0-9._:-]{0,127}\z/

  def plan(args, cwd \\ File.cwd!(), executable_lookup \\ &System.find_executable/1)

  def plan(args, cwd, executable_lookup)
      when is_list(args) and is_binary(cwd) and is_function(executable_lookup, 1) do
    {options, positional, invalid} =
      OptionParser.parse(args,
        strict: [
          os: :string,
          device: :string,
          pid: :integer,
          process: :string,
          subsystem: :string,
          category: :string,
          lines: :integer,
          max_bytes: :integer,
          timeout_seconds: :integer,
          raw: :boolean,
          plan: :boolean
        ]
      )

    with :ok <- validate_options(args, options, positional, invalid),
         {:ok, os} <- selected_os(options),
         {:ok, device} <- selected_device(options),
         {:ok, pid} <- selected_pid(os, options),
         {:ok, process} <- selected_process(os, options),
         {:ok, subsystem} <- log_filter(os, :subsystem, options),
         {:ok, category} <- log_filter(os, :category, options),
         {:ok, lines} <- line_count(options),
         {:ok, max_bytes} <- max_bytes(options),
         {:ok, timeout_seconds} <- timeout_seconds(options),
         raw <- Keyword.get(options, :raw, false),
         {:ok, executable, command_args, source} <-
           command(os, device, pid, process, subsystem, category, lines, cwd, executable_lookup) do
      {:ok,
       %{
         operation: :logs,
         os: os,
         device: device,
         pid: pid,
         lines: lines,
         max_bytes: max_bytes,
         timeout_seconds: timeout_seconds,
         plan_only: Keyword.get(options, :plan, false),
         raw: raw,
         source: source,
         command: %{executable: executable, args: command_args, cwd: Path.expand(cwd)},
         process: process,
         subsystem: subsystem,
         category: category
       }}
    end
  end

  def plan(_, _, _), do: {:error, "Expected --os ios|android and an explicit --device ID."}

  def planned_result(%{operation: :logs} = plan) do
    now = DateTime.utc_now() |> DateTime.to_iso8601()

    %{
      "schema_version" => 1,
      "operation" => "logs",
      "target" => %{"os" => Atom.to_string(plan.os), "device" => plan.device},
      "source" => plan.source,
      "output_mode" => output_mode(plan),
      "log_source_metadata" => LogSanitizer.source_metadata(plan),
      "log_records" => [],
      "sanitizer_summary" => empty_sanitizer_summary(),
      "started_at" => now,
      "finished_at" => now,
      "duration_ms" => 0,
      "status" => "planned",
      "exit_code" => 0,
      "command" => command_argv(plan.command),
      "output_limits" => output_limits(plan),
      "output_summary" => :null,
      "timeout_seconds" => plan.timeout_seconds,
      "log_ref" => :null,
      "artifact_ref" => :null
    }
  end

  def run(plan, runner \\ &CommandRunner.run_capture_bounded/4)

  def run(%{operation: :logs} = plan, runner) when is_function(runner, 4) do
    execute(plan, fn ->
      safe_run(fn -> runner.(plan.command, plan.timeout_seconds, plan.lines, plan.max_bytes) end)
    end)
  end

  # Keep the small injectable runner seam compatible with existing unit fixtures.
  def run(%{operation: :logs} = plan, runner) when is_function(runner, 2) do
    execute(plan, fn -> safe_run(fn -> runner.(plan.command, plan.timeout_seconds) end) end)
  end

  defp execute(plan, run_command) do
    started_at = DateTime.utc_now()
    started_mono = System.monotonic_time(:millisecond)

    {status, exit_code, error, output, summary} = outcome(run_command.())

    {status, exit_code, error, records, sanitizer_summary, raw_output} =
      sanitize_output(status, exit_code, error, output, summary, plan)

    result = %{
      "schema_version" => 1,
      "operation" => "logs",
      "target" => %{"os" => Atom.to_string(plan.os), "device" => plan.device},
      "source" => plan.source,
      "started_at" => DateTime.to_iso8601(started_at),
      "finished_at" => DateTime.utc_now() |> DateTime.to_iso8601(),
      "duration_ms" => max(System.monotonic_time(:millisecond) - started_mono, 0),
      "status" => status,
      "exit_code" => exit_code,
      "command" => command_argv(plan.command),
      "output_mode" => output_mode(plan),
      "log_source_metadata" => LogSanitizer.source_metadata(plan),
      "log_records" => records,
      "sanitizer_summary" => sanitizer_summary,
      "output_limits" => output_limits(plan),
      "output_summary" => summary || :null,
      "timeout_seconds" => plan.timeout_seconds,
      "log_ref" => :null,
      "artifact_ref" => :null,
      "error" => error || :null
    }

    if plan.raw and is_binary(raw_output),
      do: Map.put(result, "raw_output", raw_output),
      else: result
  end

  def error_result(message) when is_binary(message) do
    now = DateTime.utc_now() |> DateTime.to_iso8601()

    %{
      "schema_version" => 1,
      "operation" => "logs",
      "target" => :null,
      "source" => :null,
      "started_at" => now,
      "finished_at" => now,
      "duration_ms" => 0,
      "status" => "failed",
      "exit_code" => 2,
      "output_mode" => "sanitized",
      "log_source_metadata" => :null,
      "log_records" => [],
      "sanitizer_summary" => empty_sanitizer_summary(),
      "command" => :null,
      "output_limits" => :null,
      "output_summary" => :null,
      "timeout_seconds" => :null,
      "log_ref" => :null,
      "artifact_ref" => :null,
      "error" => message
    }
  end

  defp validate_options(args, options, positional, invalid) do
    cond do
      invalid != [] ->
        {:error,
         "Unsupported desktop.logs option. Use --os ios --device ID --process NAME or --os android --device ID --pid PID, with optional output caps, timeout, and --raw."}

      positional != [] ->
        {:error, "desktop.logs does not accept positional arguments."}

      Enum.any?(
        [
          "--os",
          "--device",
          "--pid",
          "--process",
          "--subsystem",
          "--category",
          "--lines",
          "--max-bytes",
          "--timeout-seconds",
          "--raw",
          "--plan"
        ],
        &duplicate_option?(args, &1)
      ) ->
        {:error, "Specify each desktop.logs option at most once."}

      is_nil(Keyword.get(options, :os)) ->
        {:error, "Choose a log target with --os ios or --os android."}

      is_nil(Keyword.get(options, :device)) ->
        {:error, "Select a device explicitly with --device ID."}

      true ->
        :ok
    end
  end

  defp duplicate_option?(args, option) do
    Enum.count(args, fn arg -> arg == option or String.starts_with?(arg, option <> "=") end) > 1
  end

  defp selected_os(options) do
    case Keyword.fetch!(options, :os) do
      "ios" -> {:ok, :ios}
      "android" -> {:ok, :android}
      _ -> {:error, "Unsupported OS. Choose ios or android."}
    end
  end

  defp selected_device(options) do
    device = Keyword.fetch!(options, :device)

    if Regex.match?(@device_id, device) do
      {:ok, device}
    else
      {:error, "--device must be a non-empty device ID without whitespace or shell punctuation."}
    end
  end

  defp selected_pid(:android, options) do
    case Keyword.get(options, :pid) do
      pid when is_integer(pid) and pid > 0 -> {:ok, pid}
      _ -> {:error, "Android logcat requires the selected app's positive process ID via --pid."}
    end
  end

  defp selected_pid(:ios, options) do
    if Keyword.has_key?(options, :pid) do
      {:error,
       "--pid is only supported for Android; iOS simulator logs are filtered by app process name."}
    else
      {:ok, nil}
    end
  end

  defp selected_process(:android, options) do
    if Keyword.has_key?(options, :process) do
      {:error, "--process is only supported for iOS; Android logs require --pid."}
    else
      {:ok, nil}
    end
  end

  defp selected_process(:ios, options) do
    case Keyword.get(options, :process) do
      process when is_binary(process) ->
        if Regex.match?(@process_name, process) do
          {:ok, process}
        else
          {:error,
           "--process must be a non-empty process name without whitespace or predicate punctuation."}
        end

      _ ->
        {:error, "iOS log retrieval requires the app process name explicitly via --process."}
    end
  end

  defp log_filter(os, key, options) do
    case Keyword.get(options, key) do
      nil ->
        {:ok, nil}

      _value when os != :ios ->
        {:error, "--subsystem and --category are only supported for iOS Simulator logs."}

      value ->
        if Regex.match?(@log_filter, value) do
          {:ok, value}
        else
          {:error,
           "--#{key} must be a non-empty log identifier without spaces or predicate punctuation."}
        end
    end
  end

  defp line_count(options) do
    lines = Keyword.get(options, :lines, @default_lines)

    if lines in 1..@max_lines do
      {:ok, lines}
    else
      {:error, "--lines must be between 1 and #{@max_lines}."}
    end
  end

  defp max_bytes(options) do
    bytes = Keyword.get(options, :max_bytes, @default_max_bytes)

    if bytes in 1..@max_bytes do
      {:ok, bytes}
    else
      {:error, "--max-bytes must be between 1 and #{@max_bytes}."}
    end
  end

  defp timeout_seconds(options) do
    seconds = Keyword.get(options, :timeout_seconds, @default_timeout_seconds)

    if seconds in 1..@max_timeout_seconds do
      {:ok, seconds}
    else
      {:error, "--timeout-seconds must be between 1 and #{@max_timeout_seconds}."}
    end
  end

  defp command(
         :android,
         device,
         pid,
         _process,
         _subsystem,
         _category,
         lines,
         _cwd,
         executable_lookup
       ) do
    with {:ok, executable} <- find_executable(executable_lookup, "adb") do
      args = [
        "-s",
        device,
        "logcat",
        "-d",
        "-v",
        "threadtime",
        "--pid=#{pid}",
        "-t",
        to_string(lines)
      ]

      {:ok, executable, args, "android.logcat"}
    end
  end

  defp command(
         :ios,
         device,
         _pid,
         process,
         subsystem,
         category,
         _lines,
         _cwd,
         executable_lookup
       ) do
    with {:ok, executable} <- find_executable(executable_lookup, "xcrun"),
         predicate = log_predicate(process, subsystem, category) do
      args = [
        "simctl",
        "spawn",
        device,
        "log",
        "show",
        "--last",
        "5m",
        "--style",
        "compact",
        "--info",
        "--debug",
        "--predicate",
        predicate
      ]

      {:ok, executable, args, "ios.simulator-unified-log"}
    end
  end

  defp log_predicate(process, subsystem, category) do
    [~s(process == "#{process}")]
    |> maybe_append_predicate("subsystem", subsystem)
    |> maybe_append_predicate("category", category)
    |> Enum.join(" AND ")
  end

  defp maybe_append_predicate(predicates, _field, nil), do: predicates

  defp maybe_append_predicate(predicates, field, value),
    do: predicates ++ [~s(#{field} == "#{value}")]

  defp find_executable(executable_lookup, name) do
    case executable_lookup.(name) do
      executable when is_binary(executable) -> {:ok, executable}
      _ -> {:error, "Required local command is unavailable: #{name}."}
    end
  end

  defp command_argv(%{executable: executable, args: args}), do: [executable | args]

  defp safe_run(run_command) do
    run_command.()
  rescue
    _ -> {:error, :runner_failed}
  catch
    _, _ -> {:error, :runner_failed}
  end

  defp outcome({:ok, 0}), do: {"succeeded", 0, nil, nil, nil}

  defp outcome({:ok, 0, output, summary}) when is_binary(output),
    do: {"succeeded", 0, nil, output, normalize_summary(summary)}

  defp outcome({:ok, exit_code, output, summary})
       when is_integer(exit_code) and is_binary(output),
       do: {"failed", exit_code, "log command failed", output, normalize_summary(summary)}

  defp outcome({:ok, 0, summary}),
    do: {"succeeded", 0, nil, nil, normalize_summary(summary)}

  defp outcome({:ok, exit_code}) when is_integer(exit_code),
    do: {"failed", exit_code, "log command failed", nil, nil}

  defp outcome({:ok, exit_code, summary}) when is_integer(exit_code),
    do: {"failed", exit_code, "log command failed", nil, normalize_summary(summary)}

  defp outcome({:error, :timeout}),
    do: {"timed_out", 124, "log command exceeded its timeout", nil, nil}

  defp outcome({:error, :timeout, output, summary}) when is_binary(output),
    do: {"timed_out", 124, "log command exceeded its timeout", output, normalize_summary(summary)}

  defp outcome({:error, :timeout, summary}),
    do: {"timed_out", 124, "log command exceeded its timeout", nil, normalize_summary(summary)}

  defp outcome({:error, :unsupported}),
    do: {"unsupported", 1, "command runner is unavailable", nil, nil}

  defp outcome({:error, _reason}),
    do: {"failed", 1, "log command could not be started", nil, nil}

  defp outcome(_), do: {"failed", 1, "command runner returned an invalid result", nil, nil}

  defp sanitize_output(status, exit_code, error, nil, _summary, _plan),
    do: {status, exit_code, error, [], empty_sanitizer_summary(), nil}

  defp sanitize_output(status, exit_code, error, output, summary, plan) when is_binary(output) do
    case LogSanitizer.sanitize(output, plan, summary || %{"truncated" => false}) do
      {:ok, records, sanitizer_summary} ->
        raw_output = if plan.raw, do: output
        {status, exit_code, error, records, sanitizer_summary, raw_output}

      {:error, _reason} ->
        {"failed", 1, "log output exceeded safe processing limits", [], empty_sanitizer_summary(),
         nil}
    end
  end

  defp normalize_summary(summary) when is_map(summary) do
    truncated = Map.get(summary, "truncated", Map.get(summary, :truncated, :missing))

    with output_bytes when is_integer(output_bytes) and output_bytes >= 0 <-
           summary["output_bytes"] || summary[:output_bytes],
         output_lines when is_integer(output_lines) and output_lines >= 0 <-
           summary["output_lines"] || summary[:output_lines],
         truncated when is_boolean(truncated) <- truncated do
      %{
        "output_bytes" => output_bytes,
        "output_lines" => output_lines,
        "truncated" => truncated
      }
    else
      _ -> nil
    end
  end

  defp normalize_summary(_), do: nil

  defp output_limits(plan) do
    %{"max_lines" => plan.lines, "max_bytes" => plan.max_bytes}
  end

  defp output_mode(%{raw: true}), do: "raw"
  defp output_mode(_), do: "sanitized"

  defp empty_sanitizer_summary do
    %{
      "accepted_records" => 0,
      "rejected_records" => 0,
      "oversized_lines" => 0,
      "omitted_records" => 0,
      "redacted_records" => 0,
      "incomplete_final_line_dropped" => 0,
      "source_kind_counts" => %{
        "native" => 0,
        "beam" => 0,
        "phoenix" => 0,
        "webview" => 0,
        "unknown" => 0
      }
    }
  end
end
