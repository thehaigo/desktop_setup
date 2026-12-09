defmodule DesktopSetup.Devex.CommandRunner do
  @moduledoc false

  @pid_file_prefix "desktop-setup-build"
  @timeout_grace_ms 2_000
  @pid_file_wait_ms 250

  @runner_script """
  set -m
  pid_file="$1"
  shift
  "$@" &
  child_pid=$!
  printf '%s\\n' "$child_pid" > "$pid_file"
  wait "$child_pid" 2>/dev/null
  exit $?
  """

  def run(%{executable: executable, args: args, cwd: cwd}, timeout_seconds)
      when is_binary(executable) and is_list(args) and is_binary(cwd) and
             is_integer(timeout_seconds) and timeout_seconds > 0 do
    case run_internal(executable, args, cwd, timeout_seconds, :stream) do
      {:ok, status, _output} -> {:ok, status}
      other -> other
    end
  end

  def run(_, _), do: {:error, :unsupported}

  def run_quiet(%{executable: executable, args: args, cwd: cwd}, timeout_seconds)
      when is_binary(executable) and is_list(args) and is_binary(cwd) and
             is_integer(timeout_seconds) and timeout_seconds > 0 do
    run_internal(executable, args, cwd, timeout_seconds, :quiet)
  end

  def run_quiet(_, _), do: {:error, :unsupported}

  def run_capture(%{executable: executable, args: args, cwd: cwd}, timeout_seconds)
      when is_binary(executable) and is_list(args) and is_binary(cwd) and
             is_integer(timeout_seconds) and timeout_seconds > 0 do
    run_internal(executable, args, cwd, timeout_seconds, :capture)
  end

  def run_capture(_, _), do: {:error, :unsupported}

  def run_capture_bounded(
        %{executable: executable, args: args, cwd: cwd},
        timeout_seconds,
        max_lines,
        max_bytes
      )
      when is_binary(executable) and is_list(args) and is_binary(cwd) and
             is_integer(timeout_seconds) and timeout_seconds > 0 and is_integer(max_lines) and
             max_lines > 0 and is_integer(max_bytes) and max_bytes > 0 do
    case run_internal(
           executable,
           args,
           cwd,
           timeout_seconds,
           {:bounded_capture, %{max_lines: max_lines, max_bytes: max_bytes}}
         ) do
      {:ok, status, {:bounded_capture, stats, truncated?}} ->
        {:ok, status, stats.captured, bounded_summary(stats, truncated?)}

      {:error, :timeout, {:bounded_capture, stats, truncated?}} ->
        {:error, :timeout, stats.captured, bounded_summary(stats, truncated?)}

      other ->
        other
    end
  end

  def run_capture_bounded(_, _, _, _), do: {:error, :unsupported}

  def run_bounded(
        %{executable: executable, args: args, cwd: cwd},
        timeout_seconds,
        max_lines,
        max_bytes
      )
      when is_binary(executable) and is_list(args) and is_binary(cwd) and
             is_integer(timeout_seconds) and timeout_seconds > 0 and is_integer(max_lines) and
             max_lines > 0 and is_integer(max_bytes) and max_bytes > 0 do
    case run_internal(
           executable,
           args,
           cwd,
           timeout_seconds,
           {:bounded, %{max_lines: max_lines, max_bytes: max_bytes}}
         ) do
      {:ok, status, {:bounded, summary}} -> {:ok, status, summary}
      {:error, :timeout, {:bounded, summary}} -> {:error, :timeout, summary}
      other -> other
    end
  end

  def run_bounded(_, _, _, _), do: {:error, :unsupported}

  defp run_internal(executable, args, cwd, timeout_seconds, output_mode) do
    with {:ok, pid_file} <- reserve_pid_file() do
      try do
        port =
          Port.open({:spawn_executable, String.to_charlist("/bin/bash")}, [
            :binary,
            :exit_status,
            :use_stdio,
            :stderr_to_stdout,
            args:
              Enum.map(
                ["-c", @runner_script, "desktop_setup_runner", pid_file, executable | args],
                &String.to_charlist/1
              ),
            cd: String.to_charlist(cwd)
          ])

        await(
          port,
          System.monotonic_time(:millisecond) + timeout_seconds * 1_000,
          pid_file,
          output_mode,
          initial_output(output_mode)
        )
      rescue
        _ -> {:error, :spawn_failed}
      after
        File.rm(pid_file)
      end
    end
  end

  defp await(port, deadline, pid_file, output_mode, captured_output) do
    remaining = max(deadline - System.monotonic_time(:millisecond), 0)

    receive do
      {^port, {:data, output}} ->
        case handle_output(output, output_mode, captured_output) do
          {:continue, next_output} ->
            await(port, deadline, pid_file, output_mode, next_output)

          {:limit, summary} ->
            stop_process_group(port, pid_file, :discard)

            case output_mode do
              {:bounded_capture, _limits} ->
                {:ok, 0, {:bounded_capture, summary, true}}

              _ ->
                {:ok, 0, {:bounded, bounded_summary(summary, true)}}
            end
        end

      {^port, {:exit_status, status}} ->
        case output_mode do
          {:bounded, _limits} ->
            {:ok, status, {:bounded, bounded_summary(captured_output, false)}}

          {:bounded_capture, _limits} ->
            {:ok, status, {:bounded_capture, captured_output, false}}

          _ ->
            {:ok, status, captured_output}
        end

      {^port, :closed} ->
        {:error, :spawn_failed}
    after
      remaining ->
        stop_process_group(port, pid_file, output_mode)

        case output_mode do
          {:bounded, _limits} ->
            {:error, :timeout, {:bounded, bounded_summary(captured_output, true)}}

          {:bounded_capture, _limits} ->
            {:error, :timeout, {:bounded_capture, captured_output, true}}

          _ ->
            {:error, :timeout}
        end
    end
  end

  defp initial_output({:bounded, _limits}),
    do: %{output_bytes: 0, output_lines: 0, output_newlines: 0, trailing_bytes: 0}

  defp initial_output({:bounded_capture, _limits}),
    do: %{output_bytes: 0, output_lines: 0, output_newlines: 0, trailing_bytes: 0, captured: <<>>}

  defp initial_output(_output_mode), do: <<>>

  defp handle_output(output, :stream, captured_output) do
    write_output(output)
    {:continue, captured_output}
  end

  defp handle_output(_output, :quiet, captured_output), do: {:continue, captured_output}

  defp handle_output(output, :capture, captured_output),
    do: {:continue, captured_output <> output}

  defp handle_output(output, {:bounded, limits}, stats) do
    {bounded_output, next_stats, hit_limit?} = bound_output(output, stats, limits)
    if bounded_output != <<>>, do: write_output(bounded_output)

    if hit_limit?,
      do: {:limit, next_stats},
      else: {:continue, next_stats}
  end

  defp handle_output(output, {:bounded_capture, limits}, stats) do
    previous_capture = stats.captured

    {bounded_output, next_stats, hit_limit?} =
      bound_output(output, Map.delete(stats, :captured), limits)

    next_stats = Map.put(next_stats, :captured, previous_capture <> bounded_output)

    if hit_limit?, do: {:limit, next_stats}, else: {:continue, next_stats}
  end

  defp bound_output(output, stats, limits) do
    bytes_left = max(limits.max_bytes - stats.output_bytes, 0)
    byte_limited = byte_size(output) > bytes_left
    byte_bounded = binary_part(output, 0, min(byte_size(output), bytes_left))
    lines_left = max(limits.max_lines - stats.output_newlines, 0)
    {line_bounded, line_limited} = take_lines(byte_bounded, lines_left)

    newlines = count_newlines(line_bounded)
    output_bytes = stats.output_bytes + byte_size(line_bounded)
    output_newlines = stats.output_newlines + newlines
    trailing_bytes = trailing_bytes(line_bounded, stats.trailing_bytes)

    next_stats = %{
      output_bytes: output_bytes,
      output_newlines: output_newlines,
      output_lines: output_newlines + if(trailing_bytes > 0, do: 1, else: 0),
      trailing_bytes: trailing_bytes
    }

    hit_limit? =
      byte_limited or line_limited or output_bytes >= limits.max_bytes or
        output_newlines >= limits.max_lines

    {line_bounded, next_stats, hit_limit?}
  end

  defp take_lines(_output, remaining) when remaining <= 0, do: {<<>>, true}

  defp take_lines(output, remaining) do
    case nth_newline_offset(output, remaining) do
      nil -> {output, false}
      offset -> {binary_part(output, 0, offset + 1), true}
    end
  end

  defp nth_newline_offset(output, ordinal), do: nth_newline_offset(output, ordinal, 0)

  defp nth_newline_offset(output, ordinal, offset) do
    case :binary.match(output, "\n") do
      {index, 1} when ordinal == 1 ->
        offset + index

      {index, 1} ->
        nth_newline_offset(
          binary_part(output, index + 1, byte_size(output) - index - 1),
          ordinal - 1,
          offset + index + 1
        )

      :nomatch ->
        nil
    end
  end

  defp count_newlines(binary) do
    binary |> :binary.matches("\n") |> length()
  end

  defp trailing_bytes(binary, previous) do
    case :binary.matches(binary, "\n") do
      [] ->
        previous + byte_size(binary)

      matches ->
        {index, 1} = List.last(matches)
        byte_size(binary) - index - 1
    end
  end

  defp bounded_summary(stats, truncated?) do
    %{
      "output_bytes" => stats.output_bytes,
      "output_lines" => stats.output_lines,
      "truncated" => truncated?
    }
  end

  defp stop_process_group(port, pid_file, output_mode) do
    drain_mode = if output_mode == :stream, do: :stream, else: :discard

    case wait_for_pid(pid_file, @pid_file_wait_ms) do
      {:ok, pid} ->
        signal_process_group(pid, "TERM")

        if await_exit(port, @timeout_grace_ms, drain_mode) == :running do
          signal_process_group(pid, "KILL")

          if await_exit(port, @timeout_grace_ms, drain_mode) == :running do
            close_port(port)
          end
        end

      :error ->
        case Port.info(port, :os_pid) do
          {:os_pid, pid} -> signal_process(pid, "TERM")
          _ -> :ok
        end

        if await_exit(port, @timeout_grace_ms, drain_mode) == :running, do: close_port(port)
    end
  end

  defp wait_for_pid(pid_file, remaining_ms) do
    case read_pid(pid_file) do
      {:ok, pid} ->
        {:ok, pid}

      :error when remaining_ms > 0 ->
        receive do
        after
          10 -> wait_for_pid(pid_file, remaining_ms - 10)
        end

      :error ->
        :error
    end
  end

  defp read_pid(pid_file) do
    with {:ok, text} <- File.read(pid_file),
         {pid, ""} <- Integer.parse(String.trim(text)),
         true <- pid > 0 do
      {:ok, pid}
    else
      _ -> :error
    end
  end

  defp await_exit(port, timeout_ms, output_mode) do
    await_exit_until(port, System.monotonic_time(:millisecond) + timeout_ms, output_mode)
  end

  defp await_exit_until(port, deadline, output_mode) do
    remaining = max(deadline - System.monotonic_time(:millisecond), 0)

    receive do
      {^port, {:data, output}} ->
        if output_mode == :stream, do: write_output(output)
        await_exit_until(port, deadline, output_mode)

      {^port, {:exit_status, _status}} ->
        :exited

      {^port, :closed} ->
        :exited
    after
      remaining -> :running
    end
  end

  defp signal_process_group(pid, signal) do
    run_signal(signal, "-#{pid}")
  end

  defp signal_process(pid, signal) do
    run_signal(signal, Integer.to_string(pid))
  end

  defp run_signal(signal, process_id) do
    System.cmd(
      "/bin/bash",
      [
        "-c",
        "kill -s #{signal} -- \"$1\" 2>/dev/null || true",
        "desktop_setup_signal",
        process_id
      ],
      stderr_to_stdout: true
    )
  rescue
    _ -> {"", 1}
  end

  defp close_port(port) do
    Port.close(port)
  rescue
    _ -> false
  end

  defp write_output(output) do
    IO.binwrite(:stderr, output)
  rescue
    _ -> :ok
  end

  defp reserve_pid_file(attempt \\ 0)

  defp reserve_pid_file(attempt) when attempt < 10 do
    name =
      "#{@pid_file_prefix}-#{System.pid()}-#{System.unique_integer([:positive, :monotonic])}.pid"

    path = Path.join(System.tmp_dir!(), name)

    case File.open(path, [:write, :exclusive]) do
      {:ok, file} ->
        File.close(file)
        {:ok, path}

      {:error, :eexist} ->
        reserve_pid_file(attempt + 1)

      {:error, _reason} ->
        {:error, :spawn_failed}
    end
  end

  defp reserve_pid_file(_attempt), do: {:error, :spawn_failed}
end
