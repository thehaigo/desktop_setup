defmodule DesktopSetup.Devex.Build do
  @moduledoc """
  Plans and runs the existing per-platform ElixirDesktop release scripts.

  The planner is pure apart from inspecting the host project and generated
  scaffold. `run/2` accepts an injectable command runner so the result contract
  and failure handling can be verified without invoking a native build.
  """

  alias DesktopSetup.{Util, Devex.CommandRunner}

  @default_timeout_seconds 1800
  @max_timeout_seconds 86_400
  @supported_os ~w(ios android both)

  def plan(args, cwd \\ File.cwd!())

  def plan(args, cwd) when is_list(args) and is_binary(cwd) do
    {options, positional, invalid} =
      OptionParser.parse(args,
        strict: [os: :string, timeout_seconds: :integer, plan: :boolean]
      )

    with :ok <- validate_options(args, options, positional, invalid),
         {:ok, os} <- selected_os(options),
         {:ok, timeout_seconds} <- timeout_seconds(options),
         {:ok, targets} <- target_plans(os, Path.expand(cwd)) do
      {:ok,
       %{
         operation: :build,
         os: os,
         timeout_seconds: timeout_seconds,
         plan_only: Keyword.get(options, :plan, false),
         targets: targets
       }}
    end
  end

  def plan(_, _), do: {:error, "Expected --os ios|android|both."}

  def planned_result(%{operation: :build, os: os, targets: targets}) do
    now = DateTime.utc_now() |> DateTime.to_iso8601()

    target_results =
      Enum.map(targets, fn target ->
        %{
          "os" => Atom.to_string(target.os),
          "command" => [target.executable | target.args],
          "status" => "planned",
          "exit_code" => nil,
          "artifact_ref" => %{"path" => target.artifact_path},
          "log_ref" => nil
        }
      end)

    %{
      "schema_version" => 1,
      "operation" => "build",
      "target" => %{"os" => Atom.to_string(os), "device" => nil},
      "started_at" => now,
      "finished_at" => now,
      "duration_ms" => 0,
      "status" => "planned",
      "exit_code" => 0,
      "artifact_ref" => artifact_refs(target_results),
      "log_ref" => nil,
      "steps" => target_results
    }
  end

  def run(
        %{operation: :build, os: os, timeout_seconds: timeout, targets: targets},
        runner \\ &CommandRunner.run/2
      )
      when is_function(runner, 2) do
    started_at = DateTime.utc_now()
    started_mono = System.monotonic_time(:millisecond)

    target_results = Enum.map(targets, &run_target(&1, timeout, runner))

    finished_at = DateTime.utc_now()
    status = aggregate_status(target_results)
    exit_code = aggregate_exit_code(status, target_results)

    %{
      "schema_version" => 1,
      "operation" => "build",
      "target" => %{"os" => Atom.to_string(os), "device" => :null},
      "started_at" => DateTime.to_iso8601(started_at),
      "finished_at" => DateTime.to_iso8601(finished_at),
      "duration_ms" => max(System.monotonic_time(:millisecond) - started_mono, 0),
      "status" => status,
      "exit_code" => exit_code,
      "artifact_ref" => artifact_refs(target_results),
      "log_ref" => :null,
      "steps" => target_results
    }
  end

  def error_result(message) when is_binary(message) do
    now = DateTime.utc_now() |> DateTime.to_iso8601()

    %{
      "schema_version" => 1,
      "operation" => "build",
      "target" => :null,
      "started_at" => now,
      "finished_at" => now,
      "duration_ms" => 0,
      "status" => "failed",
      "exit_code" => 2,
      "artifact_ref" => :null,
      "log_ref" => :null,
      "steps" => [],
      "error" => message
    }
  end

  defp run_target(target, timeout, runner) do
    started_mono = System.monotonic_time(:millisecond)
    started_at = DateTime.utc_now()

    {status, exit_code, error, artifact_ref} =
      case preserve_previous_artifact(target.artifact_path) do
        {:ok, backup_path} ->
          runner_result = invoke_runner(runner, target, timeout)
          runner_result |> command_outcome() |> finalize_artifact(target, backup_path)

        {:error, _reason} ->
          {"failed", 1, "existing artifact could not be safely staged", :null}
      end

    finished_at = DateTime.utc_now()

    %{
      "os" => Atom.to_string(target.os),
      "command" => [target.executable | target.args],
      "started_at" => DateTime.to_iso8601(started_at),
      "finished_at" => DateTime.to_iso8601(finished_at),
      "duration_ms" => max(System.monotonic_time(:millisecond) - started_mono, 0),
      "timeout_seconds" => timeout,
      "status" => status,
      "exit_code" => exit_code,
      "artifact_ref" => artifact_ref,
      "log_ref" => :null,
      "error" => error || :null
    }
  end

  defp command_outcome({:ok, 0}), do: {"succeeded", 0, nil}

  defp command_outcome({:ok, code}) when is_integer(code),
    do: {"failed", code, "build command failed"}

  defp command_outcome({:error, :timeout}),
    do: {"timed_out", 124, "build command exceeded its timeout"}

  defp command_outcome({:error, :unsupported}),
    do: {"unsupported", 1, "command runner is unavailable"}

  defp command_outcome({:error, _reason}), do: {"failed", 1, "build command could not be started"}

  defp command_outcome(_unexpected),
    do: {"failed", 1, "command runner returned an invalid result"}

  defp invoke_runner(runner, target, timeout) do
    runner.(target, timeout)
  rescue
    _ -> {:error, :runner_failed}
  catch
    _, _ -> {:error, :runner_failed}
  end

  defp finalize_artifact({"succeeded", 0, nil}, target, backup_path) do
    if regular_file?(target.artifact_path) do
      case remove_backup(backup_path) do
        :ok ->
          {"succeeded", 0, nil, %{"path" => target.artifact_path}}

        :error ->
          restore_previous_artifact(target.artifact_path, backup_path)
          {"failed", 1, "previous artifact backup could not be removed", :null}
      end
    else
      restore_previous_artifact(target.artifact_path, backup_path)
      {"failed", 1, "build command succeeded but the expected artifact is missing", :null}
    end
  end

  defp finalize_artifact({status, exit_code, error}, target, backup_path) do
    case restore_previous_artifact(target.artifact_path, backup_path) do
      :ok ->
        {status, exit_code, error, :null}

      :error ->
        {status, exit_code, "#{error || "build failed"}; previous artifact could not be restored",
         :null}
    end
  end

  defp preserve_previous_artifact(path) do
    case File.lstat(path) do
      {:error, :enoent} ->
        {:ok, nil}

      {:ok, %{type: :regular}} ->
        backup_path = unique_backup_path(path)

        case File.rename(path, backup_path) do
          :ok -> {:ok, backup_path}
          {:error, reason} -> {:error, reason}
        end

      {:ok, _other_type} ->
        {:error, :artifact_is_not_a_regular_file}

      {:error, reason} ->
        {:error, reason}
    end
  end

  defp unique_backup_path(path) do
    candidate = path <> ".desktop-setup-backup-#{System.unique_integer([:positive, :monotonic])}"

    case File.lstat(candidate) do
      {:error, :enoent} -> candidate
      _ -> unique_backup_path(path)
    end
  end

  defp regular_file?(path) do
    case File.lstat(path) do
      {:ok, %{type: :regular}} -> true
      _ -> false
    end
  end

  defp remove_backup(nil), do: :ok

  defp remove_backup(path) do
    case File.rm(path) do
      :ok -> :ok
      {:error, _reason} -> :error
    end
  end

  defp restore_previous_artifact(path, nil) do
    remove_generated_artifact(path)
  end

  defp restore_previous_artifact(path, backup_path) do
    with :ok <- remove_generated_artifact(path),
         :ok <- File.rename(backup_path, path) do
      :ok
    else
      _ -> :error
    end
  end

  defp remove_generated_artifact(path) do
    case File.lstat(path) do
      {:error, :enoent} -> :ok
      {:ok, %{type: type}} when type in [:regular, :symlink] -> File.rm(path)
      _ -> :error
    end
  end

  defp aggregate_status(results) do
    cond do
      Enum.any?(results, &(&1["status"] == "timed_out")) -> "timed_out"
      Enum.any?(results, &(&1["status"] == "unsupported")) -> "unsupported"
      Enum.any?(results, &(&1["status"] != "succeeded")) -> "failed"
      true -> "succeeded"
    end
  end

  defp aggregate_exit_code("succeeded", _results), do: 0
  defp aggregate_exit_code("timed_out", _results), do: 124

  defp aggregate_exit_code(_status, results),
    do: Enum.find_value(results, 1, &nonzero_exit_code/1)

  defp nonzero_exit_code(%{"exit_code" => code}) when code != 0, do: code
  defp nonzero_exit_code(_), do: nil

  defp artifact_refs(results) do
    refs =
      results
      |> Enum.map(& &1["artifact_ref"])
      |> Enum.reject(&(&1 == :null or is_nil(&1)))

    case refs do
      [] -> :null
      [single] -> single
      many -> many
    end
  end

  defp validate_options(args, options, positional, invalid) do
    cond do
      invalid != [] ->
        {:error,
         "Unsupported desktop.build option. Use --os ios|android|both, --timeout-seconds N, and optional --plan."}

      positional != [] ->
        {:error, "desktop.build does not accept positional arguments."}

      Enum.any?(["--os", "--timeout-seconds", "--plan"], &duplicate_option?(args, &1)) ->
        {:error, "Specify --os, --timeout-seconds, and --plan at most once."}

      is_nil(Keyword.get(options, :os)) ->
        {:error, "Choose a build target with --os ios, --os android, or --os both."}

      true ->
        :ok
    end
  end

  defp duplicate_option?(args, option) do
    Enum.count(args, fn arg -> arg == option or String.starts_with?(arg, option <> "=") end) > 1
  end

  defp selected_os(options) do
    value = Keyword.fetch!(options, :os)

    if value in @supported_os do
      {:ok, String.to_existing_atom(value)}
    else
      {:error, "Unsupported OS. Choose ios, android, or both."}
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

  defp target_plans(os, project_path) do
    targets = if os == :both, do: [:ios, :android], else: [os]

    with {:ok, app_namespace} <- app_namespace(project_path),
         {:ok, plans} <-
           Enum.reduce_while(targets, {:ok, []}, &add_target(&1, &2, project_path, app_namespace)) do
      {:ok, Enum.reverse(plans)}
    end
  end

  defp add_target(os, {:ok, plans}, project_path, app_namespace) do
    relative_paths = %{
      ios: {"native/ios/run_mix", "native/ios/#{app_namespace}/app.zip"},
      android: {"native/android/app/run_mix", "native/android/app/src/main/assets/app.zip"}
    }

    {script_relative_path, artifact_relative_path} = Map.fetch!(relative_paths, os)
    script_path = Path.join(project_path, script_relative_path)
    working_directory = Path.dirname(script_path)

    if File.regular?(script_path) do
      target = %{
        os: os,
        executable: "/bin/bash",
        args: [script_path],
        cwd: working_directory,
        script_path: script_path,
        artifact_path: Path.join(project_path, artifact_relative_path)
      }

      {:cont, {:ok, [target | plans]}}
    else
      {:halt,
       {:error,
        "#{os} run_mix script not found at #{script_relative_path}. Run mix desktop.setup.#{os} first."}}
    end
  end

  defp add_target(_os, {:error, _message} = error, _project_path, _app_namespace),
    do: {:halt, error}

  defp app_namespace(project_path) do
    mix_file = Path.join(project_path, "mix.exs")

    if File.regular?(mix_file) do
      try do
        {:ok, Util.infer_app_namespace(mix_file)}
      rescue
        _ -> {:error, "Could not determine the host app module from mix.exs."}
      end
    else
      {:error, "mix.exs was not found in the host project directory."}
    end
  end
end
