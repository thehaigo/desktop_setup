defmodule DesktopSetup.Devex.Observation do
  @moduledoc """
  Adds a versioned, layer-scoped observation to the legacy desktop CLI result.

  The existing result fields remain available for compatibility. The nested
  observation uses a stable status vocabulary and never treats a plan as an
  execution result. Caller-supplied log records are sanitized as untrusted
  claims and lose platform source, timestamp, process, and correlation labels.
  """

  alias DesktopSetup.Devex.LogSanitizer

  @secret_flag ~r/\A--?(?:cookie|token|password|passwd|secret|api[_-]?key|authorization|auth)\z/i
  @secret_assignment ~r/(--?(?:cookie|token|password|passwd|secret|api[_-]?key|authorization|auth)\s*=\s*)([^\s,;]+)/i
  @secret_text_assignment ~r/\b(cookie|token|password|passwd|secret|api[_-]?key|authorization|auth)\s*[:=]\s*([^\s,;]+)/i

  @doc false
  def sanitize_error(value) when is_binary(value), do: sanitize_text(value)
  def sanitize_error(_), do: "Stage failed without a safe message."

  def attach(result, opts \\ []) when is_map(result) do
    result = sanitize_legacy(result)
    mode = if result["status"] == "planned", do: "plan", else: "actual"
    status = common_status(result, mode)
    operation = Map.get(result, "operation", "unknown")
    steps = normalized_steps(result, operation, mode, status)

    {artifact_refs, artifact_hash_failed?} = artifact_refs(result, operation, mode, opts)

    status =
      if mode == "actual" and status == "success" and artifact_hash_failed? do
        "failure"
      else
        status
      end

    failure_kind =
      cond do
        timeout_result?(result, steps) -> "timeout"
        mode == "actual" and integrity_failure?(steps) -> "artifact_integrity"
        mode == "actual" and artifact_hash_failed? -> "artifact_hash"
        true -> nil
      end

    evidence =
      case Keyword.get(opts, :verification_evidence) do
        custom_evidence when is_list(custom_evidence) ->
          custom_evidence ++ artifact_evidence(operation, mode, artifact_refs)

        _ ->
          evidence_for(operation, mode, status, steps, artifact_refs, result)
      end

    observation = %{
      "schema_version" => 1,
      "operation_id" => operation_id(),
      "mode" => mode,
      "operation" => operation,
      "run_scope" => run_scope(result),
      "target" => target(result["target"]),
      "started_at" => result["started_at"],
      "finished_at" => result["finished_at"],
      "duration_ms" => result["duration_ms"] || 0,
      "status" => status,
      "exit_code" => result["exit_code"],
      "failure_kind" => failure_kind,
      "steps" => steps,
      "artifact_refs" => artifact_refs,
      "log_ref" => result["log_ref"],
      "verification_evidence" => evidence,
      "error" => result["error"]
    }

    observation =
      if result["operation"] == "logs" do
        observation
        |> Map.put("log_output_limits", result["output_limits"])
        |> Map.put("log_output_summary", result["output_summary"])
        |> Map.put("log_output_mode", result["output_mode"] || "sanitized")
        |> Map.put("log_source_metadata", result["log_source_metadata"] || :null)
        |> Map.put("log_records", result["log_records"] || [])
        |> Map.put("log_sanitizer_summary", result["sanitizer_summary"] || :null)
      else
        observation
      end

    result
    |> Map.put("observation", observation)
    |> json_nulls()
  end

  def runtime_manifest_result(report, source_root)
      when is_map(report) and is_binary(source_root) do
    now = DateTime.utc_now() |> DateTime.to_iso8601()
    fields = report["fields"] || %{}

    artifact_refs =
      Enum.map(report["artifacts"] || [], fn artifact ->
        ref = %{
          "path" => Path.expand(artifact["path"], source_root),
          "hash_algorithm" => "sha256",
          "sha256" => artifact["sha256"],
          "size_bytes" => parse_size(artifact["size_bytes"]),
          "hash_status" => "verified",
          "provenance" => artifact["provenance"],
          "receiver_state" => artifact["receiver_state"]
        }

        case artifact["receiver_sha256"] do
          digest when is_binary(digest) -> Map.put(ref, "receiver_sha256", digest)
          _ -> ref
        end
      end)

    evidence =
      report["artifacts"]
      |> List.wrap()
      |> Enum.with_index()
      |> Enum.map(fn {artifact, index} -> receiver_evidence(artifact, index) end)

    result = %{
      "schema_version" => 1,
      "operation" => "runtime.inspect",
      "target" => %{"os" => fields["platform"], "device" => nil},
      "started_at" => now,
      "finished_at" => now,
      "duration_ms" => 0,
      "status" => "succeeded",
      "exit_code" => 0,
      "artifact_ref" => nil,
      "log_ref" => nil,
      "steps" => [],
      "runtime_manifest" => report
    }

    attach(result,
      artifact_refs: artifact_refs,
      verification_evidence: evidence
    )
  end

  def runtime_manifest_error_result(message) when is_binary(message) do
    now = DateTime.utc_now() |> DateTime.to_iso8601()

    attach(%{
      "schema_version" => 1,
      "operation" => "runtime.inspect",
      "target" => nil,
      "started_at" => now,
      "finished_at" => now,
      "duration_ms" => 0,
      "status" => "failed",
      "exit_code" => 1,
      "artifact_ref" => nil,
      "log_ref" => nil,
      "steps" => [],
      "error" => message
    })
  end

  def common_status(_result, "plan"), do: "not_run"

  def common_status(result, "actual") do
    status = result["status"]
    steps = result["steps"] || []

    cond do
      status == "unsupported" or Enum.any?(steps, &(&1["status"] == "unsupported")) ->
        "unsupported"

      status == "blocked" or Enum.any?(steps, &(&1["status"] == "blocked")) or
          blocked_result?(result, steps) ->
        "blocked"

      status == "succeeded" ->
        "success"

      true ->
        "failure"
    end
  end

  def common_status(_, _), do: "failure"

  defp run_scope(%{"operation" => "run", "install_only" => true}), do: "install_only"
  defp run_scope(%{"operation" => "run"}), do: "install_and_launch"
  defp run_scope(_), do: nil

  defp integrity_failure?(steps) do
    Enum.any?(steps, fn step ->
      step["name"] == "artifact_integrity_after_install" and
        step["status"] in ["failed", "failure"]
    end)
  end

  defp operation_id do
    "obs_" <> Base.encode16(:crypto.strong_rand_bytes(16), case: :lower)
  end

  defp json_nulls(nil), do: :null

  defp json_nulls(value) when is_map(value),
    do: Map.new(value, fn {key, nested} -> {key, json_nulls(nested)} end)

  defp json_nulls(value) when is_list(value), do: Enum.map(value, &json_nulls/1)
  defp json_nulls(value), do: value

  defp target(%{"os" => os, "device" => device}), do: %{"os" => os, "device" => device}
  defp target(%{"os" => os}), do: %{"os" => os, "device" => nil}
  defp target(_), do: nil

  defp normalized_steps(result, operation, mode, status) do
    steps = result["steps"] || []

    steps =
      case {steps, operation, mode} do
        {[], "logs", _} -> [legacy_log_step(result)]
        {[], "run", "plan"} -> planned_command_steps(result)
        _ -> steps
      end

    Enum.with_index(steps)
    |> Enum.map(fn {step, index} -> normalize_step(step, operation, mode, status, index) end)
  end

  defp normalize_step(step, operation, mode, operation_status, index) do
    step = if is_map(step), do: step, else: %{}
    name = step["name"] || inferred_step_name(step, operation, index)
    original_status = step["status"]
    command = step["command"] || step["argv"]

    %{
      "name" => name,
      "command" => if(is_list(command), do: sanitize_argv(command), else: nil),
      "started_at" => step["started_at"],
      "finished_at" => step["finished_at"],
      "duration_ms" => step["duration_ms"],
      "timeout_seconds" => step["timeout_seconds"],
      "status" =>
        normalized_step_status(original_status, name, operation, mode, operation_status),
      "exit_code" => step["exit_code"],
      "failure_kind" => if(original_status == "timed_out", do: "timeout", else: nil)
    }
  end

  defp inferred_step_name(%{"os" => os}, "build", _index), do: "build.#{os}"
  defp inferred_step_name(_step, "logs", _index), do: "collect_logs"
  defp inferred_step_name(_step, _operation, index), do: "step_#{index}"

  defp normalize_status(_status, "plan"), do: "not_run"
  defp normalize_status("succeeded", _), do: "success"
  defp normalize_status("planned", _), do: "not_run"
  defp normalize_status("unsupported", _), do: "unsupported"
  defp normalize_status("blocked", _), do: "blocked"
  defp normalize_status("timed_out", _), do: "failure"
  defp normalize_status("failed", _), do: "failure"
  defp normalize_status(nil, _), do: "not_run"
  defp normalize_status(_, _), do: "failure"

  defp normalized_step_status(_status, _name, _operation, "plan", _operation_status),
    do: "not_run"

  defp normalized_step_status("failed", _name, _operation, "actual", "blocked"),
    do: "blocked"

  defp normalized_step_status(status, _name, _operation, mode, _operation_status),
    do: normalize_status(status, mode)

  defp legacy_log_step(result) do
    %{
      "name" => "collect_logs",
      "command" => result["command"],
      "status" => result["status"],
      "exit_code" => result["exit_code"],
      "timeout_seconds" => result["timeout_seconds"]
    }
  end

  defp planned_command_steps(result) do
    (result["commands"] || [])
    |> Enum.map(fn command ->
      %{
        "name" => command["name"],
        "command" => command["argv"],
        "status" => "planned",
        "exit_code" => nil
      }
    end)
  end

  defp artifact_refs(result, operation, mode, opts) do
    refs =
      case Keyword.fetch(opts, :artifact_refs) do
        {:ok, supplied} when is_list(supplied) -> supplied
        _ -> legacy_artifact_refs(result)
      end

    mapped = Enum.map(refs, &artifact_ref(&1, operation, mode))
    failed? = Enum.any?(mapped, &(&1["hash_status"] == "failed"))
    {mapped, failed?}
  end

  defp legacy_artifact_refs(result) do
    [result["artifact_ref"] | Enum.map(result["steps"] || [], & &1["artifact_ref"])]
    |> Enum.flat_map(fn
      refs when is_list(refs) -> refs
      nil -> []
      :null -> []
      ref when is_map(ref) -> [ref]
      _ -> []
    end)
    |> Enum.uniq_by(& &1["path"])
  end

  defp artifact_ref(%{"path" => path} = ref, operation, "plan") when is_binary(path) do
    Map.merge(%{"path" => path, "hash_status" => "not_run"}, safe_ref_metadata(ref, operation))
  end

  defp artifact_ref(%{"path" => path} = ref, operation, "actual") when is_binary(path) do
    base = Map.merge(%{"path" => path}, safe_ref_metadata(ref, operation))

    case hash_artifact(path) do
      {:ok, digest, size, kind} ->
        if runtime_manifest_match?(operation, ref, digest, size) do
          base
          |> Map.put("kind", kind)
          |> Map.put("hash_algorithm", "sha256")
          |> Map.put("sha256", digest)
          |> Map.put("size_bytes", size)
          |> Map.put("hash_status", "verified")
        else
          base
          |> Map.put("hash_algorithm", "sha256")
          |> Map.put("hash_status", "failed")
        end

      {:error, _reason} ->
        base
        |> Map.put("hash_algorithm", "sha256")
        |> Map.put("hash_status", "failed")
    end
  end

  defp artifact_ref(ref, _operation, _mode) when is_map(ref), do: ref
  defp artifact_ref(_, _, _), do: %{"hash_status" => "not_run"}

  defp safe_ref_metadata(ref, operation) do
    keys =
      if operation == "runtime.inspect",
        do: ~w(provenance receiver_state receiver_sha256),
        else:
          if(operation == "run",
            do:
              ~w(selected_identity expected_install_identity staged_identity install_identity install_path stage_root install_attempted identity_status stage_cleanup install_staging_mode install_integrity_status),
            else: []
          )

    Map.take(ref, keys)
  end

  defp runtime_manifest_match?("runtime.inspect", ref, digest, size) do
    ref["sha256"] == digest and parse_size(ref["size_bytes"]) == size
  end

  defp runtime_manifest_match?(_operation, _ref, _digest, _size), do: true

  defp hash_artifact(path) do
    case File.lstat(path) do
      {:ok, %{type: :regular, size: size} = before} ->
        with {:ok, digest, read_size} <- hash_file(path),
             true <- read_size == size,
             {:ok, after_read} <- File.lstat(path),
             true <- same_file?(before, after_read) do
          {:ok, digest, read_size, "file"}
        else
          _ -> {:error, :artifact_changed_during_hash}
        end

      {:ok, %{type: :directory}} ->
        with {:ok, entries} <- tree_entries(path),
             {:ok, digest} <- hash_tree(entries) do
          size = Enum.reduce(entries, 0, fn entry, acc -> acc + (entry[:size] || 0) end)
          {:ok, digest, size, "directory"}
        end

      {:ok, _} ->
        {:error, :unsupported_file_type}

      {:error, reason} ->
        {:error, reason}
    end
  end

  defp tree_entries(root) do
    root
    |> Path.expand()
    |> walk_tree("", [])
  end

  defp walk_tree(root, relative, entries) do
    path = if relative == "", do: root, else: Path.join(root, relative)

    case File.lstat(path) do
      {:ok, %{type: :directory}} ->
        with {:ok, names} <- File.ls(path) do
          names = Enum.sort(names)

          Enum.reduce_while(names, {:ok, entries}, fn name, {:ok, acc} ->
            child_relative = if relative == "", do: name, else: Path.join(relative, name)

            case tree_entry(root, child_relative) do
              {:ok, entry, :directory} ->
                case walk_tree(root, child_relative, [entry | acc]) do
                  {:ok, nested} -> {:cont, {:ok, nested}}
                  {:error, _} = error -> {:halt, error}
                end

              {:ok, entry, _kind} ->
                {:cont, {:ok, [entry | acc]}}

              {:error, _} = error ->
                {:halt, error}
            end
          end)
        end

      {:ok, _} ->
        {:error, :not_directory}

      {:error, reason} ->
        {:error, reason}
    end
  end

  defp tree_entry(root, relative) do
    path = Path.join(root, relative)

    case File.lstat(path) do
      {:ok, %{type: :regular, size: size} = before} ->
        with {:ok, digest, read_size} <- hash_file(path),
             true <- read_size == size,
             {:ok, after_read} <- File.lstat(path),
             true <- same_file?(before, after_read) do
          {:ok, %{path: relative, type: :file, size: read_size, sha256: digest}, :file}
        else
          _ -> {:error, :artifact_changed_during_hash}
        end

      {:ok, %{type: :directory}} ->
        {:ok, %{path: relative, type: :directory}, :directory}

      {:ok, %{type: :symlink}} ->
        case File.read_link(path) do
          {:ok, target} -> {:ok, %{path: relative, type: :symlink, target: target}, :symlink}
          {:error, reason} -> {:error, reason}
        end

      {:ok, _} ->
        {:error, :unsupported_file_type}

      {:error, reason} ->
        {:error, reason}
    end
  end

  defp hash_tree(entries) do
    canonical =
      entries
      |> Enum.sort_by(& &1.path)
      |> Enum.map(fn entry ->
        [entry.path, Atom.to_string(entry.type), entry[:size], entry[:sha256], entry[:target]]
      end)

    digest = :crypto.hash(:sha256, :erlang.term_to_binary(canonical, [:deterministic]))
    {:ok, Base.encode16(digest, case: :lower)}
  end

  defp hash_file(path) do
    case File.open(path, [:read, :binary], fn file ->
           hash_file_chunks(file, :crypto.hash_init(:sha256), 0)
         end) do
      {:ok, {:ok, digest, size}} -> {:ok, Base.encode16(digest, case: :lower), size}
      {:ok, {:error, reason}} -> {:error, reason}
      {:error, reason} -> {:error, reason}
    end
  end

  defp hash_file_chunks(file, context, size) do
    case IO.binread(file, 1_048_576) do
      :eof ->
        {:ok, :crypto.hash_final(context), size}

      {:error, reason} ->
        {:error, reason}

      data when is_binary(data) ->
        hash_file_chunks(file, :crypto.hash_update(context, data), size + byte_size(data))
    end
  end

  defp same_file?(before, %{type: :regular} = after_read) do
    before.size == after_read.size and before.inode == after_read.inode and
      before.major_device == after_read.major_device and
      before.minor_device == after_read.minor_device
  end

  defp same_file?(_, _), do: false

  defp evidence_for(operation, mode, status, steps, artifact_refs, result) do
    step_evidence =
      steps
      |> Enum.with_index()
      |> Enum.map(fn {step, index} ->
        %{
          "name" => step["name"],
          "layer" => layer(operation, step["name"]),
          "status" => step["status"],
          "ref" => "steps.#{index}"
        }
      end)

    artifact_evidence = artifact_evidence(operation, mode, artifact_refs)

    log_evidence =
      if operation == "logs" and is_nil(result["log_ref"]) do
        [
          %{
            "name" => "durable_log_ref",
            "layer" => "log_artifact",
            "status" => "not_run",
            "ref" => nil
          }
        ]
      else
        []
      end

    extras = missing_layer_evidence(operation, mode, steps)
    evidence = step_evidence ++ artifact_evidence ++ log_evidence ++ extras

    if evidence == [] do
      [
        %{
          "name" => operation,
          "layer" => operation_layer(operation),
          "status" => status,
          "ref" => "operation"
        }
      ]
    else
      evidence
    end
  end

  defp artifact_evidence(operation, mode, artifact_refs) do
    artifact_refs
    |> Enum.with_index()
    |> Enum.map(fn {artifact, index} ->
      %{
        "name" => "artifact_#{index}",
        "layer" =>
          if(operation in ["build", "runtime.inspect"],
            do: "build_artifact",
            else: "native_artifact"
          ),
        "status" => artifact_status(artifact, mode),
        "ref" => "artifact_refs.#{index}"
      }
    end)
  end

  defp layer("build", _), do: "release_build"
  defp layer("run", "artifact_identity"), do: "native_artifact"
  defp layer("run", "artifact_integrity"), do: "native_artifact"
  defp layer("run", "artifact_integrity_after_install"), do: "native_artifact"
  defp layer("run", "device"), do: "target_device"
  defp layer("run", _), do: "native_app"
  defp layer("logs", _), do: "log_command"
  defp layer(_, _), do: "operation"

  defp missing_layer_evidence("run", _mode, steps) do
    present = MapSet.new(Enum.map(steps, &layer("run", &1["name"])))

    [
      {"webview", "webview"},
      {"liveview_http", "liveview_http"},
      {"liveview_websocket", "liveview_websocket"},
      {"beam_otp", "beam_otp"}
    ]
    |> Enum.reject(fn {_, layer_name} -> MapSet.member?(present, layer_name) end)
    |> Enum.map(fn {name, layer_name} ->
      %{"name" => name, "layer" => layer_name, "status" => "not_run", "ref" => nil}
    end)
  end

  defp missing_layer_evidence(_, _, _), do: []

  defp operation_layer("build"), do: "release_build"
  defp operation_layer("run"), do: "native_app"
  defp operation_layer("logs"), do: "log_collection"
  defp operation_layer(_), do: "operation"

  defp artifact_status(%{"hash_status" => "verified"}, "actual"), do: "success"
  defp artifact_status(%{"hash_status" => "failed"}, "actual"), do: "failure"
  defp artifact_status(_, _), do: "not_run"

  defp receiver_evidence(%{"receiver_state" => "match"}, index),
    do: %{
      "name" => "receiver_artifact_#{index}",
      "layer" => "runtime_receiver",
      "status" => "success",
      "ref" => "artifact_refs.#{index}"
    }

  defp receiver_evidence(%{"receiver_state" => "not_applicable"}, index),
    do: %{
      "name" => "receiver_artifact_#{index}",
      "layer" => "runtime_receiver",
      "status" => "not_run",
      "ref" => "artifact_refs.#{index}"
    }

  defp receiver_evidence(%{"receiver_state" => state}, index) when is_binary(state) do
    %{
      "name" => "receiver_artifact_#{index}",
      "layer" => "runtime_receiver",
      "status" => if(state == "match", do: "success", else: "failure"),
      "ref" => "artifact_refs.#{index}"
    }
  end

  defp receiver_evidence(_artifact, index),
    do: %{
      "name" => "receiver_artifact_#{index}",
      "layer" => "runtime_receiver",
      "status" => "not_run",
      "ref" => "artifact_refs.#{index}"
    }

  defp parse_size(value) when is_integer(value) and value >= 0, do: value

  defp parse_size(value) when is_binary(value) do
    case Integer.parse(value) do
      {size, ""} when size >= 0 -> size
      _ -> nil
    end
  end

  defp parse_size(_), do: nil

  defp blocked_result?(result, steps) do
    (result["status"] == "failed" and result["exit_code"] == 2 and
       result["target"] in [nil, :null]) or
      Enum.any?(steps, fn step ->
        step["status"] == "failed" and step["name"] in ["artifact_identity", "device"]
      end)
  end

  defp timeout_result?(result, steps) do
    result["status"] == "timed_out" or
      Enum.any?(steps, &(&1["status"] == "timed_out" or &1["failure_kind"] == "timeout"))
  end

  defp sanitize_legacy(value) when is_map(value) do
    value
    |> Map.drop(["env", "environment", "full_environment", "raw_output"])
    |> Map.new(fn
      {"command", command} when is_list(command) ->
        {"command", sanitize_argv(command)}

      {"argv", argv} when is_list(argv) ->
        {"argv", sanitize_argv(argv)}

      {"commands", commands} when is_list(commands) ->
        {"commands", Enum.map(commands, &sanitize_legacy/1)}

      {"error", error} when is_binary(error) ->
        {"error", sanitize_text(error)}

      {"log_records", records} when is_list(records) ->
        safe_records =
          records
          |> Enum.map(&LogSanitizer.sanitize_attached_record/1)
          |> Enum.reject(&is_nil/1)

        {"log_records", safe_records}

      {key, nested} ->
        {key, sanitize_legacy(nested)}
    end)
  end

  defp sanitize_legacy(value) when is_list(value), do: Enum.map(value, &sanitize_legacy/1)
  defp sanitize_legacy(value) when is_binary(value), do: sanitize_text(value)
  defp sanitize_legacy(value), do: value

  defp sanitize_argv(argv) do
    {sanitized, _redact_next?} =
      Enum.reduce(argv, {[], false}, fn arg, {acc, redact_next?} ->
        arg = to_string(arg)

        cond do
          redact_next? ->
            {acc ++ ["<redacted>"], false}

          Regex.match?(@secret_flag, arg) ->
            {acc ++ [arg], true}

          true ->
            {acc ++ [sanitize_text(arg)], false}
        end
      end)

    sanitized
  end

  defp sanitize_text(value) do
    value
    |> String.replace(@secret_assignment, "\\1<redacted>")
    |> String.replace(@secret_text_assignment, "\\1=<redacted>")
  end
end
