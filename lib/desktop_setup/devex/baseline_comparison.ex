defmodule DesktopSetup.Devex.BaselineComparison do
  @moduledoc """
  Runs a fixed, sequential iOS Simulator A/B package comparison using the
  existing desktop baseline and cleanup implementation.
  """

  alias DesktopSetup.Devex.{Baseline, CommandRunner, Observation}

  @device ~r/\A[0-9A-Fa-f]{8}-[0-9A-Fa-f]{4}-[0-9A-Fa-f]{4}-[0-9A-Fa-f]{4}-[0-9A-Fa-f]{12}\z/
  @bundle_id ~r/\A[A-Za-z0-9-]+(?:\.[A-Za-z0-9-]+)+\z/
  @revision ~r/\A(?:[A-Fa-f0-9]{7,40}|uncommitted)\z/
  @label ~r/\A[A-Za-z0-9][A-Za-z0-9 ._-]{0,99}\z/
  @response ~r/\A[0-9]{1,8}\z/
  @order ~w(A B B A B A A B)
  @trials_per_variant 4
  @default_timeout 420

  def plan(
        args,
        cwd \\ File.cwd!(),
        executable_lookup \\ &System.find_executable/1,
        identity_reader \\ &read_artifact_identity/1
      )

  def plan(args, cwd, executable_lookup, identity_reader)
      when is_list(args) and is_binary(cwd) and is_function(executable_lookup, 1) and
             is_function(identity_reader, 1) do
    {options, positional, invalid} =
      OptionParser.parse(args,
        strict: [
          os: :string,
          device: :string,
          artifact_a: :string,
          artifact_b: :string,
          app_id: :string,
          build_mode: :string,
          source_revision: :string,
          output_dir: :string,
          rss_idle_seconds: :integer,
          ready_label: :string,
          action_label: :string,
          response_before: :string,
          response_after: :string,
          state_semantics: :string,
          timeout_seconds: :integer,
          plan: :boolean
        ]
      )

    with :ok <- validate_options(args, options, positional, invalid),
         "ios" <- Keyword.fetch!(options, :os),
         {:ok, device} <- validate_device(Keyword.fetch!(options, :device)),
         {:ok, app_id} <- validate_app_id(Keyword.fetch!(options, :app_id)),
         {:ok, artifact_a} <- validate_artifact(Keyword.fetch!(options, :artifact_a), cwd),
         {:ok, artifact_b} <- validate_artifact(Keyword.fetch!(options, :artifact_b), cwd),
         {:ok, output_dir} <- validate_output_dir(Keyword.fetch!(options, :output_dir), cwd),
         {:ok, build_mode} <- validate_build_mode(Keyword.fetch!(options, :build_mode)),
         {:ok, source_revision} <- validate_revision(Keyword.fetch!(options, :source_revision)),
         {:ok, rss_idle_seconds} <-
           validate_idle_seconds(Keyword.get(options, :rss_idle_seconds, 60)),
         {:ok, ready_label} <- validate_label(:ready_label, Keyword.fetch!(options, :ready_label)),
         {:ok, action_label} <-
           validate_label(:action_label, Keyword.fetch!(options, :action_label)),
         {:ok, response_before} <-
           validate_response(:response_before, Keyword.fetch!(options, :response_before)),
         {:ok, response_after} <-
           validate_response(:response_after, Keyword.fetch!(options, :response_after)),
         {:ok, state_semantics} <-
           validate_state_semantics(Keyword.fetch!(options, :state_semantics)),
         {:ok, timeout_seconds} <-
           validate_timeout(Keyword.get(options, :timeout_seconds, @default_timeout)),
         {:ok, executables} <- comparison_executables(executable_lookup),
         {:ok, identity_a} <- identity_reader.(artifact_a),
         {:ok, identity_b} <- identity_reader.(artifact_b),
         :ok <- validate_artifact_pair(identity_a, identity_b, artifact_a, artifact_b, app_id) do
      baseline_args = fn artifact, output ->
        [
          "--os",
          "ios",
          "--device",
          device,
          "--artifact",
          artifact,
          "--app-id",
          app_id,
          "--build-mode",
          Atom.to_string(build_mode),
          "--source-revision",
          source_revision,
          "--samples",
          "1",
          "--rss-idle-seconds",
          Integer.to_string(rss_idle_seconds),
          "--order",
          "initial-then-relaunch",
          "--output-dir",
          output,
          "--ready-label",
          ready_label,
          "--action-label",
          action_label,
          "--response-before",
          response_before,
          "--response-after",
          response_after,
          "--state-semantics",
          Atom.to_string(state_semantics),
          "--timeout-seconds",
          Integer.to_string(timeout_seconds),
          "--plan"
        ]
      end

      {output_a, output_b} = validation_output_paths(output_dir)

      with {:ok, baseline_a} <-
             Baseline.plan(baseline_args.(artifact_a, output_a), cwd, executable_lookup),
           {:ok, baseline_b} <-
             Baseline.plan(baseline_args.(artifact_b, output_b), cwd, executable_lookup) do
        {:ok,
         %{
           operation: :baseline_comparison,
           os: :ios,
           device: device,
           app_id: app_id,
           artifact_a: artifact_a,
           artifact_b: artifact_b,
           artifact_identity_a: identity_a,
           artifact_identity_b: identity_b,
           output_dir: output_dir,
           build_mode: build_mode,
           source_revision: source_revision,
           rss_idle_seconds: rss_idle_seconds,
           ready_label: ready_label,
           action_label: action_label,
           response_before: response_before,
           response_after: response_after,
           state_semantics: state_semantics,
           timeout_seconds: timeout_seconds,
           order: @order,
           baseline_a: baseline_a,
           baseline_b: baseline_b,
           cwd: Path.expand(cwd),
           executables: executables,
           plan_only: Keyword.get(options, :plan, false)
         }}
      end
    else
      {:error, _message} = error -> error
      _ -> {:error, "desktop.baseline.compare requires every documented iOS comparison input."}
    end
  rescue
    _ -> {:error, "desktop.baseline.compare could not validate the supplied comparison inputs."}
  end

  def plan(_, _, _, _), do: {:error, "Expected explicit iOS Simulator A/B comparison options."}

  def planned_result(plan) do
    now = DateTime.utc_now() |> DateTime.to_iso8601()

    result(plan, "planned", 0, now, now, 0, [], nil)
    |> update_in(["comparison", "summary", "status"], fn _ -> "not_run" end)
    |> Observation.attach()
  end

  def run(plan, runner \\ &CommandRunner.run_capture_bounded/4)

  def run(%{operation: :baseline_comparison} = plan, runner) when is_function(runner, 4) do
    started_at = DateTime.utc_now()
    started_mono = System.monotonic_time(:millisecond)

    case File.mkdir(plan.output_dir) do
      :ok ->
        {trials, status} = run_order(plan, runner)
        finished_at = DateTime.utc_now()
        duration = max(System.monotonic_time(:millisecond) - started_mono, 0)
        artifact_hashes = hashes_from_trials(trials)

        result =
          result(
            plan,
            status,
            if(status == "succeeded", do: 0, else: 1),
            DateTime.to_iso8601(started_at),
            DateTime.to_iso8601(finished_at),
            duration,
            trials,
            artifact_hashes
          )
          |> Observation.attach()

        write_result(plan.output_dir, result)
        result

      {:error, :eexist} ->
        error_result(plan, "Comparison output directory already exists; it was left untouched.")

      {:error, reason} ->
        error_result(
          plan,
          "Comparison output directory cannot be created safely (#{inspect(reason)})."
        )
    end
  rescue
    _ ->
      error_result(
        plan,
        "The comparison could not complete safely; inspect its per-trial baseline records."
      )
  end

  def run(_, _),
    do: {:error, "Expected a validated desktop.baseline.compare plan and command runner."}

  def error_result(message) when is_binary(message) do
    now = DateTime.utc_now() |> DateTime.to_iso8601()

    %{
      "schema_version" => 1,
      "operation" => "baseline.comparison",
      "target" => nil,
      "started_at" => now,
      "finished_at" => now,
      "duration_ms" => 0,
      "status" => "failed",
      "exit_code" => 1,
      "comparison" => %{"summary" => %{"status" => "incomplete"}, "trials" => []},
      "error" => message
    }
    |> Observation.attach()
  end

  defp run_order(plan, runner) do
    plan.order
    |> Enum.with_index(1)
    |> Enum.reduce_while({[], "succeeded"}, fn {variant, index}, {trials, _status} ->
      baseline_plan = baseline_plan(plan, variant, index)
      baseline_result = Baseline.run(baseline_plan, runner)
      trial = trial_record(variant, index, baseline_plan, baseline_result)
      next_trials = trials ++ [trial]

      if trial["status"] == "succeeded" do
        {:cont, {next_trials, "succeeded"}}
      else
        {:halt, {next_trials ++ not_run_trials(plan, index + 1), "failed"}}
      end
    end)
  end

  defp baseline_plan(plan, variant, index) do
    template = if variant == "A", do: plan.baseline_a, else: plan.baseline_b
    artifact = if variant == "A", do: plan.artifact_a, else: plan.artifact_b

    template
    |> Map.put(:artifact, artifact)
    |> Map.put(
      :output_dir,
      Path.join(
        plan.output_dir,
        "trial-#{String.pad_leading(Integer.to_string(index), 2, "0")}-#{String.downcase(variant)}"
      )
    )
    |> Map.put(:sample_count, 1)
    |> Map.put(:rss_idle_seconds, plan.rss_idle_seconds)
    |> Map.put(:plan_only, false)
  end

  defp trial_record(variant, index, baseline_plan, baseline_result) do
    baseline = baseline_result["baseline"] || %{}
    samples = baseline["samples"] || []
    app_memory = get_in(baseline, ["memory_rss", "app"]) || %{}
    verification = app_memory["identity_verification"] || %{"status" => "not_run"}
    steps = baseline_result["steps"] || []
    cleanup_step = Enum.find(steps, &(&1["name"] == "verify_target_bundle_absent_after_cleanup"))

    cleanup_status =
      if cleanup_step && cleanup_step["status"] == "succeeded",
        do: "confirmed",
        else: "failed_or_not_run"

    passed? =
      baseline_result["status"] == "succeeded" and
        length(samples) == 1 and
        get_in(List.first(samples) || %{}, ["launch_to_visible", "status"]) == "success" and
        get_in(List.first(samples) || %{}, ["liveview_event_round_trip", "status"]) == "success" and
        app_memory["status"] == "success" and verification["status"] == "success" and
        cleanup_status == "confirmed"

    %{
      "index" => index,
      "variant" => variant,
      "status" => if(passed?, do: "succeeded", else: "failed"),
      "baseline_record" =>
        Path.relative_to(
          Path.join(baseline_plan.output_dir, "baseline.json"),
          Path.dirname(Path.dirname(baseline_plan.output_dir))
        ),
      "baseline_status" => baseline_result["status"],
      "launch_to_visible_ms" => sample_metric(samples, "launch_to_visible"),
      "liveview_event_round_trip_ms" => sample_metric(samples, "liveview_event_round_trip"),
      "app_rss_bytes" => app_memory["rss_bytes"],
      "rss_idle_seconds" => app_memory["idle_seconds"],
      "rss_idle_definition" => app_memory["idle_definition"],
      "process_identity_verification" => verification,
      "cleanup_status" => cleanup_status,
      "artifact_sha256" => get_in(baseline, ["ownership", "artifact_sha256"])
    }
  end

  defp not_run_trials(plan, start_index) do
    plan.order
    |> Enum.with_index(1)
    |> Enum.drop(start_index - 1)
    |> Enum.map(fn {variant, index} ->
      %{
        "index" => index,
        "variant" => variant,
        "status" => "not_run",
        "baseline_record" => nil,
        "baseline_status" => "not_run",
        "launch_to_visible_ms" => nil,
        "liveview_event_round_trip_ms" => nil,
        "app_rss_bytes" => nil,
        "rss_idle_seconds" => nil,
        "rss_idle_definition" => "no_ui_input_after_launch; cpu_idle_not_established",
        "process_identity_verification" => %{"status" => "not_run"},
        "cleanup_status" => "not_run",
        "artifact_sha256" => nil
      }
    end)
  end

  defp result(plan, status, exit_code, started_at, finished_at, duration, trials, artifact_hashes) do
    %{
      "schema_version" => 1,
      "operation" => "baseline.comparison",
      "target" => %{"os" => "ios", "device" => plan.device},
      "started_at" => started_at,
      "finished_at" => finished_at,
      "duration_ms" => duration,
      "status" => status,
      "exit_code" => exit_code,
      "comparison" => %{
        "app_id" => plan.app_id,
        "build_mode" => Atom.to_string(plan.build_mode),
        "source_revision" => plan.source_revision,
        "trial_order" => plan.order,
        "trials_per_variant" => @trials_per_variant,
        "rss_idle_seconds" => plan.rss_idle_seconds,
        "rss_idle_definition" => "no_ui_input_after_launch; cpu_idle_not_established",
        "xctest_probe" =>
          "XCTest launch and accessibility queries are part of launch timing; this is not an uninstrumented launch.",
        "webkit_memory" => "not_attributed; app RSS excludes WebKit process memory",
        "os_cache_note" => "Simulator and host OS caches are not cleared between trials.",
        "native_artifacts_required_equal" => %{
          "bundle_id" => true,
          "bundle_executable_name" => true,
          "bundle_executable_sha256" => true
        },
        "artifacts" => %{
          "A" => Map.put(plan.artifact_identity_a, "path", plan.artifact_a),
          "B" => Map.put(plan.artifact_identity_b, "path", plan.artifact_b)
        },
        "artifact_sha256_by_variant" => artifact_hashes,
        "trials" => trials,
        "summary" => if(status == "planned", do: %{"status" => "not_run"}, else: summary(trials))
      },
      "error" =>
        if(status in ["succeeded", "planned"],
          do: nil,
          else: "One or more trials did not meet all UI, RSS identity, and cleanup checks."
        )
    }
  end

  defp summary(trials) do
    complete? =
      length(trials) == length(@order) and Enum.all?(trials, &(&1["status"] == "succeeded"))

    if complete? do
      a = Enum.filter(trials, &(&1["variant"] == "A"))
      b = Enum.filter(trials, &(&1["variant"] == "B"))
      launch_a = median(Enum.map(a, & &1["launch_to_visible_ms"]))
      launch_b = median(Enum.map(b, & &1["launch_to_visible_ms"]))
      rss_a = median(Enum.map(a, & &1["app_rss_bytes"]))
      rss_b = median(Enum.map(b, & &1["app_rss_bytes"]))

      %{
        "status" => "complete",
        "launch_to_visible_ms_median" => %{
          "A" => launch_a,
          "B" => launch_b,
          "B_minus_A" => launch_b - launch_a
        },
        "app_rss_bytes_median" => %{"A" => rss_a, "B" => rss_b, "B_minus_A" => rss_b - rss_a},
        "liveview_event_round_trip_ms_median" => %{
          "A" => median(Enum.map(a, & &1["liveview_event_round_trip_ms"])),
          "B" => median(Enum.map(b, & &1["liveview_event_round_trip_ms"]))
        }
      }
    else
      %{
        "status" => "incomplete",
        "launch_to_visible_ms_median" => nil,
        "app_rss_bytes_median" => nil
      }
    end
  end

  defp median(values) do
    sorted = Enum.sort(values)
    count = length(sorted)

    if rem(count, 2) == 1 do
      Enum.at(sorted, div(count, 2))
    else
      (Enum.at(sorted, div(count, 2) - 1) + Enum.at(sorted, div(count, 2))) / 2
    end
  end

  defp sample_metric([sample], metric), do: get_in(sample, [metric, "duration_ms"])
  defp sample_metric(_, _), do: nil

  defp hashes_from_trials(trials) do
    Enum.reduce(trials, %{"A" => [], "B" => []}, fn trial, acc ->
      case trial["artifact_sha256"] do
        hash when is_binary(hash) -> Map.update!(acc, trial["variant"], &(&1 ++ [hash]))
        _ -> acc
      end
    end)
    |> Map.new(fn {variant, hashes} -> {variant, Enum.uniq(hashes)} end)
  end

  defp validate_artifact_pair(a, b, path_a, path_b, app_id) do
    cond do
      a["bundle_id"] != app_id or b["bundle_id"] != app_id ->
        {:error, "Both .app artifacts must have the exact requested bundle identifier."}

      a["executable"] != b["executable"] ->
        {:error, "A/B .app artifacts must use the same native executable name."}

      a["executable_sha256"] != b["executable_sha256"] ->
        {:error,
         "A/B native executable hashes differ; the comparison would change more than the Phoenix package."}

      a["app_zip_sha256"] == b["app_zip_sha256"] ->
        {:error, "A/B app.zip hashes match; no package dependency delta is available to compare."}

      path_a == path_b ->
        {:error, "A and B must be separate .app artifact paths."}

      true ->
        :ok
    end
  end

  defp read_artifact_identity(path) do
    plist = Path.join(path, "Info.plist")
    plutil = System.find_executable("plutil") || "/usr/bin/plutil"

    with {:ok, bundle_id} <- plist_value(plutil, plist, "CFBundleIdentifier"),
         {:ok, executable} <- plist_value(plutil, plist, "CFBundleExecutable"),
         executable_path = Path.join(path, executable),
         true <- File.regular?(executable_path),
         {:ok, executable_hash} <- hash_file(executable_path),
         [app_zip] <- Path.wildcard(Path.join([path, "**", "app.zip"])),
         {:ok, app_zip_hash} <- hash_file(app_zip) do
      {:ok,
       %{
         "bundle_id" => bundle_id,
         "executable" => executable,
         "executable_sha256" => executable_hash,
         "app_zip_sha256" => app_zip_hash,
         "app_zip_size_bytes" => File.stat!(app_zip).size
       }}
    else
      _ ->
        {:error,
         "Could not verify bundle identity, native executable, and app.zip in both artifacts."}
    end
  rescue
    _ ->
      {:error,
       "Could not verify bundle identity, native executable, and app.zip in both artifacts."}
  end

  defp plist_value(plutil, plist, key) do
    case System.cmd(plutil, ["-extract", key, "raw", "-o", "-", plist], stderr_to_stdout: true) do
      {value, 0} -> {:ok, String.trim(value)}
      _ -> {:error, :invalid_plist}
    end
  end

  defp hash_file(path) do
    context = :crypto.hash_init(:sha256)

    digest =
      path
      |> File.stream!([], 1_048_576)
      |> Enum.reduce(context, &:crypto.hash_update(&2, &1))
      |> :crypto.hash_final()

    {:ok, Base.encode16(digest, case: :lower)}
  rescue
    _ -> {:error, :hash_failed}
  end

  defp validate_options(args, options, positional, invalid) do
    known = [
      "--os",
      "--device",
      "--artifact-a",
      "--artifact-b",
      "--app-id",
      "--build-mode",
      "--source-revision",
      "--output-dir",
      "--rss-idle-seconds",
      "--ready-label",
      "--action-label",
      "--response-before",
      "--response-after",
      "--state-semantics",
      "--timeout-seconds",
      "--plan"
    ]

    required = [
      :os,
      :device,
      :artifact_a,
      :artifact_b,
      :app_id,
      :build_mode,
      :source_revision,
      :output_dir,
      :ready_label,
      :action_label,
      :response_before,
      :response_after,
      :state_semantics
    ]

    cond do
      invalid != [] ->
        {:error, "Unsupported desktop.baseline.compare option."}

      positional != [] ->
        {:error, "desktop.baseline.compare does not accept positional arguments."}

      Enum.any?(known, &duplicate_option?(args, &1)) ->
        {:error, "Specify each comparison option at most once."}

      Enum.any?(required, &(not Keyword.has_key?(options, &1))) ->
        {:error,
         "desktop.baseline.compare requires all documented measurement inputs explicitly."}

      Keyword.has_key?(options, :plan) and Keyword.get(options, :plan) not in [true, false] ->
        {:error, "Invalid plan option."}

      true ->
        :ok
    end
  end

  defp duplicate_option?(args, option),
    do: Enum.count(args, &(&1 == option or String.starts_with?(&1, option <> "="))) > 1

  defp validate_device(value),
    do:
      if(Regex.match?(@device, value),
        do: {:ok, String.upcase(value)},
        else: {:error, "--device must be an iOS Simulator UDID."}
      )

  defp validate_app_id(value),
    do:
      if(Regex.match?(@bundle_id, value),
        do: {:ok, value},
        else: {:error, "--app-id must be a dotted bundle identifier."}
      )

  defp validate_artifact(value, cwd) do
    path = Path.expand(value, cwd)

    if String.ends_with?(path, ".app") and File.dir?(path) and
         File.regular?(Path.join(path, "Info.plist")),
       do: {:ok, path},
       else: {:error, "A/B artifacts must be existing .app directories with Info.plist."}
  end

  defp validate_output_dir(value, cwd) do
    path = Path.expand(value, cwd)
    parent = Path.dirname(path)

    cond do
      path == parent -> {:error, "--output-dir must name a new child directory."}
      not File.dir?(parent) -> {:error, "The --output-dir parent directory must already exist."}
      File.exists?(path) -> {:error, "The --output-dir path already exists."}
      true -> {:ok, path}
    end
  end

  defp validate_build_mode("release"), do: {:ok, :release}

  defp validate_build_mode(_),
    do: {:error, "--build-mode must be release for this controlled package comparison."}

  defp validate_revision(value),
    do:
      if(Regex.match?(@revision, value),
        do: {:ok, value},
        else: {:error, "--source-revision must be a short/full commit hash or uncommitted."}
      )

  defp validate_idle_seconds(value) when is_integer(value) and value in 1..600, do: {:ok, value}
  defp validate_idle_seconds(_), do: {:error, "--rss-idle-seconds must be between 1 and 600."}

  defp validate_label(_key, value),
    do:
      if(Regex.match?(@label, value),
        do: {:ok, value},
        else:
          {:error,
           "UI labels must use ASCII letters, digits, spaces, dot, underscore, or hyphen."}
      )

  defp validate_response(_key, value),
    do:
      if(Regex.match?(@response, value),
        do: {:ok, value},
        else: {:error, "UI response labels must be numeric."}
      )

  defp validate_state_semantics("not_measured"), do: {:ok, :not_measured}
  defp validate_state_semantics(_), do: {:error, "--state-semantics must be not_measured."}
  defp validate_timeout(value) when is_integer(value) and value in 30..1800, do: {:ok, value}
  defp validate_timeout(_), do: {:error, "--timeout-seconds must be between 30 and 1800."}

  defp comparison_executables(lookup) do
    required = %{plutil: lookup.("plutil") || "/usr/bin/plutil"}
    {:ok, required}
  end

  defp validation_output_paths(output_dir) do
    base = Path.basename(output_dir)
    parent = Path.dirname(output_dir)
    nonce = System.unique_integer([:positive])

    {Path.join(parent, ".#{base}-validate-a-#{nonce}"),
     Path.join(parent, ".#{base}-validate-b-#{nonce}")}
  end

  defp error_result(plan, message) do
    now = DateTime.utc_now() |> DateTime.to_iso8601()

    result(plan, "failed", 1, now, now, 0, [], %{})
    |> Map.put("target", %{"os" => "ios", "device" => plan.device})
    |> Map.put("error", message)
    |> Observation.attach()
  end

  defp write_result(output_dir, result) do
    json = :json.encode(result) |> IO.iodata_to_binary()
    File.write!(Path.join(output_dir, "comparison.json"), json <> "\n", [:binary, :exclusive])
  end
end
