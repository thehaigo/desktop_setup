defmodule DesktopSetup.Devex.RuntimeStatus do
  @moduledoc """
  Captures a deliberately small status document from the running BEAM.

  App build/profile values must be compiled into the dev-only application config
  under `:desktop_devex_status`. OTP, ERTS, Elixir, and the loaded-module count
  are read from the live VM. It never enumerates individual processes or reads
  environment variables, cookies, application data, or user state.
  """

  @config_keys ~w(app_id target_arch app_build_id runtime_profile status_module_allowlist)a
  @target_keys ~w(app_id os device)
  @identity_keys ~w(app_id os target_arch otp_release erts_version elixir_version)
  @snapshot_keys ~w(target target_build_id runtime_identity runtime_status vm_metrics allowed_modules loaded_module_hashes)
  @status_keys ~w(app_version app_build_id runtime_profile loaded_module_count)
  @profile_keys ~w(database nifs)
  @vm_metric_keys ~w(memory_bytes process_count process_limit schedulers capture_duration_us)
  @memory_keys ~w(total processes)
  @scheduler_keys ~w(normal_total normal_online dirty_cpu_total dirty_cpu_online dirty_io_total)
  @app_id ~r/\A[A-Za-z0-9-]+(?:\.[A-Za-z0-9-]+)+\z/
  @module_name ~r/\A[A-Z][A-Za-z0-9_]*(?:\.[A-Z][A-Za-z0-9_]*)*\z/
  @digest ~r/\A[0-9a-f]{64}\z/
  @safe_text ~r/\A[^\r\n\x00]{1,128}\z/
  @max_loaded_modules 1_000_000
  @max_allowed_modules 64
  @max_module_bytes 4 * 1024 * 1024
  @max_json_integer 9_007_199_254_740_991
  @max_process_count 1_000_000
  @max_process_limit 10_000_000
  @max_scheduler_count 4_096
  @max_capture_duration_us 60_000_000

  @doc "Captures status from `app` using its explicit dev-only status config."
  def capture(app, target) when is_atom(app) and is_map(target) do
    capture(app, target, Application.get_env(app, :desktop_devex_status))
  end

  def capture(_, _), do: {:error, :runtime_status_unavailable}

  @doc "Captures status using a validated config supplied by a target-specific dev bundle."
  def capture(app, target, config) when is_atom(app) and is_map(target) do
    with {:ok, config} <- normalize_config(config),
         :ok <- validate_target(target),
         true <- config.app_id == target["app_id"],
         {:ok, app_version} <- app_version(app),
         {:ok, allowlist} <- normalize_allowlist(config.status_module_allowlist) do
      identity = %{
        "app_id" => config.app_id,
        "os" => target["os"],
        "target_arch" => config.target_arch,
        "otp_release" => System.otp_release(),
        "erts_version" => :erlang.system_info(:version) |> List.to_string(),
        "elixir_version" => System.version()
      }

      runtime_status = %{
        "app_version" => app_version,
        "app_build_id" => config.app_build_id,
        "runtime_profile" => config.runtime_profile,
        "loaded_module_count" => length(:code.all_loaded())
      }

      vm_metrics = capture_vm_metrics()
      loaded = loaded_modules()

      snapshot = %{
        "target" => target,
        "target_build_id" => config.app_build_id,
        "runtime_identity" => identity,
        "runtime_status" => runtime_status,
        "vm_metrics" => vm_metrics,
        "allowed_modules" => allowlist,
        "loaded_module_hashes" => loaded_module_hashes(allowlist, loaded)
      }

      if validate_snapshot(snapshot, target) == :ok,
        do: {:ok, snapshot},
        else: {:error, :invalid_runtime_snapshot}
    else
      false -> {:error, :target_mismatch}
      {:error, _reason} = error -> error
      _ -> {:error, :runtime_status_unavailable}
    end
  rescue
    _ -> {:error, :runtime_status_unavailable}
  catch
    _, _ -> {:error, :runtime_status_unavailable}
  end

  def capture(_, _, _), do: {:error, :runtime_status_unavailable}

  @doc "Validates the exact status allowlist before it crosses the adapter boundary."
  def validate_snapshot(snapshot, expected_target)
      when is_map(snapshot) and is_map(expected_target) do
    with true <- exact_keys?(snapshot, @snapshot_keys),
         :ok <- validate_target(expected_target),
         true <- snapshot["target"] == expected_target,
         true <- valid_digest?(snapshot["target_build_id"]),
         true <-
           snapshot["target_build_id"] == get_in(snapshot, ["runtime_status", "app_build_id"]),
         :ok <- validate_identity(snapshot["runtime_identity"], expected_target),
         :ok <- validate_runtime_status(snapshot["runtime_status"]),
         :ok <- validate_vm_metrics(snapshot["vm_metrics"]),
         {:ok, modules} <- normalize_allowlist(snapshot["allowed_modules"]),
         true <- modules == snapshot["allowed_modules"],
         :ok <- validate_loaded_hashes(snapshot["loaded_module_hashes"], modules) do
      :ok
    else
      _ -> {:error, :invalid_runtime_snapshot}
    end
  rescue
    _ -> {:error, :invalid_runtime_snapshot}
  end

  def validate_snapshot(_, _), do: {:error, :invalid_runtime_snapshot}

  @doc "Validates and normalizes the fixed read-only VM metric allowlist."
  def normalize_vm_metrics(metrics) when is_map(metrics) do
    memory = metrics["memory_bytes"]
    schedulers = metrics["schedulers"]

    with true <- exact_keys?(metrics, @vm_metric_keys),
         true <- exact_keys?(memory, @memory_keys),
         true <- exact_keys?(schedulers, @scheduler_keys),
         true <- bounded_integer?(memory["total"], 0, @max_json_integer),
         true <- bounded_integer?(memory["processes"], 0, @max_json_integer),
         true <- bounded_integer?(metrics["process_count"], 1, @max_process_count),
         true <- bounded_integer?(metrics["process_limit"], 1, @max_process_limit),
         true <- metrics["process_count"] <= metrics["process_limit"],
         true <- bounded_integer?(metrics["capture_duration_us"], 0, @max_capture_duration_us),
         true <- bounded_integer?(schedulers["normal_total"], 1, @max_scheduler_count),
         true <- bounded_integer?(schedulers["normal_online"], 1, schedulers["normal_total"]),
         true <- bounded_integer?(schedulers["dirty_cpu_total"], 0, @max_scheduler_count),
         true <-
           bounded_integer?(schedulers["dirty_cpu_online"], 0, schedulers["dirty_cpu_total"]),
         true <- bounded_integer?(schedulers["dirty_io_total"], 0, @max_scheduler_count) do
      {:ok,
       %{
         "memory_bytes" => %{
           "total" => memory["total"],
           "processes" => memory["processes"]
         },
         "process_count" => metrics["process_count"],
         "process_limit" => metrics["process_limit"],
         "schedulers" => %{
           "normal_total" => schedulers["normal_total"],
           "normal_online" => schedulers["normal_online"],
           "dirty_cpu_total" => schedulers["dirty_cpu_total"],
           "dirty_cpu_online" => schedulers["dirty_cpu_online"],
           "dirty_io_total" => schedulers["dirty_io_total"]
         },
         "capture_duration_us" => metrics["capture_duration_us"]
       }}
    else
      _ -> {:error, :invalid_vm_metrics}
    end
  rescue
    _ -> {:error, :invalid_vm_metrics}
  end

  def normalize_vm_metrics(_), do: {:error, :invalid_vm_metrics}

  def validate_vm_metrics(metrics) do
    case normalize_vm_metrics(metrics) do
      {:ok, _normalized} -> :ok
      _ -> {:error, :invalid_vm_metrics}
    end
  end

  defp normalize_config(config) when is_list(config),
    do: config |> Map.new() |> normalize_config()

  defp normalize_config(config) when is_map(config) do
    if Enum.sort(Map.keys(config)) == Enum.sort(@config_keys) and
         is_binary(config.app_id) and Regex.match?(@app_id, config.app_id) and
         is_binary(config.target_arch) and
         Regex.match?(~r/\A[a-zA-Z0-9][a-zA-Z0-9._+-]{0,63}\z/, config.target_arch) and
         valid_digest?(config.app_build_id) and valid_profile?(config.runtime_profile) do
      {:ok, config}
    else
      {:error, :invalid_dev_status_config}
    end
  rescue
    _ -> {:error, :invalid_dev_status_config}
  end

  defp normalize_config(_), do: {:error, :invalid_dev_status_config}

  defp app_version(app) do
    case Application.spec(app, :vsn) do
      value when is_binary(value) and byte_size(value) in 1..128 ->
        {:ok, value}

      value when is_list(value) ->
        version = List.to_string(value)

        if Regex.match?(@safe_text, version),
          do: {:ok, version},
          else: {:error, :app_version_unavailable}

      _ ->
        {:error, :app_version_unavailable}
    end
  end

  defp validate_target(target) do
    if exact_keys?(target, @target_keys) and is_binary(target["app_id"]) and
         Regex.match?(@app_id, target["app_id"]) and target["os"] in ["ios", "android"] and
         is_binary(target["device"]) and byte_size(target["device"]) in 1..128 and
         Regex.match?(~r/\A[A-Za-z0-9][A-Za-z0-9._:-]{0,127}\z/, target["device"]) do
      :ok
    else
      {:error, :invalid_target}
    end
  end

  defp validate_identity(identity, target) when is_map(identity) do
    if exact_keys?(identity, @identity_keys) and identity["app_id"] == target["app_id"] and
         identity["os"] == target["os"] and
         Enum.all?(@identity_keys -- ~w(app_id os), fn key ->
           is_binary(identity[key]) and Regex.match?(@safe_text, identity[key])
         end) do
      :ok
    else
      {:error, :invalid_runtime_identity}
    end
  end

  defp validate_identity(_, _), do: {:error, :invalid_runtime_identity}

  defp capture_vm_metrics do
    started = System.monotonic_time()
    memory = :erlang.memory([:total, :processes]) |> Map.new()

    schedulers = %{
      "normal_total" => :erlang.system_info(:schedulers),
      "normal_online" => :erlang.system_info(:schedulers_online),
      "dirty_cpu_total" => :erlang.system_info(:dirty_cpu_schedulers),
      "dirty_cpu_online" => :erlang.system_info(:dirty_cpu_schedulers_online),
      "dirty_io_total" => :erlang.system_info(:dirty_io_schedulers)
    }

    count = :erlang.system_info(:process_count)
    limit = :erlang.system_info(:process_limit)
    elapsed = System.convert_time_unit(System.monotonic_time() - started, :native, :microsecond)

    metrics = %{
      "memory_bytes" => %{
        "total" => Map.fetch!(memory, :total),
        "processes" => Map.fetch!(memory, :processes)
      },
      "process_count" => count,
      "process_limit" => limit,
      "schedulers" => schedulers,
      "capture_duration_us" => elapsed
    }

    case normalize_vm_metrics(metrics) do
      {:ok, normalized} -> normalized
      _ -> raise ArgumentError, "vm_metrics_unavailable"
    end
  end

  defp bounded_integer?(value, minimum, maximum) do
    is_integer(value) and value >= minimum and value <= maximum
  end

  defp validate_runtime_status(status) when is_map(status) do
    with true <- exact_keys?(status, @status_keys),
         true <-
           is_binary(status["app_version"]) and Regex.match?(@safe_text, status["app_version"]),
         true <- valid_digest?(status["app_build_id"]),
         true <- valid_profile?(status["runtime_profile"]),
         true <-
           is_integer(status["loaded_module_count"]) and
             status["loaded_module_count"] in 0..@max_loaded_modules do
      :ok
    else
      _ -> {:error, :invalid_runtime_status}
    end
  end

  defp validate_runtime_status(_), do: {:error, :invalid_runtime_status}

  defp valid_profile?(profile) when is_map(profile) do
    exact_keys?(profile, @profile_keys) and
      profile["database"] in ["none", "sqlite", "postgresql"] and
      profile["nifs"] in ["none", "exqlite"]
  end

  defp valid_profile?(_), do: false

  defp normalize_allowlist(modules)
       when is_list(modules) and length(modules) <= @max_allowed_modules do
    names = Enum.map(modules, &normalize_module/1)

    if Enum.all?(names, &(is_binary(&1) and Regex.match?(@module_name, &1))) and
         length(Enum.uniq(names)) == length(names) do
      {:ok, Enum.sort(names)}
    else
      {:error, :invalid_module_allowlist}
    end
  end

  defp normalize_allowlist(_), do: {:error, :invalid_module_allowlist}

  defp normalize_module(module) when is_atom(module),
    do: module |> Atom.to_string() |> normalize_module()

  defp normalize_module("Elixir." <> module), do: module
  defp normalize_module(module) when is_binary(module), do: module
  defp normalize_module(_), do: nil

  defp loaded_modules do
    :code.all_loaded()
    |> Enum.reduce(%{}, fn {module, _path}, acc ->
      Map.put(acc, normalize_module(module), module)
    end)
  end

  defp loaded_module_hashes(allowlist, loaded) do
    Enum.reduce(allowlist, %{}, fn name, acc ->
      case Map.fetch(loaded, name) do
        {:ok, module} ->
          case :code.get_object_code(module) do
            {^module, beam, _path}
            when is_binary(beam) and byte_size(beam) in 1..@max_module_bytes ->
              Map.put(acc, name, sha256(beam))

            _ ->
              acc
          end

        :error ->
          acc
      end
    end)
  end

  defp validate_loaded_hashes(hashes, modules)
       when is_map(hashes) and map_size(hashes) <= @max_allowed_modules do
    if Enum.all?(hashes, fn {name, digest} -> name in modules and valid_digest?(digest) end),
      do: :ok,
      else: {:error, :invalid_loaded_module_hashes}
  end

  defp validate_loaded_hashes(_, _), do: {:error, :invalid_loaded_module_hashes}

  defp exact_keys?(map, keys) when is_map(map), do: Enum.sort(Map.keys(map)) == Enum.sort(keys)
  defp exact_keys?(_, _), do: false
  defp valid_digest?(value), do: is_binary(value) and Regex.match?(@digest, value)
  defp sha256(binary), do: :crypto.hash(:sha256, binary) |> Base.encode16(case: :lower)
end
