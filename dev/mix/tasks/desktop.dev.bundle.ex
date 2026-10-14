defmodule Mix.Tasks.Desktop.Dev.Bundle do
  @moduledoc "Builds a development-only bundle of explicitly allowlisted BEAM modules."
  use Mix.Task

  @requirements ["app.config"]
  @shortdoc "Build a separate development BEAM bundle."

  alias DesktopSetup.Devex.DevBundle

  @impl Mix.Task
  def run(args) do
    case build(args) do
      {:ok, result} ->
        encode(result)

      {:error, message} ->
        encode(%{
          "schema_version" => 1,
          "operation" => "dev.bundle",
          "status" => "blocked",
          "exit_code" => 2,
          "artifact_ref" => :null,
          "steps" => [],
          "error" => message
        })

        Mix.raise("desktop.dev.bundle blocked (exit code 2).")
    end
  end

  def build(args) when is_list(args) do
    {options, positional, invalid} =
      OptionParser.parse(args,
        strict: [
          os: :string,
          target_arch: :string,
          app_id: :string,
          module: :keep,
          plan: :boolean
        ]
      )

    modules = Keyword.get_values(options, :module) |> Enum.map(&DevBundle.normalize_module/1)
    app_id = options[:app_id]

    with :ok <- dev_environment(),
         :ok <- valid_options(options, positional, invalid, modules),
         {:ok, os} <- selected_os(options[:os]),
         {:ok, target_arch} <- selected_target_arch(os, options[:target_arch]),
         :ok <- valid_app_id(app_id),
         {:ok, allowlist} <- project_allowlist(),
         :ok <- modules_in_allowlist(modules, allowlist) do
      if Keyword.get(options, :plan, false) do
        {:ok, planned(os, target_arch, app_id, modules)}
      else
        build_bundle(os, target_arch, app_id, modules, allowlist)
      end
    end
  rescue
    _ -> {:error, "Development bundle could not be built safely."}
  end

  def build(_), do: {:error, "Invalid development bundle arguments."}

  defp build_bundle(os, target_arch, app_id, modules, allowlist) do
    Mix.Task.run("compile", ["--force"])
    project = Mix.Project.config()
    project_root = project_root()
    compile_path = Mix.Project.compile_path()

    with {:ok, beam_modules} <- load_beams(modules, compile_path, allowlist),
         {:ok, attrs} <-
           identity(project, project_root, os, target_arch, app_id, modules, beam_modules),
         {:ok, prepared} <- DevBundle.prepare(attrs) do
      output =
        Path.join([
          Mix.Project.build_path(),
          Atom.to_string(Mix.env()),
          "desktop_dev",
          "bundles",
          Atom.to_string(os),
          target_arch,
          prepared.manifest["bundle_id"]
        ])

      case DevBundle.write(output, attrs) do
        {:ok, bundle} ->
          {:ok,
           %{
             "schema_version" => 1,
             "operation" => "dev.bundle",
             "status" => "succeeded",
             "exit_code" => 0,
             "artifact_ref" => %{
               "path" => bundle.path,
               "bundle_id" => bundle.manifest["bundle_id"],
               "hash_status" => "verified",
               "payload_size_bytes" => bundle.manifest["total_payload_bytes"]
             },
             "environment" => "dev",
             "module_count" => length(modules),
             "modules" =>
               Enum.map(
                 bundle.manifest["modules"],
                 &Map.take(&1, ["name", "sha256", "size_bytes"])
               ),
             "reused_existing_bundle" => bundle.reused,
             "error" => :null
           }}

        {:error, _reason} ->
          {:error,
           "Bundle output already exists with different content or could not be written safely."}
      end
    else
      {:error, :module_not_allowlisted_or_invalid} ->
        {:error,
         "Every selected module must be in :desktop_dev_reload_modules and compiled in MIX_ENV=dev."}

      {:error, _reason} ->
        {:error, "Development module bundle validation failed."}
    end
  end

  defp load_beams(modules, compile_path, allowlist) do
    Enum.reduce_while(modules, {:ok, []}, fn name, {:ok, acc} ->
      path = Path.join(compile_path, "Elixir." <> name <> ".beam")

      case {name in allowlist, File.lstat(path)} do
        {true, {:ok, %{type: :regular, size: size}}} ->
          if size > 0 and size <= DevBundle.max_module_bytes() do
            case File.read(path) do
              {:ok, beam} -> {:cont, {:ok, [%{name: name, beam: beam} | acc]}}
              _ -> {:halt, {:error, :module_not_allowlisted_or_invalid}}
            end
          else
            {:halt, {:error, :module_not_allowlisted_or_invalid}}
          end

        _ ->
          {:halt, {:error, :module_not_allowlisted_or_invalid}}
      end
    end)
    |> case do
      {:ok, entries} -> {:ok, Enum.reverse(entries)}
      error -> error
    end
  end

  defp identity(project, root, os, target_arch, app_id, modules, beam_modules) do
    allowlist = Enum.map(modules, &DevBundle.normalize_module/1)
    module_entries = Enum.map(beam_modules, &Map.new([{:name, &1.name}, {:beam, &1.beam}]))

    attrs = %{
      environment: Mix.env(),
      app_id: app_id,
      os: os,
      target_arch: target_arch,
      app: project[:app],
      app_version: project[:version] || "unknown",
      source_revision: source_revision(root),
      mix_exs_sha256: hash_file(Path.join(root, "mix.exs")),
      mix_lock_sha256: optional_hash_file(Path.join(root, "mix.lock")),
      elixir_version: System.version(),
      otp_release: System.otp_release(),
      erts_version: :erlang.system_info(:version) |> List.to_string(),
      allowlist: allowlist,
      modules: module_entries
    }

    {:ok, attrs}
  end

  defp project_allowlist do
    app = Mix.Project.config()[:app]
    configured = Application.get_env(app, :desktop_dev_reload_modules, [])

    if is_list(configured) and configured != [] and
         Enum.all?(configured, &(is_atom(&1) or is_binary(&1))) do
      {:ok, Enum.map(configured, &DevBundle.normalize_module/1)}
    else
      {:error,
       "Configure a non-empty dev-only :desktop_dev_reload_modules allowlist in config/dev.exs."}
    end
  end

  defp modules_in_allowlist(modules, allowlist) do
    cond do
      modules == [] ->
        {:error, "At least one --module is required."}

      length(Enum.uniq(modules)) != length(modules) ->
        {:error, "Duplicate --module values are not allowed."}

      not Enum.all?(modules, &(&1 in allowlist)) ->
        {:error, "Selected modules are outside :desktop_dev_reload_modules."}

      true ->
        :ok
    end
  end

  defp valid_options(_options, positional, invalid, _modules)
       when positional != [] or invalid != [],
       do: {:error, "Unknown option or unexpected positional argument."}

  defp valid_options(options, _positional, _invalid, _modules) do
    duplicate_keys =
      options
      |> Keyword.keys()
      |> Enum.frequencies()
      |> Enum.filter(fn {_key, count} -> count > 1 end)

    if duplicate_keys == [], do: :ok, else: {:error, "Duplicate option."}
  end

  defp dev_environment do
    if Mix.env() == :dev,
      do: :ok,
      else: {:error, "Development bundle generation requires MIX_ENV=dev."}
  end

  defp selected_os("ios"), do: {:ok, :ios}
  defp selected_os("android"), do: {:ok, :android}
  defp selected_os(_), do: {:error, "Expected --os ios|android."}

  defp selected_target_arch(:ios, value)
       when value in ["ios-simulator-arm64", "ios-simulator-x86_64", "ios-device-arm64"],
       do: {:ok, value}

  defp selected_target_arch(:android, value)
       when value in ["android-arm64-v8a", "android-armeabi-v7a", "android-x86_64"],
       do: {:ok, value}

  defp selected_target_arch(_, _),
    do: {:error, "Expected a supported --target-arch for the selected OS."}

  defp valid_app_id(value) when is_binary(value) do
    if Regex.match?(~r/\A[A-Za-z0-9-]+(?:\.[A-Za-z0-9-]+)+\z/, value),
      do: :ok,
      else: {:error, "A valid --app-id is required."}
  end

  defp valid_app_id(_), do: {:error, "A valid --app-id is required."}

  defp planned(os, target_arch, app_id, modules) do
    now = DateTime.utc_now() |> DateTime.to_iso8601()

    %{
      "schema_version" => 1,
      "operation" => "dev.bundle",
      "target" => %{"os" => Atom.to_string(os), "app_id" => app_id},
      "started_at" => now,
      "finished_at" => now,
      "duration_ms" => 0,
      "status" => "planned",
      "exit_code" => 0,
      "environment" => "dev",
      "commands" => [["mix", "compile", "--force"]],
      "modules" => modules,
      "target_arch" => target_arch,
      "output_root" => "_build/#{Mix.env()}/desktop_dev/bundles/#{os}/#{target_arch}",
      "artifact_ref" => :null,
      "steps" => [%{"name" => "compile_and_create_dev_bundle", "status" => "planned"}],
      "error" => :null
    }
  end

  defp project_root do
    Mix.Project.project_file() |> Path.dirname() |> Path.expand()
  end

  defp source_revision(root) do
    case System.cmd("git", ["rev-parse", "--verify", "HEAD"], cd: root, stderr_to_stdout: true) do
      {revision, 0} -> String.trim(revision)
      _ -> "unavailable"
    end
  rescue
    _ -> "unavailable"
  end

  defp hash_file(path) do
    path |> File.read!() |> then(&:crypto.hash(:sha256, &1)) |> Base.encode16(case: :lower)
  end

  defp optional_hash_file(path) do
    case File.read(path) do
      {:ok, contents} -> :crypto.hash(:sha256, contents) |> Base.encode16(case: :lower)
      {:error, :enoent} -> nil
      {:error, _} -> nil
    end
  end

  defp encode(result) do
    result |> :json.encode() |> IO.iodata_to_binary() |> IO.puts()
  end
end
