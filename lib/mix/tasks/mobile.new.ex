defmodule Mix.Tasks.Mobile.New do
  @moduledoc """
  Create a Phoenix project and apply the elixir-mobile installer and native scaffolds.

  Usage: `mix mobile.new PATH [--os both|android|ios] [--database sqlite|none|turso] [--mobile-setup-path PATH] [--turso-ex-path PATH] [--no-mailer] [--no-dashboard]`

  Turso is currently iOS-only and requires `--turso-ex-path PATH` to a local,
  unpublished TursoEx checkout. It uses the official Rust Turso engine and does
  not create cloud credentials or fetch dependencies during generation.
  """
  use Mix.Task

  @shortdoc "Create a Phoenix app scaffold for elixir-mobile"

  @test_mix_executable_env "MOBILE_SETUP_NEW_TEST_MIX_EXECUTABLE"

  alias MobileSetup.New
  alias MobileSetup.Devex.Observation

  @impl Mix.Task
  def run(args), do: run_with_adapters(args, task_adapters())

  @doc false
  def run_from_archive(args, tooling_tag), do: run_with_adapters(args, %{}, tooling_tag)

  @doc false
  def run_with_adapters(args, adapters, tooling_tag \\ nil)
      when is_list(args) and is_map(adapters) do
    case execute(args, adapters, tooling_tag) do
      {:ok, plan} ->
        report_created(plan)
        :ok

      {:error, failure} ->
        Mix.raise(failure_message(failure))
    end
  end

  @doc false
  def execute(args, adapters \\ %{}, tooling_tag \\ nil)

  def execute(args, adapters, tooling_tag) when is_list(args) and is_map(adapters) do
    with {:ok, plan} <- New.plan(args),
         plan = Map.put(plan, :tooling_tag, tooling_tag),
         {:ok, mix_path} <- run_stage(:toolchain, adapters, &New.mix_executable/0, []),
         :ok <-
           run_stage(
             :generator_preflight,
             adapters,
             &check_phx_new/2,
             [mix_path, plan]
           ),
         :ok <-
           run_stage(
             :generator,
             adapters,
             &generate_project/2,
             [mix_path, plan]
           ),
         :ok <- run_stage(:runtime_profile, adapters, &write_runtime_profile/1, [plan]),
         :ok <- run_stage(:installer, adapters, &run_installer/1, [plan]),
         :ok <- run_stage(:native_scaffold, adapters, &run_native_scaffold/1, [plan]),
         :ok <- run_stage(:scaffold_validation, adapters, &run_native_validation/1, [plan]) do
      {:ok, plan}
    else
      {:error, %{stage: _stage} = failure} ->
        {:error, failure}

      {:error, message} when is_binary(message) ->
        {:error, stage_failure(:arguments, 2, message)}

      _ ->
        {:error, stage_failure(:planning, 2, "Could not prepare the requested scaffold safely.")}
    end
  rescue
    _ -> {:error, stage_failure(:planning, 2, "Could not prepare the requested scaffold safely.")}
  end

  def execute(_args, _adapters, _tooling_tag),
    do:
      {:error, stage_failure(:arguments, 2, "Expected a path and supported generation options.")}

  defp report_created(plan) do
    Mix.shell().info("elixir-mobile scaffold created at #{plan.target_path}.")

    Mix.shell().info(
      "Dependencies were not fetched. Next: cd #{plan.target_path} && mix deps.get && mix format"
    )

    cond do
      plan.mobile_setup_path ->
        Mix.shell().info(
          "The generated app uses the explicitly selected local mobile_setup checkout at #{plan.mobile_setup_path}."
        )

      plan.tooling_tag ->
        Mix.shell().info("The generated app uses MobileSetup tag #{plan.tooling_tag}.")

      true ->
        Mix.shell().info(
          "The default mobile_setup dependency uses public GitHub main; unpublished changes from this checkout are not available there yet."
        )

        Mix.shell().info(
          "To use the current local checkout in a new app, pass --mobile-setup-path /absolute/path/to/mobile_setup when running mix mobile.new."
        )
    end

    if plan.os in [:android, :both] do
      Mix.shell().info(
        "Stage the verified Android runtime before Gradle with mix mobile.setup.android --runtime-catalog PATH."
      )
    end

    if plan.os in [:ios, :both] do
      Mix.shell().info(
        "iOS Xcode project generation is deferred; after mix deps.get and installing XcodeGen, run mix mobile.setup.ios. Xcode resolves Swift packages when opening or building the project."
      )
    end
  end

  defp failure_message(failure) do
    "mix mobile.new failed at stage #{failure.stage} (stage exit #{failure.stage_exit_code}; Mix task exit #{failure.mix_exit_code}): #{failure.message}"
  end

  defp task_adapters do
    # Keep the subprocess seam available to host tests only; normal dev/prod task runs always resolve Mix from the active Elixir installation.
    case {Mix.env(), System.get_env(@test_mix_executable_env)} do
      {:test, path} when is_binary(path) ->
        %{toolchain: fn -> test_mix_executable(path) end}

      _ ->
        %{}
    end
  end

  defp test_mix_executable(path) do
    with true <- Path.type(path) == :absolute,
         {:ok, %{type: :regular, mode: mode}} <- File.stat(path),
         true <- Bitwise.band(mode, 0o111) > 0 do
      {:ok, path}
    else
      _ -> {:error, "The test-only Mix executable must be an absolute executable regular file."}
    end
  end

  defp stage_failure(stage, stage_exit_code, message) do
    %{
      stage: Atom.to_string(stage),
      stage_exit_code: normalize_exit_code(stage_exit_code),
      mix_exit_code: 1,
      message: safe_message(message)
    }
  end

  defp run_stage(stage, adapters, default_callback, args) do
    callback = Map.get(adapters, stage, default_callback)

    case safe_apply(callback, args) do
      :ok ->
        :ok

      {:ok, value} ->
        {:ok, value}

      {:error, exit_code, message} when is_integer(exit_code) ->
        {:error, stage_failure(stage, exit_code, message)}

      {:error, message} when is_binary(message) ->
        {:error, stage_failure(stage, 1, message)}

      _ ->
        {:error, stage_failure(stage, 1, "Stage returned an invalid result.")}
    end
  rescue
    _ -> {:error, stage_failure(stage, 1, "Stage raised before it could complete.")}
  catch
    _, _ -> {:error, stage_failure(stage, 1, "Stage failed before it could complete.")}
  end

  defp safe_apply(callback, args) when is_function(callback), do: apply(callback, args)
  defp safe_apply(_, _), do: {:error, "Stage adapter is unavailable."}

  defp normalize_exit_code(code) when is_integer(code) and code >= 0, do: code
  defp normalize_exit_code(_), do: 1

  defp safe_message(message) when is_binary(message) do
    message
    |> Observation.sanitize_error()
    |> truncate_message()
  end

  defp safe_message(_), do: "Stage failed without a safe message."

  defp truncate_message(message) when byte_size(message) <= 4096, do: message
  defp truncate_message(message), do: binary_part(message, 0, 4096)

  defp check_phx_new(mix_path, plan) do
    case run_mix(mix_path, ["help", "phx.new"], Path.dirname(plan.target_path)) do
      {help, 0} ->
        New.validate_generator_help(help, plan.database, plan.generator_flags)

      {_output, status} ->
        {:error, normalize_exit_code(status),
         "The locally installed phx_new task is unavailable; install it explicitly before using mix mobile.new."}
    end
  rescue
    _ -> {:error, 1, "Could not check the locally installed phx_new task; no files were created."}
  end

  defp generate_project(mix_path, plan) do
    case run_mix(mix_path, New.generator_args(plan), Path.dirname(plan.target_path)) do
      {output, 0} ->
        if output != "", do: IO.write(output)

        if phoenix_project?(plan) do
          case New.reconcile_optional_component_routes(plan.target_path, plan.generator_flags) do
            :ok -> :ok
            {:error, message} -> {:error, 1, message}
          end
        else
          {:error, 1,
           "phx.new returned success but its expected project files are missing; no desktop setup was applied. Inspect the incomplete directory at #{plan.target_path}."}
        end

      {_output, status} ->
        {:error, normalize_exit_code(status),
         "phx.new failed with exit status #{status}; no desktop setup was applied. Inspect or remove the incomplete directory at #{plan.target_path}."}
    end
  rescue
    error ->
      {:error, 1,
       "phx.new could not complete: #{Exception.message(error)}. No desktop setup was applied; inspect the destination before retrying."}
  end

  defp run_installer(plan) do
    database = if plan.database == :none, do: "none", else: Atom.to_string(plan.database)

    installer_args =
      ["--skip-deps", "--skip-format", "--defer-success", "--database", database]
      |> maybe_append_turso_path(plan)

    result =
      File.cd!(plan.target_path, fn ->
        Mix.Tasks.Mobile.Install.run(installer_args)
        ensure_tooling_dependency!(plan)
      end)

    case result do
      :ok ->
        :ok

      _ ->
        {:error, 1,
         "elixir-mobile installer returned an unexpected result at #{plan.target_path}."}
    end
  rescue
    error ->
      {:error, 1,
       "elixir-mobile installer failed: #{Exception.message(error)}. The generated directory may be incomplete at #{plan.target_path}."}
  catch
    kind, _reason ->
      {:error, 1,
       "elixir-mobile installer failed (#{kind}). The generated directory may be incomplete at #{plan.target_path}."}
  end

  defp maybe_append_turso_path(args, %{database: :turso, turso_ex_path: path}) do
    args ++ ["--turso-ex-path", path]
  end

  defp maybe_append_turso_path(args, _plan), do: args

  defp run_native_scaffold(plan) do
    case File.cd!(plan.target_path, fn -> setup_native_projects(plan.os) end) do
      :ok -> :ok
      _ -> {:error, 1, "Native scaffold returned an unexpected result at #{plan.target_path}."}
    end
  rescue
    error ->
      {:error, 1,
       "Native scaffold failed: #{Exception.message(error)}. The generated directory may be incomplete at #{plan.target_path}."}
  catch
    kind, _reason ->
      {:error, 1,
       "Native scaffold failed (#{kind}). The generated directory may be incomplete at #{plan.target_path}."}
  end

  defp run_native_validation(plan) do
    case File.cd!(plan.target_path, fn -> validate_native_projects(plan.os) end) do
      :ok ->
        :ok

      _ ->
        {:error, 1,
         "Native scaffold validation returned an unexpected result at #{plan.target_path}."}
    end
  rescue
    error ->
      {:error, 1,
       "Native scaffold validation failed: #{Exception.message(error)}. Inspect #{plan.target_path}."}
  catch
    kind, _reason ->
      {:error, 1, "Native scaffold validation failed (#{kind}). Inspect #{plan.target_path}."}
  end

  defp write_runtime_profile(plan) do
    path = Path.join(plan.target_path, ".desktop-runtime-profile")

    case File.write(path, New.runtime_profile_contents(plan), [:exclusive]) do
      :ok ->
        :ok

      {:error, reason} ->
        {:error, 1,
         "Could not record the generated runtime profile (#{reason}). Inspect #{plan.target_path}."}
    end
  end

  defp setup_native_projects(os) when os in [:ios, :both] do
    Mix.Tasks.Mobile.Setup.Ios.run(["--scaffold-only"])
    if os == :both, do: Mix.Tasks.Mobile.Setup.Android.run(["--scaffold-only"])
    :ok
  end

  defp setup_native_projects(:android) do
    Mix.Tasks.Mobile.Setup.Android.run(["--scaffold-only"])
    :ok
  end

  defp validate_native_projects(os) when os in [:ios, :both] do
    ios_root = Path.join(File.cwd!(), "native/ios")

    cond do
      not MobileSetup.IosScaffold.marker?(ios_root) ->
        raise "iOS scaffold is incomplete (mobile_setup ownership marker is missing)"

      not File.regular?(Path.join(ios_root, "project.yml")) ->
        raise "iOS scaffold is incomplete (native/ios/project.yml is missing)"

      Path.wildcard(Path.join(ios_root, "**/Bridge.swift")) == [] ->
        raise "iOS scaffold is incomplete (Bridge.swift is missing)"

      true ->
        if os == :both, do: validate_android_project()
        :ok
    end
  end

  defp validate_native_projects(:android), do: validate_android_project()

  defp validate_android_project do
    android_root = Path.join(File.cwd!(), "native/android")

    unless File.regular?(Path.join(android_root, "app/src/main/cpp/native-lib.cpp")) and
             Path.wildcard(Path.join(android_root, "app/src/main/java/**/MainActivity.kt")) != [] do
      raise "Android scaffold is incomplete (native Android entry files are missing)"
    end

    :ok
  end

  defp phoenix_project?(plan) do
    File.regular?(Path.join(plan.target_path, "mix.exs")) and
      File.regular?(Path.join(plan.target_path, "config/config.exs")) and
      File.regular?(Path.join(plan.target_path, "lib/#{plan.app}.ex"))
  end

  defp ensure_tooling_dependency!(plan) do
    mix_path = Path.join(File.cwd!(), "mix.exs")
    contents = File.read!(mix_path)

    case New.ensure_tooling_dependency(contents,
           mobile_setup_path: plan.mobile_setup_path,
           target_path: plan.target_path,
           tooling_tag: plan.tooling_tag
         ) do
      {:ok, updated} -> File.write!(mix_path, updated)
      {:error, reason} -> raise reason
    end
  end

  defp run_mix(mix_path, args, cwd) do
    System.cmd(mix_path, args,
      cd: cwd,
      env: New.mix_env(mix_path),
      stderr_to_stdout: true
    )
  end
end
