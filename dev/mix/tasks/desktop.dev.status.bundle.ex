defmodule Mix.Tasks.Desktop.Dev.Status.Bundle do
  @moduledoc "Builds a separate target-specific, status-only BEAM bundle."
  use Mix.Task

  @requirements ["app.config"]
  @shortdoc "Build a development-only BEAM status provider bundle."

  alias DesktopSetup.Devex.StatusDevBundle

  @impl Mix.Task
  def run(args) do
    case build(args) do
      {:ok, result} ->
        encode(result)

      {:error, message} ->
        encode(%{
          "schema_version" => 1,
          "operation" => "dev.status.bundle",
          "status" => "blocked",
          "exit_code" => 2,
          "artifact_ref" => :null,
          "error" => message
        })

        Mix.raise("desktop.dev.status.bundle blocked (exit code 2).")
    end
  end

  def build(args) when is_list(args) do
    {options, positional, invalid} =
      OptionParser.parse(args,
        strict: [os: :string, device: :string, app_id: :string, target_arch: :string]
      )

    with :ok <- dev_environment(),
         :ok <- valid_options(options, positional, invalid),
         {:ok, target} <- target(options),
         {:ok, attrs} <- bundle_attrs(target, options),
         {:ok, bundle_id} <- StatusDevBundle.bundle_id(attrs),
         output <- output_path(target, attrs.target_arch, bundle_id),
         {:ok, bundle} <- StatusDevBundle.build_in(output, attrs, Mix.Project.build_path()) do
      {:ok,
       %{
         "schema_version" => 1,
         "operation" => "dev.status.bundle",
         "status" => "succeeded",
         "exit_code" => 0,
         "environment" => "dev",
         "target" => target,
         "artifact_ref" => %{
           "path" => bundle.path,
           "bundle_id" => bundle.manifest["bundle_id"],
           "hash_status" => "verified",
           "module_count" => length(bundle.manifest["modules"])
         },
         "status_module_allowlist" => bundle.manifest["status_module_allowlist"],
         "reused_existing_bundle" => bundle.reused,
         "error" => :null
       }}
    else
      {:error, _reason} ->
        {:error,
         "Provide a valid dev-only :desktop_devex_status config and exact --os, --device, --app-id, and --target-arch values."}
    end
  rescue
    _ -> {:error, "Status bundle could not be built safely."}
  end

  def build(_), do: {:error, "Invalid status bundle arguments."}

  defp bundle_attrs(target, options) do
    app = Mix.Project.config()[:app]
    config = Application.get_env(app, :desktop_devex_status)
    config = if is_list(config), do: Map.new(config), else: config

    with true <- is_map(config),
         true <- config.app_id == target["app_id"],
         true <- config.target_arch == options[:target_arch],
         {:ok, profile} <- runtime_profile(config.runtime_profile) do
      {:ok,
       %{
         target: target,
         target_arch: options[:target_arch],
         app: app,
         app_version: Mix.Project.config()[:version] || "unknown",
         app_build_id: config.app_build_id,
         runtime_profile: profile,
         status_module_allowlist: config.status_module_allowlist
       }}
    else
      _ -> {:error, :invalid_status_config}
    end
  rescue
    _ -> {:error, :invalid_status_config}
  end

  defp runtime_profile(profile) when is_list(profile), do: runtime_profile(Map.new(profile))

  defp runtime_profile(profile) when is_map(profile) do
    {:ok,
     %{
       "database" => profile[:database] || profile["database"],
       "nifs" => profile[:nifs] || profile["nifs"]
     }}
  end

  defp runtime_profile(_), do: {:error, :invalid_runtime_profile}

  defp target(options) do
    os = options[:os]
    device = options[:device]
    app_id = options[:app_id]

    valid_device =
      case os do
        "ios" ->
          is_binary(device) and
            Regex.match?(
              ~r/\A[0-9A-Fa-f]{8}-[0-9A-Fa-f]{4}-[0-9A-Fa-f]{4}-[0-9A-Fa-f]{4}-[0-9A-Fa-f]{12}\z/,
              device
            )

        "android" ->
          is_binary(device) and Regex.match?(~r/\A[A-Za-z0-9][A-Za-z0-9._:-]{0,127}\z/, device)

        _ ->
          false
      end

    if valid_device and is_binary(app_id) and
         Regex.match?(~r/\A[A-Za-z0-9-]+(?:\.[A-Za-z0-9-]+)+\z/, app_id),
       do: {:ok, %{"os" => os, "device" => device, "app_id" => app_id}},
       else: {:error, :invalid_target}
  end

  defp valid_options(options, positional, invalid) do
    duplicate =
      Keyword.keys(options) |> Enum.frequencies() |> Enum.any?(fn {_key, count} -> count > 1 end)

    if positional == [] and invalid == [] and not duplicate,
      do: :ok,
      else: {:error, :invalid_options}
  end

  defp dev_environment do
    if Mix.env() == :dev, do: :ok, else: {:error, :dev_environment_required}
  end

  defp output_path(target, target_arch, bundle_id) do
    Path.join([
      Mix.Project.build_path(),
      Atom.to_string(Mix.env()),
      "desktop_dev",
      "status-bundles",
      target["os"],
      target_arch,
      bundle_id
    ])
  end

  defp encode(result), do: result |> :json.encode() |> IO.iodata_to_binary() |> IO.puts()
end
