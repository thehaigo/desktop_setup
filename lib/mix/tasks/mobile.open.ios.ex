defmodule Mix.Tasks.Mobile.Open.Ios do
  @moduledoc """
  Opens the generated iOS project in Xcode without building it.

      mix mobile.open.ios
      mix mobile.open.ios --project MyApp.xcodeproj

  Run from the app's Mix project. On macOS, the task opens the only
  generated project in `native/ios`, or the one named by `--project`.
  """

  use Mix.Task

  alias MobileSetup.IosScaffold

  @shortdoc "Open the app's iOS project in Xcode"

  @impl Mix.Task
  def run(args) do
    {options, positional, invalid} = OptionParser.parse(args, strict: [project: :string])

    if positional != [] or invalid != [] do
      Mix.raise("Usage: mix mobile.open.ios [--project MyApp.xcodeproj]")
    end

    unless :os.type() == {:unix, :darwin} do
      Mix.raise("mobile.open.ios requires macOS with Xcode installed.")
    end

    root = Mix.Project.project_file() |> Path.expand() |> Path.dirname()
    projects = root |> Path.join("native/ios") |> IosScaffold.xcode_projects()
    project = select_project!(projects, options[:project])

    case System.cmd("open", ["-b", "com.apple.dt.Xcode", project], stderr_to_stdout: true) do
      {_, 0} ->
        Mix.shell().info("Opened #{Path.relative_to(project, root)} in Xcode.")

      {output, status} ->
        Mix.raise(
          "Could not open #{Path.basename(project)} in Xcode (exit #{status}): #{String.trim(output)}"
        )
    end
  end

  defp select_project!([], _) do
    Mix.raise("No Xcode project found in native/ios. Run mix mobile.setup.ios first.")
  end

  defp select_project!([project], nil), do: project

  defp select_project!(projects, nil) do
    names = Enum.map_join(projects, ", ", &Path.basename/1)

    Mix.raise(
      "Multiple Xcode projects found: #{names}. Choose one with --project NAME.xcodeproj."
    )
  end

  defp select_project!(projects, name) do
    Enum.find(projects, &(Path.basename(&1) == name)) ||
      Mix.raise("No generated Xcode project named #{inspect(name)} in native/ios.")
  end
end
