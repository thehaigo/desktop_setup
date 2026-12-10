defmodule Mix.Tasks.Mobile.Open.Android do
  @shortdoc "Open the app's Android project in Android Studio"
  @moduledoc """
  Opens the generated Gradle project in Android Studio on macOS.

      mix mobile.open.android

  Run from the app's Mix project. Android Studio must be installed.
  This task does not stage the runtime, build the app, or start an emulator.
  """
  use Mix.Task

  @impl Mix.Task
  def run([]) do
    unless :os.type() == {:unix, :darwin} do
      Mix.raise("mobile.open.android requires macOS with Android Studio installed.")
    end

    root = Mix.Project.project_file() |> Path.expand() |> Path.dirname()
    project = Path.join(root, "native/android")

    unless Enum.any?(
             ~w(settings.gradle settings.gradle.kts),
             &File.regular?(Path.join(project, &1))
           ) do
      Mix.raise("No Gradle project found in native/android. Run mix mobile.setup.android first.")
    end

    case System.cmd("open", ["-b", "com.google.android.studio", project], stderr_to_stdout: true) do
      {_, 0} ->
        Mix.shell().info("Opened native/android in Android Studio.")

      {output, status} ->
        Mix.raise(
          "Could not open native/android in Android Studio (exit #{status}). " <>
            "Check that Android Studio is installed. #{String.trim(output)}"
        )
    end
  end

  def run(_), do: Mix.raise("Usage: mix mobile.open.android")
end
