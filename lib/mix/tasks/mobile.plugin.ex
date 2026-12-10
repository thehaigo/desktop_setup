defmodule Mix.Tasks.Mobile.Plugin do
  @shortdoc "Install opt-in native plugins"
  @moduledoc """
  Copies a built-in or explicitly selected local plugin into a plugin-ready native scaffold.

      mix mobile.plugin install photo_picker
      mix mobile.plugin install ./path/to/trusted_plugin

  Review local plugin sources before installing them. They compile into your app
  and run with its privileges. The task does not fetch or execute plugin code.
  """
  use Mix.Task

  def run(["install", source]) do
    case MobileSetup.PluginInstaller.install(File.cwd!(), source) do
      {:ok, %{name: name, platforms: platforms, changed?: changed?}} ->
        action = if changed?, do: "Installed", else: "Already installed"
        Mix.shell().info("#{action} #{name} (#{Enum.join(platforms, ", ")}).")

      {:error, reason} ->
        Mix.raise(reason)
    end
  end

  def run(_args), do: Mix.raise("Usage: mix mobile.plugin install photo_picker|PATH")
end
