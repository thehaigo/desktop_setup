defmodule Mix.Tasks.Desktop.Runtime.Stage do
  @moduledoc "Stage Android runtime artifacts after validating the runtime manifest and app profile."
  use Mix.Task

  @shortdoc "Stage a verified Android runtime for this app"

  @impl Mix.Task
  def run(args) do
    {options, positional, invalid} =
      OptionParser.parse(args, strict: [manifest: :string, source_root: :string, abis: :string])

    cond do
      invalid != [] ->
        Mix.raise("Unknown options: #{inspect(invalid)}")

      positional != [] or is_nil(options[:manifest]) or is_nil(options[:abis]) ->
        Mix.raise(
          "Usage: mix desktop.runtime.stage --manifest PATH --source-root DIR --abis arm64-v8a[,x86_64,armeabi-v7a]"
        )

      true ->
        manifest = Path.expand(options[:manifest])
        source_root = Path.expand(options[:source_root] || Path.dirname(manifest))
        abis = String.split(options[:abis], ",", trim: true)

        case DesktopSetup.AndroidRuntimeHandoff.stage(File.cwd!(), manifest, source_root, abis) do
          {:ok, stage_id} -> Mix.shell().info("Staged verified Android runtime #{stage_id}")
          {:error, reason} -> Mix.raise("Android runtime staging refused: #{inspect(reason)}")
        end
    end
  end
end
