defmodule Mix.Tasks.Desktop.Ios.ReleaseAssets do
  use Mix.Task

  @shortdoc "Prunes host-only Turso NIFs from an iOS release"

  @impl Mix.Task
  def run(args) do
    unless System.get_env("MIX_TARGET") == "ios" do
      Mix.raise("this task requires MIX_TARGET=ios")
    end

    case OptionParser.parse(args, strict: [release_dir: :string]) do
      {opts, [], []} ->
        release_dir = Keyword.get(opts, :release_dir) || Mix.raise("--release-dir is required")

        case DesktopSetup.IosReleaseAssets.prune_host_turso_nif(release_dir, "ios") do
          {:ok, removed} ->
            Enum.each(removed, &Mix.shell().info("Removed host-only iOS release asset: #{&1}"))

          {:error, reason} ->
            Mix.raise("could not prepare iOS release assets: #{inspect(reason)}")
        end

      {_opts, _args, errors} ->
        Mix.raise("invalid arguments: #{inspect(errors)}; expected --release-dir PATH")
    end
  end
end
