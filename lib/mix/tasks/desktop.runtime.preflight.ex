defmodule Mix.Tasks.Desktop.Runtime.Preflight do
  @moduledoc "Validate the selected immutable Android runtime handoff before packaging."
  use Mix.Task

  @shortdoc "Verify the staged Android runtime and app release identity"

  @impl Mix.Task
  def run(args) do
    {options, positional, invalid} =
      OptionParser.parse(args, strict: [release_archive: :string])

    if invalid != [] or positional != [] do
      Mix.raise("Usage: mix desktop.runtime.preflight [--release-archive PATH]")
    end

    release_archive = options[:release_archive] && Path.expand(options[:release_archive])

    case DesktopSetup.AndroidRuntimeHandoff.preflight(File.cwd!(), release_archive) do
      {:ok, report} ->
        Mix.shell().info(
          "Verified runtime #{report.stage_id}: ABI #{Enum.map_join(report.abis, ",", &elem(&1, 1))}, " <>
            "OTP #{report.otp_release} / ERTS #{report.erts_version}, NIF #{report.nif_profile}"
        )

      {:error, reason} ->
        Mix.raise("Android runtime preflight refused: #{inspect(reason)}")
    end
  end
end
