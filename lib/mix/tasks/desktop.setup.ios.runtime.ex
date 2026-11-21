defmodule Mix.Tasks.Desktop.Setup.Ios.Runtime do
  @shortdoc "Select and stage a verified split iOS runtime without rebuilding OTP"
  @moduledoc """
  Select an existing split runtime package for an iOS project. If omitted,
  the profile is inferred from the configured Ecto repos for the iOS release.

      mix desktop.setup.ios.runtime --manifest PATH
      mix desktop.setup.ios.runtime --manifest PATH --profile turso|exqlite|none --destination native/iphone

  For an untouched desktop_setup-owned scaffold, pass `--configure-xcodegen` to
  select the static framework references in the scaffold. Existing Xcode projects
  are not modified and can use the printed references.
  """
  use Mix.Task

  @impl Mix.Task
  def run(args) do
    {options, positional, invalid} =
      OptionParser.parse(args,
        strict: [
          manifest: :string,
          profile: :string,
          destination: :string,
          configure_xcodegen: :boolean,
          json: :boolean
        ]
      )

    if positional != [] or invalid != [] or options[:manifest] in [nil, ""] or
         options[:profile] not in [nil | ~w(turso exqlite none turso_ex)] or
         length(Keyword.keys(options)) != length(Enum.uniq(Keyword.keys(options))) do
      Mix.raise(
        "Use --manifest PATH [--profile turso|exqlite|none] [--destination DIR] [--configure-xcodegen] [--json]."
      )
    end

    profile = options[:profile] || detect_profile!()
    destination = options[:destination] || "native/ios"

    json? = options[:json] == true

    case DesktopSetup.IosSplitRuntime.stage(
           options[:manifest],
           destination,
           profile,
           configure_xcodegen: options[:configure_xcodegen]
         ) do
      {:ok, result} when json? ->
        Mix.shell().info(IO.iodata_to_binary(:json.encode(result)))

      {:ok, result} ->
        Mix.shell().info(
          "Selected iOS split runtime: #{result.profile} (#{result.manifest_sha256})"
        )

        Enum.each(result.references, fn reference ->
          Mix.shell().info(
            "Static framework (Do Not Embed): #{Path.join(destination, reference)}"
          )
        end)

      {:error, reason} ->
        Mix.raise(
          "iOS split runtime setup refused for profile #{profile}: #{inspect(reason)}. " <>
            "Supply a matching --manifest, or override the detected profile with --profile."
        )
    end
  end

  defp detect_profile! do
    # Keep the outer Mix task in its invocation context (desktop_setup is
    # often a dev-only dependency), but match the release built by run_mix.
    case DesktopSetup.IosRuntimeProfile.detect(:prod, :ios) do
      {:ok, profile} -> profile
      {:error, message} -> Mix.raise(message)
    end
  end
end
