defmodule Mix.Tasks.Desktop.Runtime.Inspect do
  @moduledoc "Inspect runtime-manifest hashes against bundled templates; use --json for structured observation output."
  use Mix.Task

  @shortdoc "Inspect runtime manifest and bundled runtime sync state"

  alias DesktopSetup.{Devex.Observation, RuntimeManifest}

  @impl Mix.Task
  def run(args) do
    {options, positional, invalid} =
      OptionParser.parse(args, strict: [manifest: :string, source_root: :string, json: :boolean])

    cond do
      invalid != [] ->
        Mix.raise("Unknown options: #{inspect(invalid)}")

      positional != [] ->
        Mix.raise("Unexpected arguments: #{Enum.join(positional, " ")}")

      is_nil(options[:manifest]) ->
        Mix.raise("Usage: mix desktop.runtime.inspect --manifest PATH [--source-root DIR]")

      true ->
        inspect_manifest(
          options[:manifest],
          options[:source_root],
          Keyword.get(options, :json, false)
        )
    end
  end

  defp inspect_manifest(manifest_path, source_root, json?) do
    manifest_path = Path.expand(manifest_path)
    source_root = source_root || Path.dirname(manifest_path)
    receiver_root = :code.priv_dir(:desktop_setup) |> to_string()

    with {:ok, contents} <- File.read(manifest_path),
         {:ok, report} <- RuntimeManifest.inspect_manifest(contents, source_root, receiver_root) do
      if json? do
        report
        |> Observation.runtime_manifest_result(source_root)
        |> encode_json()
      else
        fields = report["fields"]

        Mix.shell().info(
          "Runtime manifest: #{fields["platform"]} schema #{fields["schema_version"]}"
        )

        Enum.each(report["artifacts"], fn artifact ->
          state = artifact["receiver_state"]
          destination = artifact["destination"] || "(no bundled destination)"
          Mix.shell().info("#{state}: #{destination} [source sha256 #{artifact["sha256"]}]")

          if state == "different" do
            Mix.shell().info("  bundled sha256: #{artifact["receiver_sha256"]}")
          end
        end)
      end

      :ok
    else
      {:error, issues} when is_list(issues) ->
        if json? do
          Observation.runtime_manifest_error_result("Runtime source artifact validation failed")
          |> encode_json()
        else
          Enum.each(issues, &Mix.shell().error(inspect(&1)))
        end

        Mix.raise("Runtime source artifact validation failed")

      {:error, %{reason: reason}} ->
        if json? do
          Observation.runtime_manifest_error_result("Invalid runtime manifest: #{reason}")
          |> encode_json()
        end

        Mix.raise("Invalid runtime manifest: #{reason}")

      {:error, reason} ->
        if json? do
          Observation.runtime_manifest_error_result("Cannot read runtime manifest")
          |> encode_json()
        end

        Mix.raise("Cannot read runtime manifest: #{inspect(reason)}")
    end
  end

  defp encode_json(result) do
    result
    |> :json.encode()
    |> IO.iodata_to_binary()
    |> IO.puts()
  end
end
