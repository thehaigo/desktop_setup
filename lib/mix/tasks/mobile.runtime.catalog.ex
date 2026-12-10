defmodule Mix.Tasks.Mobile.Runtime.Catalog do
  @shortdoc "Export local runtime files and a pinned distribution catalog"
  @moduledoc """
  Exports artifacts into a new directory. This task does not upload anything.

      mix mobile.runtime.catalog --base-url https://example.org/release --output ./runtime-assets \
        --ios-none /path/to/ios-runtime.manifest --ios-sqlite /path/to/ios-runtime.manifest \
        --android-none /path/to/android-runtime.manifest --android-sqlite /path/to/android-runtime.manifest

  Turso manifests can be selected with `--ios-turso` or `--android-turso`.
  Upload only the generated sha256-* files to the chosen release location.
  Commit the generated .mobile-runtime-catalog.json to the application or
  pass it explicitly to the platform setup command.
  """
  use Mix.Task

  @switches [
    ios_none: :string,
    ios_sqlite: :string,
    ios_turso: :string,
    android_none: :string,
    android_sqlite: :string,
    android_turso: :string,
    base_url: :string,
    output: :string
  ]

  @impl Mix.Task
  def run(args) do
    {opts, positional, invalid} = OptionParser.parse(args, strict: @switches)
    output = opts[:output]

    if is_nil(output) or opts[:base_url] == nil or positional != [] or invalid != [] do
      Mix.raise(
        "Supply --base-url HTTPS_URL, --output NEW_DIRECTORY and one or more runtime manifests."
      )
    end

    case MobileSetup.RuntimeCatalog.export(
           opts[:base_url],
           output,
           Keyword.drop(opts, [:base_url, :output])
         ) do
      :ok -> Mix.shell().info("Runtime catalog prepared at #{output}; nothing was uploaded.")
      {:error, reason} -> Mix.raise("Runtime catalog export failed: #{inspect(reason)}")
    end
  end
end
