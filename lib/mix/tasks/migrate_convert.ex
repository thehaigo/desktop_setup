defmodule Mix.Tasks.Desktop.Migrations.Convert do
  use Mix.Task

  @shortdoc "Convert priv/repo/migrations/*.exs to lib/<app>/migrations/*.ex (skip if exists)"

  @migrations_priv "priv/repo/migrations"

  def run(_args) do
    config = DesktopSetup.Util.get_host_project_config([])
    %{app_name: app_name} = config

    migrations_lib = "lib/#{app_name}/migrations"

    Mix.shell().info("Converting migrations for #{app_name}...")

    File.mkdir_p!(migrations_lib)

    migration_files =
      @migrations_priv
      |> Path.join("*.exs")
      |> Path.wildcard()

    Enum.each(migration_files, &convert(&1, config))

    format_converted_migrations!(migrations_lib)
    Mix.shell().info("Done!")
  end

  defp format_converted_migrations!(migrations_lib) do
    files = Path.wildcard(Path.join(migrations_lib, "*.ex"))

    case files do
      [] ->
        Mix.shell().info("No converted migrations to format; skipping.")

      files ->
        case System.cmd("mix", ["format" | files], stderr_to_stdout: true) do
          {_output, 0} ->
            :ok

          {output, status} ->
            Mix.raise(
              "Could not format converted migrations (exit #{status}):\n#{String.trim(output)}"
            )
        end
    end
  end

  # -----------------------------
  # Convert a single migration file
  # -----------------------------
  defp convert(path, %{app_name: app_name, app_namespace: app_namespace}) do
    filename = Path.basename(path, ".exs")
    # Example: 20230729012345_create_books
    [version_str | name_parts] = String.split(filename, "_")
    module_suffix = name_parts |> Enum.map(&Macro.camelize/1) |> Enum.join()
    version = String.to_integer(version_str)
    migrations_lib = "lib/#{app_name}/migrations"
    base_name = Enum.join(name_parts, "_")
    out_path = Path.join(migrations_lib, "#{base_name}.ex")

    module_name = "#{app_namespace}.Migrations.#{module_suffix}"

    # ----------- SKIP if exists -----------
    case File.exists?(out_path) do
      true ->
        Mix.shell().info("  • Skip (already exists): #{out_path}")

      false ->
        Mix.shell().info("  • #{filename}.exs → #{module_name}")

        {:ok, original} = File.read(path)
        change_block = extract_change_block(original)

        output = migration_module_template(module_name, version, change_block)

        File.write!(out_path, output)
    end
  end

  # -----------------------------
  # Extract change block
  # Greedy match to handle nested `end` keywords (e.g. `create table ... end`)
  # -----------------------------
  defp extract_change_block(src) do
    case Regex.run(~r/def change do\n(.+)\n  end/s, src, capture: :all_but_first) do
      [block] ->
        String.trim(block)

      _ ->
        # Fallback for single-line or differently indented files
        case Regex.run(~r/def change do(.+)end/s, src, capture: :all_but_first) do
          [block] -> String.trim(block)
          _ -> raise "Could not extract change block:\n\n#{src}"
        end
    end
  end

  # -----------------------------
  # Generate module
  # -----------------------------
  defp migration_module_template(module_name, version, change_block) do
    # Make DDL idempotent for mobile: create → create_if_not_exists
    # Prevents "table already exists" crashes when schema_migrations
    # was not recorded due to a previous crash or app update.
    safe_block =
      change_block
      |> String.replace("create table(", "create_if_not_exists table(")
      |> String.replace("create index(", "create_if_not_exists index(")

    """
    defmodule #{module_name} do
      use Ecto.Migration

      @version #{version}
      def version, do: @version

      def change do
    #{indent(safe_block, 2)}
      end
    end
    """
  end

  defp indent(text, depth) do
    padding = String.duplicate("  ", depth)

    text
    |> String.split("\n")
    |> Enum.map(&"#{padding}#{&1}")
    |> Enum.join("\n")
  end
end
