defmodule DesktopSetup.MigrateConvertTest do
  use ExUnit.Case, async: false

  import ExUnit.CaptureIO

  alias Mix.Tasks.Desktop.Migrations.Convert

  test "an app without repository migrations skips conversion and formatting" do
    root = host_project_fixture!()
    on_exit(fn -> File.rm_rf!(root) end)

    File.mkdir_p!(Path.join(root, "priv/repo/migrations"))

    output =
      capture_io(fn ->
        File.cd!(root, fn -> Convert.run([]) end)
      end)

    assert output =~ "No converted migrations to format; skipping."
    assert File.ls!(Path.join(root, "lib/sample_app/migrations")) == []
  end

  test "a formatter failure stops migration conversion" do
    root = host_project_fixture!()
    on_exit(fn -> File.rm_rf!(root) end)

    migrations = Path.join(root, "priv/repo/migrations")
    File.mkdir_p!(migrations)

    File.write!(Path.join(migrations, "20261006000000_invalid.exs"), """
    defmodule SampleApp.Repo.Migrations.Invalid do
      use Ecto.Migration

      def change do
        invalid =
      end
    end
    """)

    assert_raise Mix.Error, ~r/Could not format converted migrations/, fn ->
      File.cd!(root, fn -> Convert.run([]) end)
    end
  end

  defp host_project_fixture! do
    root = DesktopSetup.Test.TempDir.create!("desktop-migration-convert")

    File.write!(Path.join(root, "mix.exs"), """
    defmodule SampleApp.MixProject do
      use Mix.Project

      def project do
        [app: :sample_app, version: "0.1.0", elixir: "~> 1.19"]
      end

      def application, do: []
    end
    """)

    root
  end
end
