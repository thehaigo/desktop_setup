defmodule DesktopSetup.UtilSlugTest do
  use ExUnit.Case, async: true

  alias DesktopSetup.Util

  test "uses the Mix application slug when its namespace contains digits" do
    root = DesktopSetup.Test.TempDir.create!("desktop-util")

    on_exit(fn -> File.rm_rf!(root) end)

    File.write!(Path.join(root, "mix.exs"), """
    defmodule DesktopSimulatorSmoke20261005S02.MixProject do
      use Mix.Project

      def project do
        [app: :desktop_simulator_smoke_20261005_s02]
      end
    end
    """)

    config = Util.get_host_project_config([], root)

    assert config.app_name == "desktop_simulator_smoke_20261005_s02"

    assert config.application_path ==
             Path.join(config.current_path, "lib/desktop_simulator_smoke_20261005_s02.ex")

    assert config.endpoint_path ==
             Path.join(
               config.current_path,
               "lib/desktop_simulator_smoke_20261005_s02_web/endpoint.ex"
             )
  end
end
