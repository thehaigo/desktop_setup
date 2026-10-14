defmodule DesktopSetup.UtilTest do
  use ExUnit.Case, async: true

  test "infers the host app namespace from its Mix project module" do
    root = DesktopSetup.Test.TempDir.create!("desktop-setup-util")
    on_exit(fn -> File.rm_rf!(root) end)

    mix_file = Path.join(root, "mix.exs")

    File.write!(mix_file, """
    defmodule SampleHost.MixProject do
      use Mix.Project
    end
    """)

    assert DesktopSetup.Util.infer_app_namespace(mix_file) == "SampleHost"
  end
end
