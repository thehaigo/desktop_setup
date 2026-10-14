defmodule DesktopSetup.Devex.CommandRunnerTest do
  use ExUnit.Case, async: true

  alias DesktopSetup.Devex.CommandRunner

  test "bounded capture returns only the configured lines and marks truncation" do
    command = %{
      executable: "/bin/bash",
      args: ["-c", "printf 'alpha\\nbeta\\ngamma\\n'"],
      cwd: System.tmp_dir!()
    }

    assert {:ok, 0, "alpha\nbeta\n", summary} =
             CommandRunner.run_capture_bounded(command, 5, 2, 1_024)

    assert summary == %{"output_bytes" => 11, "output_lines" => 2, "truncated" => true}
  end

  test "bounded capture returns complete output when the process exits inside its limits" do
    command = %{
      executable: "/bin/bash",
      args: ["-c", "printf 'alpha\\nbeta\\n'"],
      cwd: System.tmp_dir!()
    }

    assert {:ok, 0, "alpha\nbeta\n", summary} =
             CommandRunner.run_capture_bounded(command, 5, 3, 1_024)

    assert summary == %{"output_bytes" => 11, "output_lines" => 2, "truncated" => false}
  end
end
