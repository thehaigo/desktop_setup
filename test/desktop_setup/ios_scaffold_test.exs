defmodule DesktopSetup.IosScaffoldTest do
  use ExUnit.Case, async: true

  alias DesktopSetup.IosScaffold

  @spec_files ~w(base_spec.yml project.yml project_watchos.yml skip_spec.yml)

  test "unmarked user-owned project specs are not considered desktop_setup-owned" do
    root = fixture_dir!()
    on_exit(fn -> File.rm_rf!(root) end)
    project_spec = Path.join(root, "project.yml")
    File.write!(project_spec, "name: MyExistingApp\n")

    refute IosScaffold.marker?(root)
    assert {:error, _} = IosScaffold.validate(root)

    assert_raise RuntimeError, ~r/Refusing to remove unverified/, fn ->
      IosScaffold.remove_owned_files!(root)
    end

    assert File.read!(project_spec) == "name: MyExistingApp\n"
  end

  test "validates the ownership marker and refuses removal after a spec is modified" do
    root = fixture_dir!()
    on_exit(fn -> File.rm_rf!(root) end)
    write_specs!(root)
    IosScaffold.write_marker!(root)

    assert IosScaffold.marker?(root)
    assert :ok = IosScaffold.validate(root)

    project_spec = Path.join(root, "project.yml")
    File.write!(project_spec, "name: UserModifiedApp\n")

    assert {:error, %{reason: :modified_scaffold_file, path: "project.yml"}} =
             IosScaffold.validate(root)

    assert_raise RuntimeError, ~r/Refusing to remove unverified/, fn ->
      IosScaffold.remove_owned_files!(root)
    end

    assert File.read!(project_spec) == "name: UserModifiedApp\n"
    assert IosScaffold.marker?(root)
  end

  test "allows cleanup to resume when an owned spec was already removed" do
    root = fixture_dir!()
    on_exit(fn -> File.rm_rf!(root) end)
    write_specs!(root)
    IosScaffold.write_marker!(root)
    File.rm!(Path.join(root, "project.yml"))

    assert :ok = IosScaffold.validate(root, allow_missing: true)
  end

  test "recognizes only a complete Xcode project directory" do
    root = fixture_dir!()
    on_exit(fn -> File.rm_rf!(root) end)

    regular_file_project = Path.join(root, "FileProject.xcodeproj")
    File.write!(regular_file_project, "not a project directory")
    refute IosScaffold.xcode_project_generated?(root)

    empty_project_directory = Path.join(root, "EmptyProject.xcodeproj")
    File.mkdir_p!(empty_project_directory)
    refute IosScaffold.xcode_project_generated?(root)

    valid_project_directory = Path.join(root, "ValidProject.xcodeproj")
    File.mkdir_p!(valid_project_directory)
    File.write!(Path.join(valid_project_directory, "project.pbxproj"), "// project")
    assert IosScaffold.xcode_project_generated?(root)
  end

  test "an incomplete XcodeGen result leaves the owned specs and marker available" do
    root = fixture_dir!()
    on_exit(fn -> File.rm_rf!(root) end)
    write_specs!(root)
    IosScaffold.write_marker!(root)
    File.mkdir_p!(Path.join(root, "Incomplete.xcodeproj"))

    refute IosScaffold.xcode_project_generated?(root)
    assert :ok = IosScaffold.validate(root)

    assert_raise RuntimeError, ~r/scaffold specifications were retained/, fn ->
      IosScaffold.finalize_generated_project!(root)
    end

    assert IosScaffold.marker?(root)
    assert Enum.all?(@spec_files, &File.regular?(Path.join(root, &1)))
  end

  test "finalizes owned scaffold files only after a complete Xcode project exists" do
    root = fixture_dir!()
    on_exit(fn -> File.rm_rf!(root) end)
    write_specs!(root)
    IosScaffold.write_marker!(root)
    project_path = Path.join(root, "SampleApp.xcodeproj")
    File.mkdir_p!(project_path)
    File.write!(Path.join(project_path, "project.pbxproj"), "// project")

    assert :ok = IosScaffold.finalize_generated_project!(root)
    refute IosScaffold.marker?(root)
    refute Enum.any?(@spec_files, &File.exists?(Path.join(root, &1)))
  end

  defp write_specs!(root) do
    Enum.each(@spec_files, fn file ->
      File.write!(Path.join(root, file), "#{file}\n")
    end)
  end

  defp fixture_dir! do
    DesktopSetup.Test.TempDir.create!("ios-scaffold")
  end
end
