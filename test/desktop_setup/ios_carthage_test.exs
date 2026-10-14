defmodule DesktopSetup.IosCarthageTest do
  use ExUnit.Case, async: true

  alias DesktopSetup.IosCarthage

  setup do
    root =
      Path.join(
        System.tmp_dir!(),
        "ios-carthage-#{System.os_time(:microsecond)}-#{System.unique_integer([:positive])}"
      )

    File.mkdir_p!(root)
    on_exit(fn -> File.rm_rf!(root) end)
    {:ok, root: root}
  end

  test "raises older ZIPFoundation deployment targets to the template minimum" do
    project = """
    IPHONEOS_DEPLOYMENT_TARGET = 12.0;
    IPHONEOS_DEPLOYMENT_TARGET = 14.0;
    IPHONEOS_DEPLOYMENT_TARGET = 18.0;
    """

    assert {:ok, updated} = IosCarthage.update_deployment_targets(project)
    assert updated =~ "IPHONEOS_DEPLOYMENT_TARGET = 17.4;"
    assert length(Regex.scan(~r/IPHONEOS_DEPLOYMENT_TARGET = 17\.4;/, updated)) == 2
    assert updated =~ "IPHONEOS_DEPLOYMENT_TARGET = 18.0;"
  end

  test "rejects a project without iOS deployment target settings" do
    assert {:error, :deployment_target_not_found} =
             IosCarthage.update_deployment_targets("PRODUCT_NAME = ZIPFoundation;")
  end

  test "rejects a malformed minimum deployment target version" do
    assert {:error, :invalid_deployment_target} =
             IosCarthage.update_deployment_targets(
               "IPHONEOS_DEPLOYMENT_TARGET = 12.0;",
               "seventeen"
             )
  end

  test "rejects a symlinked ZIPFoundation project file without changing its target", %{root: root} do
    native_project = Path.join(root, "native")
    project_file = checkout_project_file!(native_project)
    external_file = Path.join(root, "external-project.pbxproj")
    sentinel = "IPHONEOS_DEPLOYMENT_TARGET = 12.0;\nexternal sentinel\n"

    File.write!(external_file, sentinel)
    File.ln_s!(external_file, project_file)

    assert_raise Mix.Error, fn ->
      IosCarthage.patch_zipfoundation_checkout!(native_project)
    end

    assert File.read!(external_file) == sentinel
  end

  test "rejects symlinked checkout ancestors without changing their targets", %{root: root} do
    components = ["Carthage", "Checkouts", "ZIPFoundation", "ZIPFoundation.xcodeproj"]
    sentinel = "IPHONEOS_DEPLOYMENT_TARGET = 12.0;\nexternal sentinel\n"

    Enum.with_index(components)
    |> Enum.each(fn {_component, index} ->
      case_root = Path.join(root, Integer.to_string(index))
      File.mkdir_p!(case_root)
      native_project = Path.join(case_root, "native")
      external_directory = Path.join(case_root, "external")

      external_project =
        Enum.drop(components, index + 1)
        |> Enum.reduce(external_directory, &Path.join(&2, &1))
        |> Path.join("project.pbxproj")

      File.mkdir_p!(Path.dirname(external_project))
      File.write!(external_project, sentinel)

      link_path =
        Enum.take(components, index + 1)
        |> Enum.reduce(native_project, &Path.join(&2, &1))

      File.mkdir_p!(Path.dirname(link_path))
      File.ln_s!(external_directory, link_path)

      error =
        assert_raise Mix.Error, fn ->
          IosCarthage.patch_zipfoundation_checkout!(native_project)
        end

      assert Exception.message(error) =~ "Carthage checkout was left in place"

      assert File.read!(external_project) == sentinel
    end)
  end

  defp checkout_project_file!(native_project) do
    project_file =
      Path.join([
        native_project,
        "Carthage",
        "Checkouts",
        "ZIPFoundation",
        "ZIPFoundation.xcodeproj",
        "project.pbxproj"
      ])

    File.mkdir_p!(Path.dirname(project_file))
    project_file
  end
end
