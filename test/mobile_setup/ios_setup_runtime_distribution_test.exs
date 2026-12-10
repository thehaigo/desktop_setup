defmodule MobileSetup.IosSetupRuntimeDistributionTest do
  use ExUnit.Case, async: false

  alias Mix.Tasks.Mobile.Setup.Ios
  alias MobileSetup.IosScaffold

  @moduletag :tmp_dir

  setup %{tmp_dir: root} do
    File.write!(Path.join(root, "mix.exs"), """
    defmodule IosDistributionFixture.MixProject do
      use Mix.Project
      def project, do: [app: :ios_distribution_fixture]
    end
    """)

    %{root: root, native: Path.join(root, "native/ios")}
  end

  test "scaffold-only ignores auto-detected runtime catalog and does not create a download cache",
       %{root: root, native: native} do
    File.write!(Path.join(root, ".mobile-runtime-catalog.json"), "not JSON")

    assert :ok = run(root, ["--scaffold-only"])
    assert :ok = IosScaffold.validate(native)
    refute IosScaffold.xcode_project_generated?(native)
    refute File.exists?(Path.join(root, "_build/mobile_setup/setup-assets"))
    refute File.exists?(Path.join(native, "liberlang.xcframework"))
  end

  test "new iOS scaffolds declare ZIPFoundation as a Swift package", %{root: root, native: native} do
    assert :ok = run(root, ["--scaffold-only"])

    spec = File.read!(Path.join(native, "project.yml"))

    assert spec =~ "packages:"
    assert spec =~ "url: https://github.com/weichsel/ZIPFoundation.git"
    assert spec =~ ~r/exactVersion: [0-9]+\.[0-9]+\.[0-9]+/
    assert spec =~ "- package: ZIPFoundation"
    refute spec =~ "Carthage/Build"
    refute File.exists?(Path.join(native, "Cartfile"))
    assert :ok = IosScaffold.validate(native)
  end

  test "a legacy iOS scaffold is not silently regenerated or rewritten",
       %{root: root, native: native} do
    assert :ok = run(root, ["--scaffold-only"])
    project = Path.join(native, "project.yml")
    original = "dependencies:\n  - framework: Carthage/Build/ZIPFoundation.xcframework\n"
    File.write!(project, original)
    IosScaffold.write_marker!(native)

    assert_raise Mix.Error, ~r/This iOS scaffold was generated with Carthage/, fn ->
      run(root, ["--runtime-catalog", "nonexistent.json"])
    end

    assert File.read!(project) == original
    assert :ok = IosScaffold.validate(native)
    refute IosScaffold.xcode_project_generated?(native)
  end

  test "full setup with a bad catalog leaves a retryable owned scaffold instead of using legacy runtime",
       %{root: root, native: native} do
    File.write!(Path.join(root, "bad-catalog.json"), "not JSON")

    assert_raise Mix.Error,
                 ~r/Could not prepare the verified iOS runtime: :invalid_runtime_catalog/,
                 fn ->
                   run(root, ["--runtime-catalog", "bad-catalog.json"])
                 end

    assert :ok = IosScaffold.validate(native)
    refute IosScaffold.xcode_project_generated?(native)
    refute File.exists?(Path.join(native, "desktop-split-runtime"))
    refute File.exists?(Path.join(native, "liberlang.xcframework"))
  end

  test "runtime configuration does not rewrite an existing generated Xcode project",
       %{root: root, native: native} do
    assert :ok = run(root, ["--scaffold-only"])
    project = Path.join(native, "IosDistributionFixture.xcodeproj/project.pbxproj")
    File.mkdir_p!(Path.dirname(project))
    File.write!(project, "existing project data")

    assert :ok = run(root, ["--runtime-catalog", "nonexistent.json"])
    assert File.read!(project) == "existing project data"
    refute IosScaffold.marker?(native)

    assert :ok = run(root, ["--runtime-catalog", "nonexistent.json"])
    assert File.read!(project) == "existing project data"
    refute File.exists?(Path.join(root, "_build/mobile_setup/setup-assets"))
  end

  test "conflicting setup arguments fail before scaffold creation", %{root: root, native: native} do
    assert_raise Mix.Error, ~r/Do not combine --assets-manifest/, fn ->
      run(root, ["--assets-manifest", "legacy.json", "--runtime-catalog", "new.json"])
    end

    assert_raise Mix.Error, ~r/--scaffold-only is offline/, fn ->
      run(root, ["--scaffold-only", "--runtime-source", "offline"])
    end

    refute File.exists?(native)
  end

  test "a default catalog and a legacy manifest cannot silently bypass each other",
       %{root: root, native: native} do
    File.write!(Path.join(root, ".mobile-runtime-catalog.json"), "{}")

    assert_raise Mix.Error, ~r/Do not combine --assets-manifest/, fn ->
      run(root, ["--scaffold-only", "--assets-manifest", "legacy.json"])
    end

    refute File.exists?(native)
  end

  defp run(root, arguments), do: File.cd!(root, fn -> Ios.run(arguments) end)
end
