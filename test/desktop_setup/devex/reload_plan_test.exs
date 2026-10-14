defmodule DesktopSetup.Devex.ReloadPlanTest do
  use ExUnit.Case, async: true

  alias DesktopSetup.Devex.ReloadPlan

  test "HEEx reload plan requires Mix dependency recompilation and an allowlisted module set" do
    module = "FixtureWeb.PageHTML"

    assert {:ok, plan} =
             ReloadPlan.plan(["lib/fixture_web/page_html/page.html.heex"], :ios, [module], [
               module
             ])

    assert plan["change_layer"] == "beam"
    assert plan["dependent_recompile_required"]
    assert plan["module_reload_available"]
    assert plan["restart_required"] == false
    assert Enum.at(plan["steps"], 0)["command"] == ["mix", "compile", "--force"]
    assert Enum.at(plan["steps"], 1)["modules"] == [module]

    assert {:ok, blocked} =
             ReloadPlan.plan(["lib/fixture_web/page_html/page.html.heex"], :ios, [], [module])

    assert blocked["status"] == "blocked"
    assert blocked["restart_required"]
  end

  test "JS and CSS changes deploy assets and require app bundle/native install and relaunch" do
    assert {:ok, plan} = ReloadPlan.plan(["assets/js/app.js", "assets/css/app.css"], :android)

    assert plan["change_layer"] == "web_assets"
    assert plan["module_reload_available"] == false
    assert plan["restart_required"]
    assert plan["native_reinstall_required"]

    assert Enum.map(plan["steps"], & &1["name"]) == [
             "deploy_assets",
             "rebuild_app_zip",
             "rebuild_native_artifact",
             "install_and_relaunch",
             "verify_webview_reload"
           ]
  end

  test "NIF and ERTS changes require runtime package rebuild and VM restart" do
    for path <- [
          "lib/example/c_src/example_nif.c",
          "priv/example_nif.so",
          "erts/emulator/beam/erl_process.c"
        ] do
      assert {:ok, plan} = ReloadPlan.plan([path], :ios)
      assert plan["change_layer"] == "native_runtime"
      assert plan["module_reload_available"] == false
      assert plan["restart_required"]
      assert plan["native_reinstall_required"]
      assert Enum.any?(plan["steps"], &(&1["name"] == "reinstall_and_restart_vm"))
    end
  end

  test "Swift and Kotlin changes require native rebuild and reinstall" do
    for {path, os} <- [
          {"priv/xcodegen/TemplateApp/Bridge.swift", :ios},
          {"app/src/MainActivity.kt", :android}
        ] do
      assert {:ok, plan} = ReloadPlan.plan([path], os)
      assert plan["change_layer"] == "native_shell"
      assert plan["restart_required"]
      assert plan["native_reinstall_required"]
    end
  end

  test "path traversal and unclassified config changes are not converted into reloads" do
    assert {:error, :invalid_changed_paths} = ReloadPlan.plan(["../config/prod.exs"], :ios)
    assert {:error, :invalid_changed_paths} = ReloadPlan.plan(["lib\\secret.ex"], :ios)
    assert {:error, :unsupported_change_set} = ReloadPlan.plan(["config/prod.exs"], :ios)

    assert {:error, :mixed_change_set_requires_separate_plans} =
             ReloadPlan.plan(["assets/app.js", "lib/example.ex"], :ios)

    assert {:error, :invalid_plan} = ReloadPlan.plan([], :macos)
  end
end
