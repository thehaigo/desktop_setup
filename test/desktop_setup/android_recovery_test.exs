defmodule DesktopSetup.AndroidRecoveryTest do
  use ExUnit.Case, async: true

  @tag skip: is_nil(System.find_executable("node"))
  test "the injected recovery script handles stalled and interrupted foreground attempts" do
    script = Path.expand("../../devtools/test_mobile_recovery.mjs", __DIR__)

    {output, status} =
      System.cmd(System.find_executable("node"), ["--test", script], stderr_to_stdout: true)

    assert status == 0, output
  end

  test "the Android template cancels recovery and does not automatically reload" do
    root =
      Path.expand(
        "../../priv/android_sample/app/src/main/java/com/example/template_app",
        __DIR__
      )

    bridge = File.read!(Path.join(root, "Bridge.kt"))
    activity = File.read!(Path.join(root, "MainActivity.kt"))
    recovery = File.read!(Path.join(root, "LiveViewRecovery.kt"))

    assert bridge =~ "recovery.detach(webview, lastURL)"
    assert bridge =~ "recovery.dispose(webview, lastURL)"
    assert activity =~ "bridge.onMainFrameNavigation(view)"
    assert recovery =~ "attempt?.cancel()"
    assert recovery =~ "scope.cancel()"
    assert recovery =~ "request.abort()"
    assert recovery =~ "event=liveview_recovery_timeout"
    assert recovery =~ "if (view.url == page) view.reload()"
    refute recovery =~ "loadUrl("
  end
end
