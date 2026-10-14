defmodule DesktopHostSmokeWeb.HostSmokeLiveTest do
  use DesktopHostSmokeWeb.ConnCase

  import Phoenix.LiveViewTest

  test "renders the generated page and completes a LiveView event round trip", %{conn: conn} do
    static_html = conn |> get("/") |> html_response(200)
    assert static_html =~ ~s|id="count-value">0</span>|

    {:ok, view, html} = live(build_conn(), "/")
    assert html =~ ~s|id="count-value">0</span>|
    assert html =~ "WebView event pending"

    assert view
           |> element("#host-smoke-liveview-event")
           |> render_hook("smoke_webview_event", %{}) =~ "WebView event accepted"

    assert view
           |> element("#host-smoke-increment")
           |> render_click() =~ ~s|id="count-value">1</span>|

    assert render(view) =~ ~s|id="count-value">1</span>|
  end
end
