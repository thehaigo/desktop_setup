defmodule DesktopHostSmokeWeb.HostSmokeLive do
  use DesktopHostSmokeWeb, :live_view

  @impl true
  def mount(_params, _session, socket) do
    {:ok, assign(socket, count: 0, webview_event: "pending")}
  end

  @impl true
  def handle_event("increment", _params, socket) do
    {:noreply, update(socket, :count, &(&1 + 1))}
  end

  def handle_event("smoke_webview_event", _params, socket) do
    IO.puts("DESKTOP_SMOKE_LIVEVIEW_WEBVIEW_EVENT_ACCEPTED")
    {:reply, %{accepted: true}, assign(socket, :webview_event, "accepted")}
  end

  @impl true
  def render(assigns) do
    ~H"""
    <main id="host-smoke">
      <p id="host-smoke-count" data-count={@count}>Count: <span id="count-value">{@count}</span></p>
      <p id="host-smoke-webview-event-status">WebView event {@webview_event}</p>
      <div id="host-smoke-liveview-event" phx-hook="HostSmoke"></div>
      <button id="host-smoke-increment" phx-click="increment">Increment</button>
    </main>
    """
  end
end
