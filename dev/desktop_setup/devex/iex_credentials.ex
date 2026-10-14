defmodule DesktopSetup.Devex.IexCredentials do
  @moduledoc "Short-lived TLS certificate and one-time capability for one IEx grant."

  alias DesktopSetup.Devex.StatusCredentials

  @doc "Creates short-lived loopback credentials; callers must always call cleanup/1."
  def generate, do: StatusCredentials.generate()

  @doc "Removes only the private temporary directory created by generate/0."
  def cleanup(credentials), do: StatusCredentials.cleanup(credentials)
end
