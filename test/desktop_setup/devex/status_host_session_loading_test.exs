defmodule DesktopSetup.Devex.StatusHostSessionLoadingTest do
  use ExUnit.Case, async: true

  test "loads the default listener API in a fresh VM before validating session options" do
    session_ebin =
      DesktopSetup.Devex.StatusHostSession
      |> :code.which()
      |> List.to_string()
      |> Path.dirname()

    elixir = System.find_executable("elixir")

    script = ~S"""
    listener = DesktopSetup.Devex.StatusHostListener
    Code.ensure_loaded!(DesktopSetup.Devex.StatusHostSession)
    unless :code.is_loaded(listener) == false, do: raise("listener preloaded")

    target = %{"os" => "ios", "device" => "fixture-device", "app_id" => "com.example.offlinefixture"}
    bundle_path = "/private/tmp/nonexistent-status-bundle"

    callbacks = %{
      stage: fn _, _, _ -> raise("target stage must not start during preflight") end,
      launch: fn _ -> raise("target launch must not start during preflight") end,
      cleanup: fn _ -> raise("target cleanup must not start during preflight") end
    }

    credentials = %{
      certificate_der: "fixture-certificate",
      capability: "fixture-capability",
      ssl_options: []
    }

    run_task = fn listener_override, expected_reason ->
      adapters = %{
        listener_module: listener_override,
        cleanup_credentials: fn _ -> :ok end
      }

      result =
        Mix.Tasks.Desktop.Dev.Status.run_session(target, bundle_path, credentials, callbacks, adapters)

      case result do
        {:error,
         {:status_failure,
          %{
            failure_code: :status_exchange_failed,
            diagnostic: %{
              "stage" => "preflight",
              "reason" => ^expected_reason,
              "source" => "host"
            },
            cleanup: %{
              host_listener: :not_started,
              target_files: :not_started,
              replay_guard: :complete,
              credentials: :complete
            }
          }}} ->
          :ok

        _ ->
          raise "unexpected task adapter result"
      end
    end

    run_task.(nil, "bundle_config_invalid")

    unless Code.ensure_loaded?(listener), do: raise("default listener not loaded")
    unless function_exported?(listener, :open, 2), do: raise("default listener open/2 missing")
    unless function_exported?(listener, :serve_once, 4), do: raise("default listener serve_once/4 missing")
    unless function_exported?(listener, :close, 1), do: raise("default listener close/1 missing")

    run_task.(false, "invalid_options")
    run_task.(String, "invalid_options")

    IO.puts(
      "fresh_listener_preloaded=false; nil_uses_default=true; false_and_invalid_module_rejected=true; no_target_callbacks=true; task_return=pass; default_api=pass"
    )
    """

    {output, exit_code} =
      System.cmd(elixir, ["-pa", session_ebin, "-e", script], stderr_to_stdout: true)

    assert exit_code == 0, output

    assert output =~
             "fresh_listener_preloaded=false; nil_uses_default=true; false_and_invalid_module_rejected=true; no_target_callbacks=true; task_return=pass; default_api=pass"
  end
end
