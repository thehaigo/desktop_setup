defmodule DesktopSetup.Devex.StatusAdapterTest do
  use ExUnit.Case, async: false

  alias DesktopSetup.Devex.{ReplayGuard, RuntimeStatus, StatusAdapter, StatusClient}

  @now ~U[2026-10-06 12:00:00Z]
  @target %{
    "os" => "ios",
    "device" => "C815636D-EC97-4443-8184-A35C80BAAF30",
    "app_id" => "com.example.desktopdevfixture"
  }
  @capability "AAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAA"
  @pin String.duplicate("a", 64)
  @build_id String.duplicate("b", 64)

  setup do
    previous = Application.get_env(:desktop_setup, :desktop_devex_status)

    Application.put_env(:desktop_setup, :desktop_devex_status, %{
      app_id: @target["app_id"],
      target_arch: "ios-simulator-arm64",
      app_build_id: @build_id,
      runtime_profile: %{"database" => "sqlite", "nifs" => "exqlite"},
      status_module_allowlist: [RuntimeStatus]
    })

    {:ok, replay_guard} = ReplayGuard.start_link()

    on_exit(fn ->
      if Process.alive?(replay_guard), do: GenServer.stop(replay_guard)

      if is_nil(previous),
        do: Application.delete_env(:desktop_setup, :desktop_devex_status),
        else: Application.put_env(:desktop_setup, :desktop_devex_status, previous)
    end)

    {:ok, replay_guard: replay_guard}
  end

  test "dispatches one in-process status request and returns actual BEAM identity", ctx do
    test_pid = self()

    transport =
      adapter_transport(ctx.replay_guard, fn event ->
        send(test_pid, {:audit, event})
        :ok
      end)

    assert {:ok, result} =
             StatusClient.fetch_live(bootstrap(), @target, :desktop_setup, transport, @now)

    assert result["status"] == "success"
    assert result["target"] == @target
    assert result["runtime_identity"]["otp_release"] == System.otp_release()

    assert result["runtime_identity"]["erts_version"] ==
             List.to_string(:erlang.system_info(:version))

    assert result["runtime_identity"]["elixir_version"] == System.version()
    assert result["runtime_status"]["app_build_id"] == @build_id
    assert result["runtime_status"]["loaded_module_count"] > 0
    assert is_integer(result["vm_metrics"]["memory_bytes"]["total"])
    assert is_integer(result["vm_metrics"]["schedulers"]["normal_online"])
    refute inspect(result) =~ @capability

    assert_receive {:audit, %{"operation" => "status", "decision" => "allow"} = audit}
    refute Map.has_key?(audit, "capability")
    refute Map.has_key?(audit, "authorization")
  end

  test "consumes the scoped status capability once and rejects replay", ctx do
    transport = adapter_transport(ctx.replay_guard, fn _ -> :ok end)

    assert {:ok, %{"status" => "success"}} =
             StatusClient.fetch_live(bootstrap(), @target, :desktop_setup, transport, @now)

    assert {:error, :http_status_rejected} =
             StatusClient.fetch_live(bootstrap(), @target, :desktop_setup, transport, @now)
  end

  test "rejects added headers and wrong selected target before returning status", ctx do
    base = adapter_transport(ctx.replay_guard, fn _ -> :ok end)

    injected = %{
      request: fn request ->
        headers = [{"cookie", "private"} | request.headers]

        {:ok,
         StatusAdapter.handle(
           http_request(request, headers),
           adapter_options(ctx.replay_guard, fn _ -> :ok end),
           @now
         )}
      end,
      close: fn -> :ok end
    }

    assert {:error, :invalid_http_request} =
             StatusClient.fetch_live(bootstrap(), @target, :desktop_setup, injected, @now)

    assert {:error, :target_mismatch} =
             StatusClient.fetch_live(
               bootstrap(),
               Map.put(@target, "device", "other"),
               :desktop_setup,
               base,
               @now
             )
  end

  defp adapter_transport(replay_guard, audit) do
    %{
      request: fn request ->
        response =
          StatusAdapter.handle(
            http_request(request, request.headers),
            adapter_options(replay_guard, audit),
            @now
          )

        {:ok,
         %{
           status: response.status,
           headers: response.headers,
           body: response.body,
           peer_certificate_sha256: @pin,
           effective_url: request.url,
           redirect_count: 0
         }}
      end,
      close: fn -> :ok end
    }
  end

  defp http_request(request, headers) do
    uri = URI.parse(request.url)

    %{
      method: "GET",
      path: uri.path,
      headers: [{"host", "#{uri.host}:#{uri.port}"} | headers],
      body: ""
    }
  end

  defp adapter_options(replay_guard, audit) do
    %{
      bootstrap: bootstrap(),
      expected_target: @target,
      replay_guard: replay_guard,
      audit: audit
    }
  end

  defp bootstrap do
    %{
      "schema_version" => 1,
      "operation" => "status",
      "target" => @target,
      "endpoint" => %{
        "scheme" => "https",
        "host" => "127.0.0.1",
        "port" => 43_121,
        "path" => "/v1/status"
      },
      "server_certificate_sha256" => @pin,
      "capability" => @capability,
      "issued_at" => DateTime.to_iso8601(@now),
      "expires_at" => DateTime.add(@now, 60, :second) |> DateTime.to_iso8601()
    }
  end
end
