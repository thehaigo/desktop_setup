defmodule DesktopSetup.Devex.StatusClientTest do
  use ExUnit.Case, async: false

  alias DesktopSetup.Devex.{RuntimeStatus, StatusClient}
  alias DesktopSetup.Devex.StatusClient.Request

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
    Application.put_env(:desktop_setup, :desktop_devex_status, runtime_config())

    on_exit(fn ->
      if is_nil(previous),
        do: Application.delete_env(:desktop_setup, :desktop_devex_status),
        else: Application.put_env(:desktop_setup, :desktop_devex_status, previous)
    end)

    {:ok, snapshot: runtime_snapshot()}
  end

  test "builds one bounded pinned request with a live BEAM snapshot and closes transport", ctx do
    test_pid = self()

    transport = %{
      request: fn %Request{} = request ->
        send(test_pid, {:request, request})
        {:ok, http_response(status_document(ctx.snapshot, request), request, pin: @pin)}
      end,
      close: fn ->
        send(test_pid, :closed)
        :ok
      end
    }

    assert {:ok, result} = StatusClient.fetch(bootstrap(), @target, ctx.snapshot, transport, @now)
    assert result["status"] == "success"
    assert result["target"] == @target
    assert result["target_build_id"] == @build_id
    assert result["runtime_identity"]["otp_release"] == System.otp_release()
    assert result["runtime_status"]["app_build_id"] == @build_id
    assert result["runtime_status"]["loaded_module_count"] > 0
    assert is_integer(result["vm_metrics"]["memory_bytes"]["total"])
    assert is_integer(result["vm_metrics"]["process_count"])

    assert_receive {:request, request}
    assert request.method == :get
    assert request.url == "https://127.0.0.1:43121/v1/status"
    assert request.target_build_id == @build_id

    headers = Map.new(request.headers)
    assert headers["accept"] == "application/json"
    assert headers["authorization"] == "Bearer #{@capability}"
    assert headers["connection"] == "close"
    assert headers["x-elixir-desktop-request-id"] == request.request_id

    assert {:ok, encoded_snapshot} =
             Base.url_decode64(headers["x-elixir-desktop-runtime-status"], padding: false)

    assert :json.decode(encoded_snapshot) == ctx.snapshot

    assert request.tls == %{
             verify: :verify_peer,
             hostname: "127.0.0.1",
             server_certificate_sha256: @pin
           }

    assert request.timeout_ms == 20_000
    assert request.max_body_bytes == 65_536
    assert request.max_header_bytes <= 24_576
    refute request.follow_redirects
    assert request.retries == 0
    assert request.connection == :close
    refute inspect(request) =~ @capability
    refute inspect(request) =~ headers["x-elixir-desktop-runtime-status"]
    assert_receive :closed
    refute_receive {:request, _}
  end

  test "rejects an invalid grant, invalid live snapshot, or missing transport before requesting",
       ctx do
    test_pid = self()

    transport = %{
      request: fn _ ->
        send(test_pid, :requested)
        {:ok, %{}}
      end,
      close: fn -> :ok end
    }

    invalid_grant = Map.put(bootstrap(), "endpoint", %{"scheme" => "http"})

    assert {:error, :invalid_endpoint} =
             StatusClient.fetch(invalid_grant, @target, ctx.snapshot, transport, @now)

    invalid_snapshot = Map.put(ctx.snapshot, "processes", ["must-not-be-returned"])

    assert {:error, :invalid_runtime_snapshot} =
             StatusClient.fetch(bootstrap(), @target, invalid_snapshot, transport, @now)

    assert {:error, :transport_unavailable} =
             StatusClient.fetch(bootstrap(), @target, ctx.snapshot, nil, @now)

    refute_receive :requested
  end

  test "rejects redirects, pin mismatch, chunked transfer, bad length, and oversized bodies",
       ctx do
    request = request_for(ctx.snapshot)
    document = status_document(ctx.snapshot, request)

    responses = [
      Map.put(http_response(document, request, pin: @pin), :status, 302),
      http_response(document, request, pin: String.duplicate("c", 64)),
      http_response(document, request, pin: @pin, headers: [{"transfer-encoding", "chunked"}]),
      http_response(document, request, pin: @pin, content_length: "1"),
      http_response(String.duplicate("x", StatusClient.max_body_bytes() + 1), request, pin: @pin)
    ]

    for response <- responses do
      test_pid = self()

      transport = %{
        request: fn _ -> {:ok, response} end,
        close: fn ->
          send(test_pid, :closed)
          :ok
        end
      }

      assert {:error, _reason} =
               StatusClient.fetch(bootstrap(), @target, ctx.snapshot, transport, @now)

      assert_receive :closed
    end
  end

  test "strict response allowlist rejects extra fields, other targets, and inconsistent app identity",
       ctx do
    request = request_for(ctx.snapshot)

    responses = [
      Map.put(
        status_document(ctx.snapshot, request),
        "target",
        Map.put(@target, "device", "other-device")
      ),
      Map.put(status_document(ctx.snapshot, request), "cookie", @capability),
      put_in(
        status_document(ctx.snapshot, request),
        ["runtime_status", "app_build_id"],
        String.duplicate("c", 64)
      ),
      put_in(status_document(ctx.snapshot, request), ["vm_metrics", "process_count"], -1),
      put_in(status_document(ctx.snapshot, request), ["vm_metrics", "cookie"], @capability)
    ]

    for document <- responses do
      transport = %{
        request: fn _ -> {:ok, http_response(document, request, pin: @pin)} end,
        close: fn -> :ok end
      }

      assert {:error, :invalid_status_response} =
               StatusClient.fetch(bootstrap(), @target, ctx.snapshot, transport, @now)
    end
  end

  test "does not echo transport failure details", ctx do
    failure = %{request: fn _ -> {:error, "credential-bearing detail"} end, close: fn -> :ok end}

    assert {:error, :transport_failure} =
             StatusClient.fetch(bootstrap(), @target, ctx.snapshot, failure, @now)
  end

  defp runtime_snapshot do
    assert {:ok, snapshot} = RuntimeStatus.capture(:desktop_setup, @target)
    snapshot
  end

  defp runtime_config do
    %{
      app_id: @target["app_id"],
      target_arch: "ios-simulator-arm64",
      app_build_id: @build_id,
      runtime_profile: %{"database" => "sqlite", "nifs" => "exqlite"},
      status_module_allowlist: [RuntimeStatus]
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

  defp request_for(snapshot) do
    %Request{
      method: :get,
      request_id: "devop-#{DateTime.to_unix(@now, :microsecond)}-1",
      url: "https://127.0.0.1:43121/v1/status",
      target_build_id: snapshot["target_build_id"]
    }
  end

  defp status_document(snapshot, request) do
    request_id = request.request_id

    %{
      "protocol" => "elixir-desktop-dev-control",
      "protocol_version" => 1,
      "request_id" => request_id,
      "operation" => "status",
      "status" => "success",
      "target" => @target,
      "audit_ref" => request_id,
      "candidate_bundle_id_label" => snapshot["target_build_id"],
      "target_build_id" => snapshot["target_build_id"],
      "runtime_identity" => snapshot["runtime_identity"],
      "runtime_status" => snapshot["runtime_status"],
      "vm_metrics" => snapshot["vm_metrics"],
      "allowed_modules" => snapshot["allowed_modules"],
      "loaded_module_hashes" => snapshot["loaded_module_hashes"]
    }
  end

  defp http_response(document, request, opts) do
    body =
      if is_binary(document),
        do: document,
        else: document |> :json.encode() |> IO.iodata_to_binary()

    additional = Keyword.get(opts, :headers, [])
    content_length = Keyword.get(opts, :content_length, Integer.to_string(byte_size(body)))

    %{
      status: 200,
      headers: [
        {"content-type", "application/json; charset=utf-8"},
        {"content-length", content_length},
        {"connection", "close"}
        | additional
      ],
      body: body,
      peer_certificate_sha256: Keyword.fetch!(opts, :pin),
      effective_url: request.url,
      redirect_count: 0
    }
  end
end
