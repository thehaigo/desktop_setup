defmodule DesktopSetup.Devex.ObservationTest do
  use ExUnit.Case, async: true

  alias DesktopSetup.Devex.Observation

  test "adds a unique actual observation and verifies a built artifact" do
    root = fixture_root!()
    on_exit(fn -> File.rm_rf!(root) end)
    artifact = Path.join(root, "app.zip")
    contents = "release fixture"
    File.write!(artifact, contents)

    result =
      Observation.attach(%{
        "operation" => "build",
        "target" => %{"os" => "ios", "device" => :null},
        "started_at" => "2026-10-04T10:00:00Z",
        "finished_at" => "2026-10-04T10:00:01Z",
        "duration_ms" => 1000,
        "status" => "succeeded",
        "exit_code" => 0,
        "artifact_ref" => %{"path" => artifact},
        "log_ref" => :null,
        "steps" => [%{"os" => "ios", "status" => "succeeded", "exit_code" => 0}]
      })

    observation = result["observation"]
    assert observation["schema_version"] == 1
    assert observation["mode"] == "actual"
    assert observation["status"] == "success"
    assert observation["exit_code"] == 0
    assert observation["operation_id"] =~ ~r/^obs_[0-9a-f]{32}$/
    assert observation["target"] == %{"os" => "ios", "device" => :null}

    assert [
             %{
               "path" => ^artifact,
               "sha256" => digest,
               "size_bytes" => size,
               "hash_status" => "verified"
             }
           ] =
             observation["artifact_refs"]

    assert digest == Base.encode16(:crypto.hash(:sha256, contents), case: :lower)
    assert size == byte_size(contents)
    assert Enum.any?(observation["verification_evidence"], &(&1["layer"] == "release_build"))

    assert Enum.any?(
             observation["verification_evidence"],
             &(&1["layer"] == "build_artifact" and &1["status"] == "success")
           )

    next =
      Observation.attach(%{"operation" => "build", "status" => "succeeded", "exit_code" => 0})

    refute observation["operation_id"] == next["observation"]["operation_id"]
  end

  test "normalizes failure, timeout, and unsupported while preserving exit codes" do
    failed =
      attach_status("failed", 17, [
        %{"name" => "install", "status" => "failed", "exit_code" => 17}
      ])

    assert failed["status"] == "failure"
    assert failed["exit_code"] == 17
    assert hd(failed["steps"])["exit_code"] == 17

    timed_out =
      attach_status("timed_out", 124, [
        %{"name" => "launch", "status" => "timed_out", "exit_code" => 124}
      ])

    assert timed_out["status"] == "failure"
    assert timed_out["failure_kind"] == "timeout"
    assert hd(timed_out["steps"])["failure_kind"] == "timeout"
    assert timed_out["exit_code"] == 124

    unsupported = attach_status("unsupported", 1, [])
    assert unsupported["status"] == "unsupported"
  end

  test "plans keep all steps and evidence not_run and do not fingerprint artifacts" do
    root = fixture_root!()
    on_exit(fn -> File.rm_rf!(root) end)
    artifact = Path.join(root, "app.apk")
    File.write!(artifact, "do not hash during a plan")

    result =
      Observation.attach(%{
        "operation" => "run",
        "target" => %{"os" => "android", "device" => "fixture-serial"},
        "status" => "planned",
        "exit_code" => 0,
        "artifact_ref" => %{"path" => artifact},
        "commands" => [
          %{"name" => "device", "argv" => ["adb", "devices"]},
          %{"name" => "install", "argv" => ["adb", "install", artifact]}
        ],
        "steps" => []
      })

    observation = result["observation"]
    assert observation["mode"] == "plan"
    assert observation["status"] == "not_run"
    assert Enum.map(observation["steps"], & &1["status"]) == ["not_run", "not_run"]
    assert Enum.all?(observation["verification_evidence"], &(&1["status"] == "not_run"))
    assert hd(observation["artifact_refs"]) == %{"path" => artifact, "hash_status" => "not_run"}
    refute inspect(observation) =~ "sha256"
  end

  test "run observations preserve the selected and install-time iOS artifact identity" do
    root = fixture_root!()
    on_exit(fn -> File.rm_rf!(root) end)
    app = Path.join(root, "Sample.app")
    File.mkdir_p!(app)
    File.write!(Path.join(app, "Info.plist"), "fixture")

    identity = %{
      "bundle_identifier" => "org.example.sample",
      "executable" => "Sample",
      "executable_sha256" => String.duplicate("a", 64),
      "debug_dylib_sha256" => String.duplicate("b", 64),
      "app_zip_sha256" => String.duplicate("c", 64),
      "tree_sha256" => String.duplicate("d", 64)
    }

    result =
      Observation.attach(%{
        "operation" => "run",
        "target" => %{"os" => "ios", "device" => "AAAAAAAA-BBBB-CCCC-DDDD-EEEEEEEEEEEE"},
        "status" => "succeeded",
        "exit_code" => 0,
        "artifact_ref" => %{
          "path" => app,
          "selected_identity" => identity,
          "staged_identity" => identity,
          "install_identity" => identity,
          "install_path" => Path.join(root, "stage/selected.app"),
          "stage_root" => Path.join(root, "stage"),
          "install_attempted" => true,
          "identity_status" => "verified_before_install",
          "stage_cleanup" => "removed"
        },
        "steps" => [%{"name" => "install", "status" => "succeeded", "exit_code" => 0}]
      })

    [artifact_ref] = result["observation"]["artifact_refs"]
    assert artifact_ref["selected_identity"] == identity
    assert artifact_ref["staged_identity"] == identity
    assert artifact_ref["install_identity"] == identity
    assert artifact_ref["install_path"] == Path.join(root, "stage/selected.app")
    assert artifact_ref["stage_root"] == Path.join(root, "stage")
    assert artifact_ref["install_attempted"]
    assert artifact_ref["identity_status"] == "verified_before_install"
    assert artifact_ref["stage_cleanup"] == "removed"
  end

  test "a rejected preflight is blocked and leaves later runtime layers not_run" do
    observation =
      attach_status("failed", 1, [
        %{"name" => "artifact_identity", "status" => "failed", "exit_code" => 1}
      ])

    assert observation["status"] == "blocked"
    assert hd(observation["verification_evidence"])["status"] == "blocked"

    assert Enum.any?(
             observation["verification_evidence"],
             &(&1["layer"] == "webview" and &1["status"] == "not_run")
           )

    assert Enum.any?(
             observation["verification_evidence"],
             &(&1["layer"] == "liveview_websocket" and &1["status"] == "not_run")
           )

    assert Enum.any?(
             observation["verification_evidence"],
             &(&1["layer"] == "beam_otp" and &1["status"] == "not_run")
           )
  end

  test "unreadable or missing artifacts never receive a verified digest" do
    artifact = Path.join(fixture_root!(), "missing.apk")

    observation =
      attach_status(
        "succeeded",
        0,
        [%{"name" => "launch", "status" => "succeeded", "exit_code" => 0}],
        %{
          "artifact_ref" => %{"path" => artifact}
        }
      )

    assert observation["status"] == "failure"
    assert observation["failure_kind"] == "artifact_hash"
    assert [%{"hash_status" => "failed"} = ref] = observation["artifact_refs"]
    refute Map.has_key?(ref, "sha256")

    assert Enum.any?(
             observation["verification_evidence"],
             &(&1["layer"] == "native_artifact" and &1["status"] == "failure")
           )
  end

  test "directory hashing records symlinks without following their targets" do
    root = fixture_root!()
    on_exit(fn -> File.rm_rf!(root) end)
    bundle = Path.join(root, "Sample.app")
    external = Path.join(root, "external.bin")
    File.mkdir_p!(bundle)
    File.write!(Path.join(bundle, "Info.plist"), "bundle identity")
    File.write!(external, "outside one")
    File.ln_s!(external, Path.join(bundle, "external-link"))

    first = artifact_observation(bundle)
    File.write!(external, "outside two")
    second = artifact_observation(bundle)

    assert first["kind"] == "directory"
    assert first["hash_status"] == "verified"
    assert first["sha256"] == second["sha256"]
  end

  test "command secrets and environment are omitted or redacted" do
    result =
      Observation.attach(%{
        "operation" => "logs",
        "status" => "succeeded",
        "exit_code" => 0,
        "command" => ["adb", "--cookie", "cookie-sentinel", "--token=token-sentinel"],
        "environment" => %{"SECRET" => "environment-sentinel"},
        "steps" => []
      })

    json = result |> :json.encode() |> IO.iodata_to_binary()
    refute json =~ "cookie-sentinel"
    refute json =~ "token-sentinel"
    refute json =~ "environment-sentinel"
    assert result["command"] == ["adb", "--cookie", "<redacted>", "--token=<redacted>"]
    refute Map.has_key?(result, "environment")
  end

  test "log observations keep only validated sanitized records and never serialize raw output" do
    record = %{
      "timestamp" => nil,
      "timestamp_source" => "unknown",
      "source_kind" => "unknown",
      "source_kind_evidence" => "none",
      "correlation_id" => nil,
      "correlation_source" => "unknown",
      "process" => nil,
      "emitter" => nil,
      "message" => "token=<redacted>",
      "redacted" => true
    }

    result =
      Observation.attach(%{
        "operation" => "logs",
        "status" => "succeeded",
        "exit_code" => 0,
        "output_mode" => "raw",
        "raw_output" => "token=raw-secret-sentinel",
        "log_records" => [record, Map.put(record, "unexpected", "should-be-dropped")],
        "steps" => []
      })

    json = result |> :json.encode() |> IO.iodata_to_binary()
    refute json =~ "raw-secret-sentinel"
    refute json =~ "should-be-dropped"
    refute Map.has_key?(result, "raw_output")
    assert [observed_record] = result["observation"]["log_records"]
    assert observed_record["message"] == "token=<redacted>"
    assert observed_record["source_kind"] == "unknown"
  end

  test "attach re-redacts caller log records and downgrades inconsistent source claims" do
    record = %{
      "timestamp" => "2026-10-07T19:54:37Z",
      "timestamp_source" => "ios_unified_log",
      "source_kind" => "native",
      "source_kind_evidence" => "allowlisted_native_event",
      "correlation_id" => nil,
      "correlation_source" => "unknown",
      "process" => "SampleApp",
      "emitter" => "BridgeLifecycle",
      "message" => ~s({"token":"ATTACH_REDACTION_SECRET"}),
      "redacted" => false
    }

    result =
      Observation.attach(%{
        "operation" => "logs",
        "status" => "succeeded",
        "exit_code" => 0,
        "log_records" => [record],
        "steps" => []
      })

    json = result |> :json.encode() |> IO.iodata_to_binary()
    refute json =~ "ATTACH_REDACTION_SECRET"

    assert [safe_record] = result["log_records"]
    assert safe_record["message"] =~ "<redacted>"
    assert safe_record["redacted"]
    assert safe_record["source_kind"] == "unknown"
    assert safe_record["source_kind_evidence"] == "none"
    assert [observed_record] = result["observation"]["log_records"]
    assert observed_record == safe_record
  end

  test "untrusted attach drops a self-asserted BEAM OS-tag classification" do
    record = %{
      "timestamp" => "10-07 19:54:37.123",
      "timestamp_source" => "android_logcat_threadtime",
      "source_kind" => "beam",
      "source_kind_evidence" => "os_tag",
      "correlation_id" => "sha256:" <> String.duplicate("a", 64),
      "correlation_source" => "platform_process_pid",
      "process" => "com.example.app",
      "emitter" => "BEAM",
      "message" => "event=phoenix_endpoint_ready",
      "redacted" => false
    }

    result =
      Observation.attach(%{
        "operation" => "logs",
        "status" => "succeeded",
        "exit_code" => 0,
        "log_records" => [record],
        "steps" => []
      })

    assert [safe_record] = result["observation"]["log_records"]
    assert safe_record["source_kind"] == "unknown"
    assert safe_record["source_kind_evidence"] == "none"
    assert safe_record["timestamp"] == :null
    assert safe_record["timestamp_source"] == "unknown"
    assert safe_record["correlation_id"] == :null
    assert safe_record["correlation_source"] == "unknown"
    assert safe_record["process"] == :null
    assert safe_record["emitter"] == :null
    assert safe_record["message"] == "event=phoenix_endpoint_ready"
  end

  test "runtime inspection separates source fingerprint from receiver comparison" do
    root = fixture_root!()
    on_exit(fn -> File.rm_rf!(root) end)
    contents = "runtime source"
    File.write!(Path.join(root, "liberlang.a"), contents)
    File.write!(Path.join(root, "other.a"), "four")

    report = %{
      "fields" => %{"platform" => "ios", "schema_version" => "1"},
      "artifacts" => [
        %{
          "path" => "liberlang.a",
          "sha256" => Base.encode16(:crypto.hash(:sha256, contents), case: :lower),
          "size_bytes" => Integer.to_string(byte_size(contents)),
          "provenance" => "packaged_this_run",
          "receiver_state" => "different",
          "receiver_sha256" => String.duplicate("a", 64)
        },
        %{
          "path" => "other.a",
          "sha256" => Base.encode16(:crypto.hash(:sha256, "four"), case: :lower),
          "size_bytes" => "4",
          "provenance" => "unknown",
          "receiver_state" => "missing"
        }
      ]
    }

    result = Observation.runtime_manifest_result(report, root)
    observation = result["observation"]
    assert observation["operation"] == "runtime.inspect"
    assert observation["status"] == "success"

    assert Enum.any?(
             observation["verification_evidence"],
             &(&1["layer"] == "build_artifact" and &1["status"] == "success")
           )

    assert Enum.count(
             observation["verification_evidence"],
             &(&1["layer"] == "runtime_receiver" and &1["status"] == "failure")
           ) == 2

    assert Enum.at(observation["artifact_refs"], 0)["sha256"] ==
             Base.encode16(:crypto.hash(:sha256, contents), case: :lower)

    assert Enum.at(observation["artifact_refs"], 0)["receiver_sha256"] ==
             String.duplicate("a", 64)
  end

  defp attach_status(status, exit_code, steps, extra \\ %{}) do
    Map.merge(
      %{
        "operation" => "run",
        "target" => %{"os" => "android", "device" => "fixture"},
        "started_at" => "2026-10-04T10:00:00Z",
        "finished_at" => "2026-10-04T10:00:00Z",
        "duration_ms" => 0,
        "status" => status,
        "exit_code" => exit_code,
        "artifact_ref" => nil,
        "log_ref" => nil,
        "steps" => steps
      },
      extra
    )
    |> Observation.attach()
    |> Map.fetch!("observation")
  end

  defp artifact_observation(path) do
    Observation.attach(%{
      "operation" => "run",
      "status" => "succeeded",
      "exit_code" => 0,
      "artifact_ref" => %{"path" => path},
      "steps" => []
    })
    |> get_in(["observation", "artifact_refs", Access.at(0)])
  end

  defp fixture_root! do
    DesktopSetup.Test.TempDir.create!("desktop-observation")
  end
end
