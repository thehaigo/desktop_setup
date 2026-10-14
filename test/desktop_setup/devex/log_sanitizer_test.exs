defmodule DesktopSetup.Devex.LogSanitizerTest do
  use ExUnit.Case, async: true

  alias DesktopSetup.Devex.LogSanitizer

  test "uses OS provenance for native, BEAM, and WebView records and leaves Phoenix-looking tags unknown" do
    ios =
      "2026-10-07 19:54:37.123 I SampleApp[1234:abcd] " <>
        "[com.example.SampleApp:BridgeLifecycle] event=native_app_entry uptime_ms=42"

    android =
      "10-07 19:54:37.123 1234 4312 D BEAM    : token=beam-secret\n" <>
        "10-07 19:54:38.124 1234 4312 D JS      : [error] Authorization: Bearer webview-secret\n" <>
        "10-07 19:54:39.125 1234 4312 I Phoenix : event=liveview_channel_joined"

    assert {:ok, [native], _summary} =
             LogSanitizer.sanitize(ios, ios_plan(), %{"truncated" => false})

    assert native["source_kind"] == "native"
    assert native["source_kind_evidence"] == "allowlisted_native_event"
    assert native["timestamp"] == "2026-10-07 19:54:37.123"
    assert native["timestamp_source"] == "ios_unified_log"
    assert native["message"] == "event=native_app_entry uptime_ms=42"
    assert native["correlation_id"] =~ ~r/^sha256:[0-9a-f]{64}$/
    refute native["correlation_id"] =~ "1234"

    assert {:ok, [beam, webview, unknown], summary} =
             LogSanitizer.sanitize(android, android_plan(), %{"truncated" => false})

    assert beam["source_kind"] == "beam"
    assert beam["source_kind_evidence"] == "os_tag"
    assert beam["message"] == "token=<redacted>"
    assert beam["redacted"]

    assert webview["source_kind"] == "webview"
    assert webview["source_kind_evidence"] == "os_tag"
    refute webview["message"] =~ "webview-secret"

    assert unknown["source_kind"] == "unknown"
    assert unknown["source_kind_evidence"] == "none"
    assert unknown["message"] == "event=liveview_channel_joined"

    assert summary["source_kind_counts"] == %{
             "native" => 0,
             "beam" => 1,
             "phoenix" => 0,
             "webview" => 1,
             "unknown" => 1
           }

    assert Enum.all?([native, beam, webview, unknown], &LogSanitizer.valid_record?/1)
  end

  test "hashes app correlation IDs, redacts credential fields, and does not trust self-reported layer fields" do
    app_record =
      :json.encode(%{
        "schema_version" => 1,
        "timestamp" => "2026-10-07T19:54:37Z",
        "correlation_id" => "request-42",
        "message" =>
          "Authorization: Bearer auth-secret Cookie: sid=cookie-secret; theme=dark " <>
            "Set-Cookie: session=set-cookie-secret; HttpOnly token=token-secret " <>
            "access_token=access-secret password=pass-secret passwd=passwd-secret api_key=key-secret"
      })
      |> IO.iodata_to_binary()

    assert {:ok, [record], summary} =
             LogSanitizer.sanitize(app_record, ios_plan(), %{"truncated" => false})

    assert record["source_kind"] == "unknown"
    assert record["timestamp_source"] == "application_record"
    assert record["correlation_source"] == "application_record"
    assert record["correlation_id"] =~ ~r/^sha256:[0-9a-f]{64}$/
    assert record["correlation_id"] != "request-42"
    assert record["redacted"]
    assert summary["redacted_records"] == 1

    for secret <- [
          "auth-secret",
          "cookie-secret",
          "set-cookie-secret",
          "token-secret",
          "access-secret",
          "pass-secret",
          "passwd-secret",
          "key-secret",
          "request-42"
        ] do
      refute inspect(record) =~ secret
    end

    phoenix_claim =
      :json.encode(%{
        "schema_version" => 1,
        "timestamp" => "2026-10-07T19:54:37Z",
        "correlation_id" => "request-43",
        "source_kind" => "phoenix",
        "message" => "event=liveview_channel_joined"
      })
      |> IO.iodata_to_binary()

    assert {:ok, [], rejected} =
             LogSanitizer.sanitize(phoenix_claim, ios_plan(), %{"truncated" => false})

    assert rejected["rejected_records"] == 1
  end

  test "redacts common authorization, cookie, token, password, API-key, and bearer forms" do
    raw =
      "Authorization: Bearer auth-secret\n" <>
        "Cookie: sid=cookie-secret; theme=dark\n" <>
        "Set-Cookie: session=set-cookie-secret; HttpOnly\n" <>
        "token=token-secret access_token=access-secret password=pass-secret " <>
        "passwd=passwd-secret api_key=key-secret client_secret=client-secret\n" <>
        "Bearer standalone-secret"

    {sanitized, redacted?} = LogSanitizer.redact(raw)

    assert redacted?
    assert sanitized =~ "<redacted>"

    for secret <- [
          "auth-secret",
          "cookie-secret",
          "set-cookie-secret",
          "token-secret",
          "access-secret",
          "pass-secret",
          "passwd-secret",
          "key-secret",
          "client-secret",
          "standalone-secret"
        ] do
      refute sanitized =~ secret
    end
  end

  test "redacts quoted JSON fields, whole URL queries, and multiline authorization continuations" do
    json = ~s({"token":"JSON_QUOTED_SECRET","nested":{"Api-Key":"JSON_API_SECRET"}})
    {safe_json, json_redacted?} = LogSanitizer.redact(json)

    assert json_redacted?
    refute safe_json =~ "JSON_QUOTED_SECRET"
    refute safe_json =~ "JSON_API_SECRET"

    url =
      "callback https://example.test/return?auth=URL_AUTH_SECRET&key=URL_KEY_SECRET" <>
        "&code=URL_CODE_SECRET&signature=URL_SIGNATURE_SECRET&other=URL_OTHER_SECRET"

    {safe_url, url_redacted?} = LogSanitizer.redact(url)
    assert url_redacted?
    assert safe_url =~ "https://example.test/return?<redacted>"

    continuation = "Authorization:\r\n  MULTILINE_AUTH_SECRET"
    {safe_continuation, continuation_redacted?} = LogSanitizer.redact(continuation)
    assert continuation_redacted?
    refute safe_continuation =~ "MULTILINE_AUTH_SECRET"

    for secret <- [
          "JSON_QUOTED_SECRET",
          "JSON_API_SECRET",
          "URL_AUTH_SECRET",
          "URL_KEY_SECRET",
          "URL_CODE_SECRET",
          "URL_SIGNATURE_SECRET",
          "URL_OTHER_SECRET",
          "MULTILINE_AUTH_SECRET"
        ] do
      refute Enum.join([safe_json, safe_url, safe_continuation]) =~ secret
    end
  end

  test "redacts quoted secret keys inside prefixed, escaped, nested, array, and repeated JSON fragments" do
    raw =
      "before {\"token\":\"PREFIX_JSON_SECRET\",\"note\":\"keep\"} middle " <>
        "[{\"nested\":{\"api_key\":\"NESTED_JSON_SECRET\"}}, " <>
        "{\"auth\":\"escaped \\\" quote ESCAPED_JSON_SECRET\"}] after " <>
        "{\"password\":\"SECOND_FRAGMENT_SECRET\"} end"

    {safe, redacted?} = LogSanitizer.redact(raw)

    assert redacted?
    assert safe =~ "before "
    assert safe =~ " middle "
    assert safe =~ " after "
    assert safe =~ " end"

    for secret <- [
          "PREFIX_JSON_SECRET",
          "NESTED_JSON_SECRET",
          "ESCAPED_JSON_SECRET",
          "SECOND_FRAGMENT_SECRET"
        ] do
      refute safe =~ secret
    end
  end

  test "omits malformed structured fragments that contain nested secret JSON" do
    raw =
      "before {not-json {\"token\":\"INVALID_OUTER_JSON_SECRET\"} trailing} after " <>
        "{\"api_key\":\"VALID_SECOND_JSON_SECRET\"} end"

    {safe, redacted?} = LogSanitizer.redact(raw)

    assert redacted?
    assert safe =~ "before "
    assert safe =~ "<structured log fragment omitted>"
    assert safe =~ " after "
    assert safe =~ " end"
    refute safe =~ "INVALID_OUTER_JSON_SECRET"
    refute safe =~ "VALID_SECOND_JSON_SECRET"

    {safe_unclosed, unclosed_redacted?} =
      LogSanitizer.redact("prefix {malformed [token=UNCLOSED_JSON_SECRET")

    assert unclosed_redacted?
    assert safe_unclosed =~ "prefix "
    assert safe_unclosed =~ "<structured log fragment omitted>"
    refute safe_unclosed =~ "UNCLOSED_JSON_SECRET"
  end

  test "carries an empty sensitive header across separate platform records" do
    raw =
      "10-07 19:54:37.123 1234 4321 W App: Authorization:\r\n" <>
        "10-07 19:54:38.123 1234 4321 W App: MULTILINE_RECORD_SECRET\r\n" <>
        "10-07 19:54:39.123 1234 4321 I App: safe-after-header\r\n"

    assert {:ok, [header, continuation, following], summary} =
             LogSanitizer.sanitize(raw, android_plan(), %{"truncated" => false})

    assert header["message"] =~ "<redacted>"
    assert continuation["message"] == "<redacted>"
    assert continuation["redacted"]
    assert following["message"] == "safe-after-header"
    assert summary["redacted_records"] == 2
    refute inspect([header, continuation, following]) =~ "MULTILINE_RECORD_SECRET"
  end

  test "keeps an empty iOS log record pending until the next nonempty record" do
    raw =
      "2026-10-07T19:54:37Z SampleApp[1234] [com.example.SampleApp:BridgeLifecycle] Authorization:\n" <>
        "2026-10-07T19:54:38Z SampleApp[1234] [com.example.SampleApp:BridgeLifecycle] \n" <>
        "2026-10-07T19:54:39Z SampleApp[1234] [com.example.SampleApp:BridgeLifecycle] OS_RECORD_CONTINUATION_SECRET\n" <>
        "2026-10-07T19:54:40Z SampleApp[1234] [com.example.SampleApp:BridgeLifecycle] safe-after-header\n"

    assert {:ok, [header, empty, continuation, following], summary} =
             LogSanitizer.sanitize(raw, ios_plan(), %{"truncated" => false})

    assert header["message"] =~ "<redacted>"
    assert empty["message"] == ""
    assert continuation["message"] == "<redacted>"
    assert continuation["redacted"]
    assert following["message"] == "safe-after-header"
    assert summary["redacted_records"] == 2
    refute inspect([header, empty, continuation, following]) =~ "OS_RECORD_CONTINUATION_SECRET"
  end

  test "keeps authorization redaction pending through whitespace-only records" do
    raw =
      "10-07 19:54:37.123 1234 4321 W App: Authorization:\n" <>
        " \t  \n" <>
        "10-07 19:54:39.123 1234 4321 W App: WHITESPACE_RECORD_SECRET\n" <>
        "10-07 19:54:40.123 1234 4321 I App: safe-after-header\n"

    assert {:ok, [header, blank, continuation, following], summary} =
             LogSanitizer.sanitize(raw, android_plan(), %{"truncated" => false})

    assert header["message"] =~ "<redacted>"
    assert String.trim(blank["message"]) == ""
    assert continuation["message"] == "<redacted>"
    assert continuation["redacted"]
    assert following["message"] == "safe-after-header"
    assert summary["redacted_records"] == 2
    refute inspect([header, blank, continuation, following]) =~ "WHITESPACE_RECORD_SECRET"

    {safe_multiline, redacted?} =
      LogSanitizer.redact("Authorization:\n   \n \t  \nWHITESPACE_MULTILINE_SECRET")

    assert redacted?
    refute safe_multiline =~ "WHITESPACE_MULTILINE_SECRET"
  end

  test "record validation requires sanitized messages and source-consistent native events" do
    forged_native = %{
      "timestamp" => "2026-10-07T19:54:37Z",
      "timestamp_source" => "ios_unified_log",
      "source_kind" => "native",
      "source_kind_evidence" => "allowlisted_native_event",
      "correlation_id" => nil,
      "correlation_source" => "unknown",
      "process" => "SampleApp",
      "emitter" => "BridgeLifecycle",
      "message" => "not-an-allowlisted-event",
      "redacted" => false
    }

    raw_secret = Map.put(forged_native, "message", ~s({"token":"RECORD_VALIDATION_SECRET"}))

    refute LogSanitizer.valid_record?(forged_native)
    refute LogSanitizer.valid_record?(raw_secret)
  end

  test "rejects extra JSON fields, foreign target PIDs, and unknown event attributes" do
    extra_field =
      :json.encode(%{
        "schema_version" => 1,
        "timestamp" => "2026-10-07T19:54:37Z",
        "correlation_id" => "request-44",
        "message" => "password=must-not-escape",
        "debug" => "unrecognized"
      })
      |> IO.iodata_to_binary()

    assert {:ok, [], extra_summary} =
             LogSanitizer.sanitize(extra_field, ios_plan(), %{"truncated" => false})

    assert extra_summary["rejected_records"] == 1
    refute inspect(extra_summary) =~ "must-not-escape"

    wrong_pid =
      "10-07 19:54:37.123 9999 4312 D BEAM: token=not-selected"

    assert {:ok, [], pid_summary} =
             LogSanitizer.sanitize(wrong_pid, android_plan(), %{"truncated" => false})

    assert pid_summary["rejected_records"] == 1

    unknown_attribute =
      "2026-10-07T19:54:37Z SampleApp[1234] [com.example.SampleApp:BridgeLifecycle] " <>
        "event=native_app_entry token=must-not-escape"

    assert {:ok, [unknown], _} =
             LogSanitizer.sanitize(unknown_attribute, ios_plan(), %{"truncated" => false})

    assert unknown["source_kind"] == "unknown"
    refute inspect(unknown) =~ "must-not-escape"
  end

  test "bounds bytes, line count, record size, and incomplete truncated tails" do
    assert {:error, :output_exceeded_byte_limit} =
             LogSanitizer.sanitize("12345", %{ios_plan() | max_bytes: 4}, %{"truncated" => false})

    assert {:error, :output_exceeded_line_limit} =
             LogSanitizer.sanitize("one\ntwo\n", %{ios_plan() | lines: 1}, %{"truncated" => false})

    oversized = String.duplicate("x", 8_193)

    assert {:ok, [], summary} =
             LogSanitizer.sanitize(oversized, ios_plan(), %{"truncated" => false})

    assert summary["oversized_lines"] == 1
    assert summary["rejected_records"] == 1

    complete =
      "2026-10-07T19:54:37Z SampleApp[1234] [com.example.SampleApp:BridgeLifecycle] " <>
        "event=native_app_entry uptime_ms=42\n"

    assert {:ok, [record], truncated_summary} =
             LogSanitizer.sanitize(complete <> "partial", ios_plan(), %{"truncated" => true})

    assert record["source_kind"] == "native"
    assert truncated_summary["incomplete_final_line_dropped"] == 1
  end

  defp ios_plan do
    %{
      os: :ios,
      process: "SampleApp",
      pid: nil,
      subsystem: "com.example.SampleApp",
      category: "BridgeLifecycle",
      lines: 64,
      max_bytes: 16_384,
      source: "ios.simulator-unified-log"
    }
  end

  defp android_plan do
    %{
      os: :android,
      process: nil,
      pid: 1234,
      subsystem: nil,
      category: nil,
      lines: 64,
      max_bytes: 16_384,
      source: "android.logcat"
    }
  end
end
