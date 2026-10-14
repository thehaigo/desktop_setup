defmodule DesktopSetup.Devex.LogSanitizer do
  @moduledoc """
  Converts bounded platform log text into a small, source-labelled record set.

  Source labels are conservative. Only fixed BridgeLifecycle markers, known
  platform tags, or an exact versioned application record can claim a layer;
  all other lines remain `unknown`.
  """

  @max_line_bytes 8_192
  @max_message_chars 1_024
  @max_records 2_000
  @omitted_structured_fragment "<structured log fragment omitted>"
  @max_pid 2_147_483_647
  @max_uptime_ms 9_999_999_999_999

  @source_kinds ~w(native beam phoenix webview unknown)
  @timestamp_sources ~w(ios_unified_log android_logcat_threadtime application_record unknown)
  @correlation_sources ~w(platform_process_pid application_record unknown)
  @source_evidence ~w(
    allowlisted_native_event os_tag known_webview_prefix none
  )
  @record_keys ~w(
    timestamp timestamp_source source_kind source_kind_evidence correlation_id
    correlation_source process emitter message redacted
  )

  @native_events ~w(
    beam_listener_ready listener_ready_main_handler beam_start_returned endpoint_url_received
    webview_bound webview_load_requested bridge_connection_accepted liveview_channel_joined
    liveview_reconnect_timeout liveview_reconnect_script_error http_endpoint_ready
    http_endpoint_readiness_timeout native_app_entry swiftui_root_appeared beam_start_requested
    webview_navigation_finished bridge_initialization_started bridge_initialization_completed
    app_extraction_dispatch_requested app_extraction_worker_started app_extraction_cache_miss
    app_extraction_version_mismatch app_extraction_cache_hit app_unzip_started app_unzip_completed
    app_extraction_worker_completed listener_setup_dispatched listener_setup_started
    nw_listener_start_called nw_listener_ready_callback webview_controller_construction_started
    webview_controller_constructed long_background_http_ready foreground_reinit
    short_background_reconnect long_background_webview_recreate runtime_config_loaded
    runtime_config_rejected webview_recovery_navigation_retry webview_recovery_navigation_timeout
    webview_recovery_failed
  )
  @timing_events ~w(
    native_app_entry swiftui_root_appeared beam_listener_ready listener_ready_main_handler
    beam_start_requested endpoint_url_received http_endpoint_ready webview_navigation_finished
    liveview_channel_joined bridge_initialization_started bridge_initialization_completed
    app_extraction_dispatch_requested app_extraction_worker_started app_extraction_cache_miss
    app_extraction_version_mismatch app_extraction_cache_hit app_unzip_started app_unzip_completed
    app_extraction_worker_completed listener_setup_dispatched listener_setup_started
    nw_listener_start_called nw_listener_ready_callback webview_controller_construction_started
    webview_controller_constructed
  )
  @runtime_config_keys ~w(
    defaults normal_schedulers dirty_cpu_schedulers normal_busywait dirty_cpu_busywait
  )

  @ios_line ~r/\A(?<timestamp>\d{4}-\d{2}-\d{2}(?:T|\s+)\d{2}:\d{2}:\d{2}(?:\.\d{1,9})?(?:Z|[+-]\d{2}:?\d{2})?)\s+(?:[A-Z][a-z]?\s+)?(?<process>[A-Za-z0-9._-]{1,128})\[(?<pid>\d{1,10})(?::[^\]]{1,64})?\](?:\s+\[(?<subsystem>[A-Za-z0-9._-]{1,128}):(?<category>[A-Za-z0-9._-]{1,128})\])?\s+(?<message>.*)\z/
  @android_line ~r/\A(?<timestamp>\d{2}-\d{2}\s+\d{2}:\d{2}:\d{2}\.\d{3})\s+(?<pid>\d{1,10})\s+\d{1,10}\s+[VDIWEF]\s+(?<tag>[A-Za-z0-9._-]{1,128})\s*:\s*(?<message>.*)\z/
  @event_message ~r/\Aevent=(?<event>[a-z0-9_]+)(?:\s+(?<attributes>.*))?\z/
  @secret_header ~r/\b(authorization|proxy-authorization|cookie|set-cookie)(\s*:\s*)[^\r\n]*/i
  @secret_cookie_assignment ~r/\b(cookie|set-cookie)(\s*=\s*)[^\r\n]*/i
  @secret_auth_assignment ~r/\b(authorization|proxy-authorization)(\s*[=:]\s*)(?:(?:bearer|basic)\s+)?(?:"[^"]*"|'[^']*'|[^\s,;]+)/i
  @secret_assignment ~r/\b(access[_-]?token|refresh[_-]?token|id[_-]?token|api[_-]?key|client[_-]?secret|password|passwd|secret|token|credential)(\s*[=:]\s*)(?:"[^"]*"|'[^']*'|[^\s,;]+)/i
  @bare_bearer ~r/\bBearer\s+[A-Za-z0-9._~+\/-]+=*/i
  @url_query ~r/(https?:\/\/[^\s?#]+)\?[^\s"'<>)]*/i
  @open_secret_header ~r/(?:["']?(?:authorization|proxy-authorization|cookie|set-cookie|access[_-]?token|refresh[_-]?token|id[_-]?token|api[_-]?key|client[_-]?secret|password|passwd|secret|token|credential|auth|key|code|signature)["']?)\s*[:=]\s*$/i
  @secret_json_key ~r/\A(?:authorization|proxy[_-]?authorization|cookie|set[_-]?cookie|access[_-]?token|refresh[_-]?token|id[_-]?token|api[_-]?key|client[_-]?secret|password|passwd|secret|token|credential|auth|key|code|signature|session|session[_-]?id|private[_-]?key)\z/i

  @doc false
  def sanitize(output, plan, summary)
      when is_binary(output) and is_map(plan) and is_map(summary) do
    max_bytes = plan.max_bytes
    max_lines = plan.lines
    truncated? = Map.get(summary, "truncated", false)

    cond do
      not is_integer(max_bytes) or byte_size(output) > max_bytes ->
        {:error, :output_exceeded_byte_limit}

      not is_integer(max_lines) or max_lines < 1 ->
        {:error, :invalid_line_limit}

      true ->
        output
        |> normalize_newlines()
        |> split_bounded_lines(max_lines)
        |> finish_lines(plan, truncated?, output)
    end
  end

  def sanitize(_, _, _), do: {:error, :invalid_output}

  @doc false
  def sanitize_record(record) when is_map(record) do
    if valid_record_shape?(record) do
      {message, redacted?} = redact(record["message"])

      record =
        record
        |> Map.put("message", message)
        |> Map.put("redacted", record["redacted"] or redacted?)
        |> normalize_record_source()

      if valid_record_shape?(record) and valid_record_relationships?(record), do: record
    end
  end

  def sanitize_record(_), do: nil

  @doc false
  def sanitize_attached_record(record) when is_map(record) do
    case sanitize_record(record) do
      safe when is_map(safe) ->
        safe
        |> Map.put("timestamp", nil)
        |> Map.put("timestamp_source", "unknown")
        |> Map.put("source_kind", "unknown")
        |> Map.put("source_kind_evidence", "none")
        |> Map.put("correlation_id", nil)
        |> Map.put("correlation_source", "unknown")
        |> Map.put("process", nil)
        |> Map.put("emitter", nil)

      _ ->
        nil
    end
  end

  def sanitize_attached_record(_), do: nil

  @doc false
  def valid_record?(record) when is_map(record) do
    # This validates the serialized shape and internal consistency only. It is
    # not proof that a caller-supplied record came from the operating system.
    sanitize_record(record) == record
  end

  def valid_record?(_), do: false

  defp valid_record_shape?(record) when is_map(record) do
    Map.keys(record) |> Enum.sort() == Enum.sort(@record_keys) and
      (is_nil(record["timestamp"]) or safe_timestamp?(record["timestamp"])) and
      record["timestamp_source"] in @timestamp_sources and
      record["source_kind"] in @source_kinds and
      record["source_kind_evidence"] in @source_evidence and
      valid_source_evidence?(record["source_kind"], record["source_kind_evidence"]) and
      (is_nil(record["correlation_id"]) or safe_correlation?(record["correlation_id"])) and
      record["correlation_source"] in @correlation_sources and
      (is_nil(record["process"]) or safe_identifier?(record["process"])) and
      (is_nil(record["emitter"]) or safe_identifier?(record["emitter"])) and
      is_binary(record["message"]) and byte_size(record["message"]) <= 4_096 and
      is_boolean(record["redacted"])
  end

  defp valid_record_relationships?(record) do
    valid_timestamp_relationship?(record) and valid_correlation_relationship?(record) and
      valid_source_message_relationship?(record)
  end

  defp valid_timestamp_relationship?(%{"timestamp_source" => "unknown", "timestamp" => nil}),
    do: true

  defp valid_timestamp_relationship?(%{
         "timestamp_source" => "application_record",
         "timestamp" => timestamp
       }),
       do: is_binary(timestamp) and valid_iso8601?(timestamp)

  defp valid_timestamp_relationship?(%{"timestamp_source" => source, "timestamp" => timestamp})
       when source in ["ios_unified_log", "android_logcat_threadtime"],
       do: is_binary(timestamp)

  defp valid_timestamp_relationship?(_), do: false

  defp valid_correlation_relationship?(%{
         "correlation_source" => "unknown",
         "correlation_id" => nil
       }),
       do: true

  defp valid_correlation_relationship?(%{
         "correlation_source" => "application_record",
         "correlation_id" => id
       }),
       do: safe_correlation?(id)

  defp valid_correlation_relationship?(%{
         "correlation_source" => "platform_process_pid",
         "correlation_id" => id,
         "timestamp_source" => source
       }),
       do: safe_correlation?(id) and source in ["ios_unified_log", "android_logcat_threadtime"]

  defp valid_correlation_relationship?(_), do: false

  defp valid_source_message_relationship?(%{
         "source_kind" => "native",
         "source_kind_evidence" => "allowlisted_native_event",
         "emitter" => "BridgeLifecycle",
         "message" => message,
         "timestamp_source" => timestamp_source
       }) do
    timestamp_source in ["ios_unified_log", "application_record"] and
      valid_native_event_message?(message)
  end

  defp valid_source_message_relationship?(%{
         "source_kind" => "beam",
         "source_kind_evidence" => "os_tag",
         "emitter" => "BEAM",
         "timestamp_source" => timestamp_source
       }),
       do: timestamp_source in ["android_logcat_threadtime", "application_record"]

  defp valid_source_message_relationship?(%{
         "source_kind" => "webview",
         "source_kind_evidence" => "os_tag",
         "emitter" => "JS",
         "timestamp_source" => timestamp_source
       }),
       do: timestamp_source in ["android_logcat_threadtime", "application_record"]

  defp valid_source_message_relationship?(%{
         "source_kind" => "webview",
         "source_kind_evidence" => "known_webview_prefix",
         "emitter" => "BridgeLifecycle",
         "message" => message,
         "timestamp_source" => timestamp_source
       }) do
    timestamp_source in ["ios_unified_log", "application_record"] and
      Regex.match?(~r/\AJS\s+\[(?:debug|info|warn|error)\]/i, message)
  end

  defp valid_source_message_relationship?(%{
         "source_kind" => "unknown",
         "source_kind_evidence" => "none"
       }),
       do: true

  defp valid_source_message_relationship?(_), do: false

  defp valid_native_event_message?(message) do
    case Regex.named_captures(@event_message, message) do
      %{"event" => event} = fields when event in @native_events ->
        case parse_event_attributes(event, fields["attributes"] || "") do
          {:ok, attributes} -> Enum.join(["event=" <> event | attributes], " ") == message
          :error -> false
        end

      _ ->
        false
    end
  end

  defp normalize_record_source(record) do
    if valid_source_message_relationship?(record) do
      record
    else
      record
      |> Map.put("source_kind", "unknown")
      |> Map.put("source_kind_evidence", "none")
    end
  end

  defp valid_source_evidence?("native", "allowlisted_native_event"), do: true
  defp valid_source_evidence?("beam", "os_tag"), do: true

  defp valid_source_evidence?("webview", evidence),
    do: evidence in ["os_tag", "known_webview_prefix"]

  defp valid_source_evidence?("unknown", "none"), do: true
  defp valid_source_evidence?(_, _), do: false

  @doc false
  def source_metadata(plan) do
    %{
      "platform_source" => plan.source,
      "process" => plan.process,
      "subsystem" => plan.subsystem,
      "category" => plan.category,
      "pid_filter" => plan.pid,
      "timestamp_policy" => "preserve_platform_value_without_timezone_inference",
      "source_kind_policy" =>
        "parsed marker or OS tag is a classification claim, not OS authentication; untrusted attached records are unknown"
    }
  end

  @doc false
  def redact(message) when is_binary(message) do
    {json_message, json_redacted?} = redact_json_fields(repair_utf8(message))

    sanitized =
      json_message
      |> redact_multiline_continuations()
      |> redact_url_query()
      |> redact_with_label(@secret_header)
      |> redact_with_label(@secret_cookie_assignment)
      |> redact_with_label(@secret_auth_assignment)
      |> redact_with_label(@secret_assignment)
      |> then(&Regex.replace(@bare_bearer, &1, "Bearer <redacted>"))
      |> repair_utf8()
      |> String.slice(0, @max_message_chars)

    {sanitized, json_redacted? or sanitized != message}
  end

  def redact(_), do: {"", false}

  defp redact_json_fields(message) do
    {parts, redacted?} = scan_json_fragments(message, 0, [], false)
    {parts |> Enum.reverse() |> IO.iodata_to_binary(), redacted?}
  end

  defp scan_json_fragments(message, offset, parts, redacted?)
       when offset >= byte_size(message),
       do: {parts, redacted?}

  defp scan_json_fragments(message, offset, parts, redacted?) do
    case next_json_start(message, offset) do
      nil ->
        rest = binary_part(message, offset, byte_size(message) - offset)
        {[rest | parts], redacted?}

      start ->
        prefix = binary_part(message, offset, start - offset)

        case json_fragment_end(message, start) do
          {:ok, ending} ->
            length = ending - start + 1
            fragment = binary_part(message, start, length)

            case decode_json_value(fragment) do
              {:ok, value} ->
                {safe_value, fragment_redacted?} = redact_json_value(value)

                replacement =
                  if fragment_redacted? do
                    :json.encode(safe_value) |> IO.iodata_to_binary()
                  else
                    fragment
                  end

                scan_json_fragments(
                  message,
                  ending + 1,
                  [replacement, prefix | parts],
                  redacted? or fragment_redacted?
                )

              _ ->
                scan_json_fragments(
                  message,
                  ending + 1,
                  [@omitted_structured_fragment, prefix | parts],
                  true
                )
            end

          :error ->
            {[@omitted_structured_fragment, prefix | parts], true}
        end
    end
  end

  defp next_json_start(message, offset) when offset < byte_size(message) do
    case :binary.at(message, offset) do
      char when char in [?{, ?[] -> offset
      _ -> next_json_start(message, offset + 1)
    end
  end

  defp next_json_start(_message, _offset), do: nil

  defp json_fragment_end(message, start) do
    opener = :binary.at(message, start)
    closer = if opener == ?{, do: ?}, else: ?]
    scan_json_fragment_end(message, start + 1, [closer], false, false)
  end

  defp scan_json_fragment_end(message, index, _stack, _in_string?, _escaped?)
       when index >= byte_size(message),
       do: :error

  defp scan_json_fragment_end(message, index, stack, true, true),
    do: scan_json_fragment_end(message, index + 1, stack, true, false)

  defp scan_json_fragment_end(message, index, stack, true, false) do
    case :binary.at(message, index) do
      ?\\ -> scan_json_fragment_end(message, index + 1, stack, true, true)
      ?" -> scan_json_fragment_end(message, index + 1, stack, false, false)
      _ -> scan_json_fragment_end(message, index + 1, stack, true, false)
    end
  end

  defp scan_json_fragment_end(message, index, stack, false, false) do
    case :binary.at(message, index) do
      ?" ->
        scan_json_fragment_end(message, index + 1, stack, true, false)

      ?{ ->
        scan_json_fragment_end(message, index + 1, [?} | stack], false, false)

      ?[ ->
        scan_json_fragment_end(message, index + 1, [?] | stack], false, false)

      closer when closer in [?}, ?]] ->
        case stack do
          [^closer] -> {:ok, index}
          [^closer | rest] -> scan_json_fragment_end(message, index + 1, rest, false, false)
          _ -> :error
        end

      _ ->
        scan_json_fragment_end(message, index + 1, stack, false, false)
    end
  end

  defp redact_json_value(value) when is_map(value) do
    Enum.reduce(value, {%{}, false}, fn {key, nested}, {acc, changed?} ->
      if sensitive_json_key?(key) do
        if nested == "<redacted>" do
          {Map.put(acc, key, nested), changed?}
        else
          {Map.put(acc, key, "<redacted>"), true}
        end
      else
        {safe_nested, nested_changed?} = redact_json_value(nested)
        {Map.put(acc, key, safe_nested), changed? or nested_changed?}
      end
    end)
  end

  defp redact_json_value(value) when is_list(value) do
    {safe_values, redacted?} =
      Enum.map_reduce(value, false, fn nested, changed? ->
        {safe_nested, nested_changed?} = redact_json_value(nested)
        {safe_nested, changed? or nested_changed?}
      end)

    {safe_values, redacted?}
  end

  defp redact_json_value(value), do: {value, false}

  defp sensitive_json_key?(key) when is_binary(key), do: Regex.match?(@secret_json_key, key)
  defp sensitive_json_key?(_), do: false

  defp redact_multiline_continuations(message) do
    {lines, _pending?} =
      message
      |> normalize_newlines()
      |> String.split("\n", trim: false)
      |> Enum.map_reduce(false, fn
        "" = line, true ->
          {line, true}

        line, true ->
          if String.trim(line) == "" do
            {line, true}
          else
            {"<redacted>", open_secret_header?(line)}
          end

        line, false ->
          {line, open_secret_header?(line)}
      end)

    Enum.join(lines, "\n")
  end

  defp redact_url_query(message) do
    Regex.replace(@url_query, message, fn _match, base -> base <> "?<redacted>" end)
  end

  defp open_secret_header?(line), do: Regex.match?(@open_secret_header, line)

  defp force_redact_record(record) do
    record
    |> Map.put("message", "<redacted>")
    |> Map.put("redacted", true)
    |> normalize_record_source()
  end

  defp redact_with_label(message, regex) do
    Regex.replace(regex, message, fn _match, label, separator ->
      label <> separator <> "<redacted>"
    end)
  end

  defp normalize_newlines(output) do
    output
    |> :binary.replace("\r\n", "\n", [:global])
    |> :binary.replace("\r", "\n", [:global])
  end

  defp split_bounded_lines(<<>>, _max_lines), do: {:ok, [], 0}

  defp split_bounded_lines(output, max_lines), do: do_split_lines(output, max_lines, [], 0)

  defp do_split_lines(<<>>, _max_lines, lines, count), do: {:ok, Enum.reverse(lines), count}

  defp do_split_lines(output, max_lines, lines, count) do
    case :binary.match(output, "\n") do
      {position, 1} when count < max_lines ->
        line = output |> binary_part(0, position) |> trim_line_end()
        rest = binary_part(output, position + 1, byte_size(output) - position - 1)
        do_split_lines(rest, max_lines, [line | lines], count + 1)

      {_, 1} ->
        {:error, :output_exceeded_line_limit}

      :nomatch when count < max_lines ->
        {:ok, Enum.reverse([trim_line_end(output) | lines]), count + 1}

      :nomatch ->
        {:error, :output_exceeded_line_limit}
    end
  end

  defp trim_line_end(<<>>), do: <<>>

  defp trim_line_end(line) do
    if :binary.last(line) == ?\r do
      binary_part(line, 0, byte_size(line) - 1)
    else
      line
    end
  end

  defp finish_lines({:error, reason}, _plan, _truncated?, _output), do: {:error, reason}

  defp finish_lines({:ok, lines, _line_count}, plan, truncated?, output) do
    incomplete? =
      truncated? and byte_size(output) > 0 and not String.ends_with?(output, ["\n", "\r"])

    lines = if incomplete?, do: Enum.drop(lines, -1), else: lines

    initial = %{
      records: [],
      accepted_records: 0,
      rejected_records: 0,
      oversized_lines: 0,
      omitted_records: 0,
      redacted_records: 0,
      redact_next_record?: false
    }

    stats = Enum.reduce(lines, initial, &sanitize_line(&1, &2, plan))
    records = Enum.reverse(stats.records)
    kinds = Enum.frequencies_by(records, & &1["source_kind"])

    {:ok, records,
     %{
       "accepted_records" => stats.accepted_records,
       "rejected_records" => stats.rejected_records,
       "oversized_lines" => stats.oversized_lines,
       "omitted_records" => stats.omitted_records,
       "redacted_records" => stats.redacted_records,
       "incomplete_final_line_dropped" => if(incomplete?, do: 1, else: 0),
       "source_kind_counts" =>
         Map.new(@source_kinds, fn kind -> {kind, Map.get(kinds, kind, 0)} end)
     }}
  end

  defp sanitize_line(line, stats, _plan) when byte_size(line) > @max_line_bytes do
    %{
      stats
      | rejected_records: stats.rejected_records + 1,
        oversized_lines: stats.oversized_lines + 1
    }
  end

  defp sanitize_line(<<>>, stats, _plan), do: stats

  defp sanitize_line(line, stats, plan) do
    case parse_line(line, plan) do
      {:ok, record} ->
        empty_continuation? =
          stats.redact_next_record? and String.trim(record["message"]) == ""

        record =
          if stats.redact_next_record? and not empty_continuation?,
            do: force_redact_record(record),
            else: record

        redact_next_record? = open_secret_header?(line) or empty_continuation?

        if stats.accepted_records >= @max_records do
          %{
            stats
            | omitted_records: stats.omitted_records + 1,
              redact_next_record?: redact_next_record?
          }
        else
          %{
            stats
            | records: [record | stats.records],
              accepted_records: stats.accepted_records + 1,
              redacted_records: stats.redacted_records + if(record["redacted"], do: 1, else: 0),
              redact_next_record?: redact_next_record?
          }
        end

      :reject ->
        %{stats | rejected_records: stats.rejected_records + 1}
    end
  end

  defp parse_line(<<"{", _::binary>> = line, plan) do
    case decode_json(line) do
      {:ok, value} -> parse_application_record(value, plan, nil)
      :error -> :reject
    end
  end

  defp parse_line(line, %{os: :ios} = plan) do
    case Regex.named_captures(@ios_line, line) do
      nil -> parse_unknown_line(line, plan)
      fields -> parse_ios_record(fields, plan)
    end
  end

  defp parse_line(line, %{os: :android} = plan) do
    case Regex.named_captures(@android_line, line) do
      nil -> parse_unknown_line(line, plan)
      fields -> parse_android_record(fields, plan)
    end
  end

  defp parse_line(line, plan), do: parse_unknown_line(line, plan)

  defp parse_ios_record(fields, plan) do
    with true <- is_nil(plan.process) or fields["process"] == plan.process,
         true <- is_nil(plan.subsystem) or fields["subsystem"] == plan.subsystem,
         true <- is_nil(plan.category) or fields["category"] == plan.category,
         {:ok, pid} <- parse_pid(fields["pid"]) do
      outer = %{
        timestamp: fields["timestamp"],
        timestamp_source: "ios_unified_log",
        process: fields["process"],
        pid: pid,
        subsystem: fields["subsystem"],
        category: fields["category"],
        emitter: fields["category"]
      }

      parse_platform_message(fields["message"], outer, plan)
    else
      _ -> :reject
    end
  end

  defp parse_android_record(fields, plan) do
    with {:ok, pid} <- parse_pid(fields["pid"], plan.pid) do
      outer = %{
        timestamp: fields["timestamp"],
        timestamp_source: "android_logcat_threadtime",
        process: nil,
        pid: pid,
        tag: fields["tag"],
        emitter: fields["tag"]
      }

      parse_platform_message(fields["message"], outer, plan)
    else
      _ -> :reject
    end
  end

  defp parse_platform_message(<<"{", _::binary>> = message, outer, plan) do
    case decode_json(message) do
      {:ok, value} -> parse_application_record(value, plan, outer)
      :error -> :reject
    end
  end

  defp parse_platform_message(message, outer, _plan) do
    cond do
      lifecycle_marker?(outer, message) ->
        parse_lifecycle_marker(message, outer)

      evidence = webview_evidence(outer, message) ->
        {:ok, platform_record(outer, "webview", evidence, message)}

      beam_tag?(outer) ->
        {:ok, platform_record(outer, "beam", "os_tag", message)}

      true ->
        {:ok, platform_record(outer, "unknown", "none", message)}
    end
  end

  defp lifecycle_marker?(%{category: "BridgeLifecycle"}, message) do
    case Regex.named_captures(@event_message, message) do
      %{"event" => event} -> event in @native_events
      _ -> false
    end
  end

  defp lifecycle_marker?(_, _), do: false

  defp parse_lifecycle_marker(message, outer) do
    case Regex.named_captures(@event_message, message) do
      %{"event" => event} = fields ->
        with true <- event in @native_events,
             {:ok, safe_attributes} <- parse_event_attributes(event, fields["attributes"] || "") do
          normalized_message = Enum.join(["event=" <> event | safe_attributes], " ")

          {:ok, platform_record(outer, "native", "allowlisted_native_event", normalized_message)}
        else
          _ -> {:ok, platform_record(outer, "unknown", "none", "event=" <> event)}
        end

      _ ->
        :reject
    end
  end

  defp parse_event_attributes(_event, ""), do: {:ok, []}

  defp parse_event_attributes(event, attributes) do
    tokens = String.split(attributes, ~r/\s+/, trim: true)

    Enum.reduce_while(tokens, {:ok, %{}}, fn token, {:ok, acc} ->
      case String.split(token, "=", parts: 2) do
        ["uptime_ms", raw] when event in @timing_events ->
          with {:ok, value} <- bounded_decimal(raw, @max_uptime_ms) do
            put_unique_attribute(acc, "uptime_ms", Integer.to_string(value))
          else
            _ -> {:halt, :error}
          end

        ["attempt", raw] when event == "webview_recovery_navigation_retry" ->
          with {:ok, value} <- bounded_decimal(raw, 20), true <- value > 0 do
            put_unique_attribute(acc, "attempt", Integer.to_string(value))
          else
            _ -> {:halt, :error}
          end

        ["config_keys", raw] when event == "runtime_config_loaded" ->
          keys = String.split(raw, ",", trim: true)

          if keys != [] and Enum.all?(keys, &(&1 in @runtime_config_keys)) and
               length(keys) == length(Enum.uniq(keys)) do
            put_unique_attribute(acc, "config_keys", Enum.join(keys, ","))
          else
            {:halt, :error}
          end

        _ ->
          {:halt, :error}
      end
    end)
    |> case do
      {:ok, values} ->
        {:ok, Enum.map(Enum.sort(values), fn {key, value} -> key <> "=" <> value end)}

      _ ->
        :error
    end
  end

  defp put_unique_attribute(acc, key, value) do
    if Map.has_key?(acc, key), do: {:halt, :error}, else: {:cont, {:ok, Map.put(acc, key, value)}}
  end

  defp parse_application_record(record, plan, outer) do
    expected_keys = ~w(schema_version timestamp correlation_id message)

    with true <- is_map(record),
         true <- Enum.sort(Map.keys(record)) == Enum.sort(expected_keys),
         1 <- record["schema_version"],
         timestamp when is_binary(timestamp) <- record["timestamp"],
         true <- valid_iso8601?(timestamp),
         correlation when is_nil(correlation) or is_binary(correlation) <-
           record["correlation_id"],
         true <- is_nil(correlation) or byte_size(correlation) in 1..128,
         message when is_binary(message) and byte_size(message) <= @max_line_bytes <-
           record["message"] do
      {safe_message, redacted?} = redact(message)
      correlation_id = if is_binary(correlation), do: hash_correlation("app", correlation)

      {source_kind, source_evidence} = source_for_outer(outer, message)

      {:ok,
       %{
         "timestamp" => timestamp,
         "timestamp_source" => "application_record",
         "source_kind" => source_kind,
         "source_kind_evidence" => source_evidence,
         "correlation_id" => correlation_id,
         "correlation_source" => if(correlation_id, do: "application_record", else: "unknown"),
         "process" => outer_process(outer, plan),
         "emitter" => outer_emitter(outer),
         "message" => safe_message,
         "redacted" => redacted?
       }}
    else
      _ -> :reject
    end
  end

  defp parse_unknown_line(line, plan) do
    {message, redacted?} = redact(line)

    {:ok,
     %{
       "timestamp" => nil,
       "timestamp_source" => "unknown",
       "source_kind" => "unknown",
       "source_kind_evidence" => "none",
       "correlation_id" => nil,
       "correlation_source" => "unknown",
       "process" => plan.process,
       "emitter" => nil,
       "message" => message,
       "redacted" => redacted?
     }}
  end

  defp platform_record(outer, source_kind, evidence, message) do
    {safe_message, redacted?} = redact(message)
    pid = Map.get(outer, :pid)
    process = Map.get(outer, :process)
    correlation_id = if is_integer(pid), do: hash_correlation("platform", "#{process}:#{pid}")

    %{
      "timestamp" => Map.get(outer, :timestamp),
      "timestamp_source" => Map.get(outer, :timestamp_source, "unknown"),
      "source_kind" => source_kind,
      "source_kind_evidence" => evidence,
      "correlation_id" => correlation_id,
      "correlation_source" => if(correlation_id, do: "platform_process_pid", else: "unknown"),
      "process" => process,
      "emitter" => Map.get(outer, :emitter) || Map.get(outer, :tag),
      "message" => safe_message,
      "redacted" => redacted?
    }
  end

  defp webview_evidence(%{tag: "JS"}, _message), do: "os_tag"

  defp webview_evidence(%{category: "BridgeLifecycle"}, message) do
    if Regex.match?(~r/\AJS\s+\[(?:debug|info|warn|error)\]/i, message) do
      "known_webview_prefix"
    end
  end

  defp webview_evidence(_, _), do: nil

  defp beam_tag?(%{tag: "BEAM"}), do: true
  defp beam_tag?(_), do: false

  defp outer_process(%{process: process}, _plan), do: process
  defp outer_process(_, plan), do: plan.process
  defp outer_emitter(%{emitter: emitter}), do: emitter
  defp outer_emitter(_), do: nil

  defp hash_correlation(namespace, value) do
    digest = :crypto.hash(:sha256, namespace <> <<0>> <> value) |> Base.encode16(case: :lower)
    "sha256:" <> digest
  end

  defp source_for_outer(%{tag: "BEAM"}, _message), do: {"beam", "os_tag"}
  defp source_for_outer(%{tag: "JS"}, _message), do: {"webview", "os_tag"}

  defp source_for_outer(%{category: "BridgeLifecycle"}, message) do
    case Regex.named_captures(@event_message, message) do
      %{"event" => event} when event in @native_events -> {"native", "allowlisted_native_event"}
      _ -> {"unknown", "none"}
    end
  end

  defp source_for_outer(_, _), do: {"unknown", "none"}

  defp parse_pid(raw, expected \\ nil) do
    case Integer.parse(raw) do
      {pid, ""} when pid > 0 and pid <= @max_pid and (is_nil(expected) or pid == expected) ->
        {:ok, pid}

      _ ->
        :error
    end
  end

  defp bounded_decimal(raw, maximum) when byte_size(raw) in 1..13 do
    if Regex.match?(~r/\A\d+\z/, raw) do
      case Integer.parse(raw) do
        {value, ""} when value <= maximum -> {:ok, value}
        _ -> :error
      end
    else
      :error
    end
  end

  defp bounded_decimal(_, _), do: :error

  defp valid_iso8601?(timestamp) when byte_size(timestamp) <= 64 do
    case DateTime.from_iso8601(timestamp) do
      {:ok, _datetime, _offset} -> true
      _ -> false
    end
  end

  defp valid_iso8601?(_), do: false

  defp safe_timestamp?(timestamp) when is_binary(timestamp) and byte_size(timestamp) <= 64 do
    Regex.match?(~r/\A[0-9TtZz:+.\- ]+\z/, timestamp)
  end

  defp safe_timestamp?(_), do: false

  defp safe_correlation?(value) when is_binary(value) and byte_size(value) == 71 do
    String.starts_with?(value, "sha256:") and
      String.match?(binary_part(value, 7, 64), ~r/\A[0-9a-f]{64}\z/)
  end

  defp safe_correlation?(_), do: false

  defp safe_identifier?(value) when is_binary(value) and byte_size(value) <= 128 do
    Regex.match?(~r/\A[A-Za-z0-9._-]+\z/, value)
  end

  defp safe_identifier?(_), do: false

  defp decode_json(line) do
    case :json.decode(line) do
      map when is_map(map) -> {:ok, map}
      _ -> :error
    end
  rescue
    _ -> :error
  catch
    _, _ -> :error
  end

  defp decode_json_value(line) do
    {:ok, :json.decode(line)}
  rescue
    _ -> :error
  catch
    _, _ -> :error
  end

  defp repair_utf8(message) do
    if String.valid?(message), do: message, else: String.replace_invalid(message, "�")
  end
end
