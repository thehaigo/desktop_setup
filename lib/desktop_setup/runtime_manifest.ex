defmodule DesktopSetup.RuntimeManifest do
  @moduledoc """
  Inspect a runtime manifest and compare verified source artifacts with shipped templates.

  This module is read-only. It never copies or overwrites runtime files.
  """

  @format "elixir-desktop-runtime-manifest"
  @schema_version "1"
  @platforms ~w(android ios)
  @provenance ~w(unknown built_this_run reused_existing packaged_this_run)
  @artifact_fields ~w(abi api destination path provenance role sha256 size_bytes target)

  def parse(contents) when is_binary(contents) do
    with {:ok, pairs} <- parse_pairs(contents),
         {:ok, manifest} <- assemble(pairs),
         :ok <- validate_structure(manifest) do
      {:ok, manifest}
    end
  end

  def parse(_), do: {:error, %{reason: :invalid_manifest}}

  def inspect_manifest(contents, source_root, receiver_root)
      when is_binary(source_root) and is_binary(receiver_root) do
    with {:ok, manifest} <- parse(contents),
         :ok <- validate_source_artifacts(manifest, source_root) do
      artifacts =
        Enum.map(manifest["artifacts"], fn artifact ->
          Map.merge(artifact, receiver_state(artifact, receiver_root))
        end)

      {:ok, %{"fields" => manifest["fields"], "artifacts" => artifacts}}
    end
  end

  def validate_source_artifacts(%{"artifacts" => artifacts}, source_root)
      when is_list(artifacts) and is_binary(source_root),
      do: validate_source_artifact_list(artifacts, source_root)

  def validate_source_artifacts(_, _), do: {:error, [%{reason: :invalid_manifest}]}

  defp validate_structure(%{"fields" => fields, "artifacts" => artifacts})
       when is_map(fields) and is_list(artifacts) and artifacts != [] do
    cond do
      fields["manifest_format"] != @format ->
        {:error, %{reason: :unsupported_format}}

      fields["schema_version"] != @schema_version ->
        {:error, %{reason: :unsupported_schema_version}}

      fields["platform"] not in @platforms ->
        {:error, %{reason: :invalid_platform}}

      Enum.any?(artifacts, &(not valid_artifact?(&1))) ->
        {:error, %{reason: :invalid_artifact}}

      true ->
        :ok
    end
  end

  defp validate_structure(_), do: {:error, %{reason: :invalid_manifest}}

  defp parse_pairs(contents) do
    contents
    |> String.split("\n", trim: true)
    |> Enum.reduce_while({:ok, %{}}, fn line, {:ok, acc} ->
      line = String.trim_trailing(line, "\r")

      case String.split(line, "=", parts: 2) do
        [key, value] when key != "" ->
          cond do
            not Regex.match?(~r/\A[a-zA-Z0-9_.-]+\z/, key) ->
              {:halt, {:error, %{reason: :invalid_key}}}

            Map.has_key?(acc, key) ->
              {:halt, {:error, %{reason: :duplicate_key, key: key}}}

            invalid_value?(value) ->
              {:halt, {:error, %{reason: :invalid_value, key: key}}}

            true ->
              {:cont, {:ok, Map.put(acc, key, value)}}
          end

        _ ->
          {:halt, {:error, %{reason: :malformed_line}}}
      end
    end)
  end

  defp assemble(pairs) do
    {field_pairs, artifact_pairs} =
      Enum.split_with(pairs, fn {key, _} -> not String.starts_with?(key, "artifact.") end)

    with {:ok, grouped} <- group_artifacts(artifact_pairs),
         indexes <- grouped |> Map.keys() |> Enum.sort(),
         true <-
           indexes == if(indexes == [], do: [], else: Enum.to_list(0..(length(indexes) - 1))) do
      {:ok,
       %{
         "fields" => Map.new(field_pairs),
         "artifacts" => Enum.map(indexes, &Map.fetch!(grouped, &1))
       }}
    else
      false -> {:error, %{reason: :invalid_artifact_indexes}}
      {:error, _} = error -> error
    end
  end

  defp group_artifacts(pairs) do
    Enum.reduce_while(pairs, {:ok, %{}}, fn {key, value}, {:ok, acc} ->
      case Regex.run(~r/\Aartifact\.(\d+)\.([a-z0-9_]+)\z/, key, capture: :all_but_first) do
        [index, field] when field in @artifact_fields ->
          index = String.to_integer(index)
          {:cont, {:ok, Map.update(acc, index, %{field => value}, &Map.put(&1, field, value))}}

        _ ->
          {:halt, {:error, %{reason: :invalid_artifact_key, key: key}}}
      end
    end)
  end

  defp valid_artifact?(artifact) when is_map(artifact) do
    path = artifact["path"]
    destination = artifact["destination"]
    digest = artifact["sha256"]
    size = artifact["size_bytes"]

    safe_relative_path?(path) and
      (is_nil(destination) or safe_relative_path?(destination)) and
      is_binary(digest) and Regex.match?(~r/\A[0-9a-f]{64}\z/, digest) and
      is_binary(size) and valid_size?(size) and
      artifact["provenance"] in @provenance and
      Enum.all?(artifact, fn {key, value} ->
        key in @artifact_fields and is_binary(value) and not invalid_value?(value)
      end)
  end

  defp valid_artifact?(_), do: false

  defp validate_source_artifact_list(artifacts, source_root) do
    root = Path.expand(source_root)

    issues =
      Enum.flat_map(artifacts, fn artifact ->
        path = Path.expand(artifact["path"], root)

        cond do
          not inside_root?(path, root) ->
            [%{reason: :invalid_artifact_path, path: artifact["path"]}]

          symlink_component?(root, artifact["path"]) ->
            [%{reason: :symlink_artifact, path: artifact["path"]}]

          true ->
            verify_file(path, artifact)
        end
      end)

    case issues do
      [] -> :ok
      _ -> {:error, issues}
    end
  end

  defp verify_file(path, artifact) do
    case File.lstat(path) do
      {:ok, %{type: :regular, size: size}} ->
        digest = sha256_file!(path)

        []
        |> add_issue(digest != artifact["sha256"], %{
          reason: :digest_mismatch,
          path: artifact["path"],
          expected: artifact["sha256"],
          actual: digest
        })
        |> add_issue(Integer.to_string(size) != artifact["size_bytes"], %{
          reason: :size_mismatch,
          path: artifact["path"],
          expected: artifact["size_bytes"],
          actual: Integer.to_string(size)
        })

      {:ok, _} ->
        [%{reason: :not_regular_file, path: artifact["path"]}]

      {:error, :enoent} ->
        [%{reason: :missing_artifact, path: artifact["path"]}]

      {:error, reason} ->
        [%{reason: reason, path: artifact["path"]}]
    end
  end

  defp receiver_state(%{"destination" => destination} = artifact, receiver_root)
       when is_binary(destination) do
    root = Path.expand(receiver_root)
    path = Path.expand(destination, root)

    cond do
      not inside_root?(path, root) ->
        %{"receiver_state" => "unsafe"}

      symlink_component?(root, destination) ->
        %{"receiver_state" => "unsafe"}

      true ->
        case File.lstat(path) do
          {:ok, %{type: :regular, size: size}} ->
            digest = sha256_file!(path)

            %{
              "receiver_state" =>
                if(
                  digest == artifact["sha256"] and
                    Integer.to_string(size) == artifact["size_bytes"],
                  do: "match",
                  else: "different"
                ),
              "receiver_sha256" => digest,
              "receiver_size_bytes" => Integer.to_string(size)
            }

          {:ok, _} ->
            %{"receiver_state" => "unsafe"}

          {:error, :enoent} ->
            %{"receiver_state" => "missing"}

          {:error, reason} ->
            %{"receiver_state" => "error:#{reason}"}
        end
    end
  end

  defp receiver_state(_artifact, _receiver_root), do: %{"receiver_state" => "not_applicable"}

  defp symlink_component?(root, relative_path) do
    result =
      relative_path
      |> String.split("/")
      |> Enum.reduce_while(root, fn part, current ->
        case File.lstat(Path.join(current, part)) do
          {:ok, %{type: :symlink}} -> {:halt, :symlink}
          {:ok, _} -> {:cont, Path.join(current, part)}
          {:error, _} -> {:halt, :missing}
        end
      end)

    result == :symlink
  end

  defp safe_relative_path?(path) when is_binary(path) do
    path != "" and Path.type(path) == :relative and not String.contains?(path, ["\\", ":"]) and
      not Enum.member?(String.split(path, "/"), "..") and not invalid_value?(path)
  end

  defp safe_relative_path?(_), do: false

  defp valid_size?(size) do
    case Integer.parse(size) do
      {n, ""} when n >= 0 -> true
      _ -> false
    end
  end

  defp invalid_value?(value) when is_binary(value),
    do: String.contains?(value, ["\n", "\r", <<0>>])

  defp invalid_value?(_), do: true

  defp sha256_file!(path),
    do: path |> File.read!() |> then(&:crypto.hash(:sha256, &1)) |> Base.encode16(case: :lower)

  defp add_issue(issues, true, issue), do: issues ++ [issue]
  defp add_issue(issues, false, _issue), do: issues
  defp inside_root?(path, root), do: path == root or String.starts_with?(path, root <> "/")
end
