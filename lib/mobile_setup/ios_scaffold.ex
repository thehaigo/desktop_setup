defmodule MobileSetup.IosScaffold do
  @moduledoc false

  @marker ".desktop_setup_xcodegen_scaffold"
  @format "desktop_setup_xcodegen_scaffold"
  @version "1"
  @spec_files ~w(base_spec.yml project.yml project_watchos.yml skip_spec.yml)

  def marker?(root) do
    case File.lstat(Path.join(root, @marker)) do
      {:ok, %{type: :regular}} -> true
      _ -> false
    end
  end

  def xcode_project_generated?(native_project_path) do
    xcode_projects(native_project_path) != []
  end

  def xcode_projects(native_project_path) do
    native_project_path
    |> Path.join("*.xcodeproj")
    |> Path.wildcard()
    |> Enum.filter(fn project_path ->
      case File.lstat(project_path) do
        {:ok, %{type: :directory}} ->
          case File.lstat(Path.join(project_path, "project.pbxproj")) do
            {:ok, %{type: :regular}} -> true
            _ -> false
          end

        _ ->
          false
      end
    end)
  end

  def finalize_generated_project!(native_project_path) do
    unless xcode_project_generated?(native_project_path) do
      raise "XcodeGen did not produce a complete .xcodeproj; scaffold specifications were retained."
    end

    remove_owned_files!(native_project_path)
  end

  def write_marker!(root) do
    contents =
      ["format=#{@format}", "version=#{@version}"] ++
        Enum.map(@spec_files, fn file -> "#{file}=#{sha256_file!(Path.join(root, file))}" end)

    File.write!(Path.join(root, @marker), Enum.join(contents, "\n") <> "\n")
    :ok
  end

  def validate(root, options \\ []) do
    allow_missing = Keyword.get(options, :allow_missing, false)

    with {:ok, hashes} <- read_marker(root) do
      Enum.reduce_while(@spec_files, :ok, fn file, :ok ->
        path = Path.join(root, file)

        case File.lstat(path) do
          {:ok, %{type: :regular}} ->
            if sha256_file!(path) == hashes[file] do
              {:cont, :ok}
            else
              {:halt, {:error, %{reason: :modified_scaffold_file, path: file}}}
            end

          {:error, :enoent} when allow_missing ->
            {:cont, :ok}

          {:error, :enoent} ->
            {:halt, {:error, %{reason: :missing_scaffold_file, path: file}}}

          _ ->
            {:halt, {:error, %{reason: :unsafe_scaffold_file, path: file}}}
        end
      end)
    end
  end

  def remove_owned_files!(root) do
    with :ok <- validate(root, allow_missing: true),
         {:ok, hashes} <- read_marker(root) do
      Enum.each(@spec_files, fn file ->
        path = Path.join(root, file)

        case File.lstat(path) do
          {:ok, %{type: :regular}} ->
            if sha256_file!(path) != hashes[file] do
              raise "Refusing to remove modified iOS scaffold file: #{file}"
            end

            File.rm!(path)

          {:error, :enoent} ->
            :ok

          _ ->
            raise "Refusing to remove unsafe iOS scaffold file: #{file}"
        end
      end)

      File.rm!(Path.join(root, @marker))
      :ok
    else
      {:error, issue} ->
        raise "Refusing to remove unverified iOS scaffold files: #{inspect(issue)}"
    end
  end

  defp read_marker(root) do
    marker_path = Path.join(root, @marker)

    with {:ok, %{type: :regular}} <- File.lstat(marker_path),
         {:ok, contents} <- File.read(marker_path),
         {:ok, fields} <- parse_marker(contents),
         true <- fields["format"] == @format and fields["version"] == @version,
         true <- Enum.sort(Map.keys(fields)) == Enum.sort(["format", "version" | @spec_files]),
         true <- Enum.all?(@spec_files, &Regex.match?(~r/\A[0-9a-f]{64}\z/, fields[&1])) do
      {:ok, Map.take(fields, @spec_files)}
    else
      _ -> {:error, %{reason: :missing_or_invalid_scaffold_marker}}
    end
  end

  defp parse_marker(contents) do
    Enum.reduce_while(String.split(contents, "\n", trim: true), {:ok, %{}}, fn line, {:ok, acc} ->
      case String.split(line, "=", parts: 2) do
        [key, value] when key != "" and not is_map_key(acc, key) ->
          {:cont, {:ok, Map.put(acc, key, value)}}

        _ ->
          {:halt, {:error, :invalid_scaffold_marker}}
      end
    end)
  end

  defp sha256_file!(path) do
    path
    |> File.read!()
    |> then(&:crypto.hash(:sha256, &1))
    |> Base.encode16(case: :lower)
  end
end
