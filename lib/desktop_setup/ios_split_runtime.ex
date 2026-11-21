defmodule DesktopSetup.IosSplitRuntime do
  @moduledoc false

  alias DesktopSetup.{IosScaffold, RuntimeManifest}

  @directory "desktop-split-runtime"
  @manifest "ios-runtime.manifest"
  @profiles ~w(none turso exqlite)
  @core ~w(liberlang_core liberlang_nif_registry)
  @legacy "      - framework: liberlang.xcframework\n        embed: false\n"
  @block ~r/^      # desktop_setup split runtime start\n(?:      - framework: desktop-split-runtime\/[0-9a-f]{64}\/[a-z_]+\.xcframework\n        embed: false\n){2,3}      # desktop_setup split runtime end\n/m

  def stage(manifest_path, destination, profile, opts \\ [])

  def stage(manifest_path, destination, "turso_ex", opts),
    do: stage(manifest_path, destination, "turso", opts)

  def stage(manifest_path, destination, profile, opts) when profile in @profiles do
    destination = Path.expand(destination)
    manifest_path = Path.expand(manifest_path)
    source = Path.dirname(manifest_path)

    with {:ok, contents} <- read_manifest(manifest_path),
         {:ok, manifest} <- parse(contents, profile),
         :ok <- RuntimeManifest.validate_source_artifacts(manifest, source),
         id <- sha256(contents),
         references <- references(profile, id),
         {:ok, patch} <- xcodegen_patch(destination, references, opts[:configure_xcodegen]),
         :ok <- regular_directory(destination),
         {:ok, root} <- ensure_root(destination),
         :ok <- install(root, id, contents, manifest, source),
         :ok <- configure(destination, patch) do
      {:ok,
       %{profile: profile, manifest_sha256: id, references: references, root: Path.join(root, id)}}
    end
  end

  def stage(_manifest_path, _destination, _profile, _opts), do: {:error, :invalid_profile}

  def selected_in_scaffold?(destination) do
    case File.read(Path.join(destination, "project.yml")) do
      {:ok, spec} -> String.contains?(spec, [@directory <> "/", "# desktop_setup split runtime"])
      _ -> false
    end
  end

  def validate_scaffold(destination, profile \\ :selected)

  def validate_scaffold(destination, "turso_ex"), do: validate_scaffold(destination, "turso")

  def validate_scaffold(destination, profile) when profile in [:selected | @profiles] do
    with {:ok, spec} <- File.read(Path.join(destination, "project.yml")),
         [block] <- runtime_blocks(spec),
         [_, id] <- Regex.run(~r/desktop-split-runtime\/([0-9a-f]{64})\//, block),
         root <- Path.join([destination, @directory, id]),
         :ok <- regular_directory(Path.join(destination, @directory)),
         :ok <- regular_directory(root),
         {:ok, contents} <- read_manifest(Path.join(root, @manifest)),
         true <- sha256(contents) == id,
         {:ok, %{"fields" => %{"context.nif.profile" => stored}}} <-
           RuntimeManifest.parse(contents),
         requested <- if(profile == :selected, do: canonical_profile(stored), else: profile),
         true <- requested in @profiles,
         true <- block == block(references(requested, id)),
         {:ok, manifest} <- parse(contents, requested),
         :ok <- RuntimeManifest.validate_source_artifacts(manifest, root) do
      :ok
    else
      _ -> {:error, :invalid_split_runtime_scaffold}
    end
  end

  defp parse(contents, profile) do
    with {:ok, %{"fields" => fields, "artifacts" => artifacts} = manifest} <-
           RuntimeManifest.parse(contents),
         %{
           "platform" => "ios",
           "context.runtime_layout" => "split",
           "context.nif.profile" => stored,
           "context.openssl.version" => openssl_version
         } <- fields,
         true <- canonical_profile(stored) == profile,
         true <- supported_openssl?(openssl_version),
         true <- selected_artifacts?(artifacts, profile) do
      {:ok, manifest}
    else
      _ -> {:error, :invalid_split_manifest_or_profile}
    end
  end

  defp supported_openssl?(version) when is_binary(version) do
    case Version.parse(version) do
      {:ok, %Version{major: 3, minor: 5, patch: patch, pre: [], build: nil}} when patch >= 9 ->
        true

      _ ->
        false
    end
  end

  defp supported_openssl?(_), do: false

  defp selected_artifacts?(artifacts, profile) do
    expected =
      for name <- frameworks(profile),
          file <- [
            "Info.plist",
            "ios-arm64/#{name}.a",
            "ios-arm64-simulator/#{name}.a"
          ],
          do: "#{name}.xcframework/#{file}"

    Enum.sort(Enum.map(artifacts, & &1["path"])) == Enum.sort(expected) and
      Enum.all?(artifacts, fn artifact ->
        artifact["role"] == "xcframework_file" and
          artifact["destination"] == "xcodegen/" <> artifact["path"]
      end)
  end

  defp frameworks("none"), do: @core
  defp frameworks("turso"), do: @core ++ ["libturso_ex"]
  defp frameworks("exqlite"), do: @core ++ ["libexqlite"]

  defp canonical_profile("turso_ex"), do: "turso"
  defp canonical_profile(profile), do: profile

  defp references(profile, id),
    do: Enum.map(frameworks(profile), &Path.join([@directory, id, &1 <> ".xcframework"]))

  defp block(references) do
    "      # desktop_setup split runtime start\n" <>
      Enum.map_join(references, &"      - framework: #{&1}\n        embed: false\n") <>
      "      # desktop_setup split runtime end\n"
  end

  defp xcodegen_patch(_destination, _references, option) when option != true, do: {:ok, nil}

  defp xcodegen_patch(destination, references, true) do
    path = Path.join(destination, "project.yml")

    with false <- IosScaffold.xcode_project_generated?(destination),
         true <- IosScaffold.marker?(destination),
         :ok <- IosScaffold.validate(destination),
         {:ok, contents} <- File.read(path),
         [existing] <- runtime_blocks(contents) do
      {:ok, {path, contents, String.replace(contents, existing, block(references))}}
    else
      _ -> {:error, :unmanaged_or_modified_xcodegen_scaffold}
    end
  end

  defp runtime_blocks(contents) do
    split = Regex.scan(@block, contents) |> List.flatten()
    count = length(:binary.matches(contents, @legacy))
    split ++ List.duplicate(@legacy, count)
  end

  defp configure(_destination, nil), do: :ok
  defp configure(_destination, {_path, contents, contents}), do: :ok

  defp configure(destination, {path, previous, updated}) do
    with false <- IosScaffold.xcode_project_generated?(destination),
         :ok <- IosScaffold.validate(destination),
         {:ok, ^previous} <- File.read(path),
         :ok <- File.write(path, updated) do
      IosScaffold.write_marker!(destination)
    else
      _ -> {:error, :xcodegen_scaffold_changed_during_install}
    end
  end

  defp install(root, id, contents, manifest, source) do
    final = Path.join(root, id)

    case File.lstat(final) do
      {:ok, %{type: :directory}} ->
        with {:ok, ^contents} <- read_manifest(Path.join(final, @manifest)),
             :ok <- RuntimeManifest.validate_source_artifacts(manifest, final) do
          :ok
        else
          _ -> {:error, :installed_split_runtime_does_not_match}
        end

      {:error, :enoent} ->
        temporary = Path.join(root, ".stage-" <> Base.url_encode64(:crypto.strong_rand_bytes(12)))

        with :ok <- File.mkdir(temporary) do
          try do
            with :ok <- copy_files(manifest["artifacts"], source, temporary),
                 :ok <- File.write(Path.join(temporary, @manifest), contents, [:exclusive]),
                 :ok <- RuntimeManifest.validate_source_artifacts(manifest, temporary) do
              File.rename(temporary, final)
            end
          after
            File.rm_rf(temporary)
          end
        end

      _ ->
        {:error, :unsafe_split_runtime_destination}
    end
  end

  defp copy_files(artifacts, source, temporary) do
    Enum.reduce_while(artifacts, :ok, fn %{"path" => path}, :ok ->
      output = Path.join(temporary, path)

      with :ok <- File.mkdir_p(Path.dirname(output)),
           :ok <- File.cp(Path.join(source, path), output) do
        {:cont, :ok}
      else
        error -> {:halt, error}
      end
    end)
  end

  defp ensure_root(destination) do
    root = Path.join(destination, @directory)

    with :ok <- mkdir_or_existing(root),
         :ok <- regular_directory(root),
         do: {:ok, root}
  end

  defp mkdir_or_existing(path) do
    case File.mkdir(path) do
      {:error, :eexist} -> :ok
      result -> result
    end
  end

  defp regular_directory(path) do
    case File.lstat(path) do
      {:ok, %{type: :directory}} -> :ok
      _ -> {:error, :unsafe_or_missing_runtime_directory}
    end
  end

  defp read_manifest(path) do
    with {:ok, %{type: :regular, size: size}} when size <= 65_536 <- File.lstat(path),
         {:ok, contents} when byte_size(contents) <= 65_536 <- File.read(path),
         do: {:ok, contents},
         else: (_ -> {:error, :invalid_runtime_manifest_file})
  end

  defp sha256(contents), do: Base.encode16(:crypto.hash(:sha256, contents), case: :lower)
end
