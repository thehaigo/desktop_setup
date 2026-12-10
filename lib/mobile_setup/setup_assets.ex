defmodule MobileSetup.SetupAssets do
  @moduledoc false

  alias MobileSetup.Devex.CommandRunner

  @manifest_limit 65_536
  @file_limit 256 * 1024 * 1024
  @abi ~w(arm64-v8a armeabi-v7a x86_64)
  @ios_files ~w(
    liberlang.xcframework/Info.plist
    liberlang.xcframework/ios-arm64/liberlang.a
    liberlang.xcframework/ios-arm64_armv7/34-liberlang.a
    liberlang.xcframework/ios-arm64_x86_64-simulator/2-liberlang.a
    liberlang.xcframework/ios-arm64_x86_64-simulator/simulator-liberlang.a
  )
  @android_files Enum.flat_map(@abi, fn abi ->
                   [
                     "erlang-libs/#{abi}/liberlang.a",
                     "app/src/main/jniLibs/#{abi}/liberlang.so",
                     "app/src/main/assets/#{abi}-runtime.zip"
                   ]
                 end)

  def prepare!(project_root, manifest, platform) do
    case prepare(project_root, manifest, platform) do
      {:ok, assets} -> assets
      {:error, reason} -> Mix.raise("Setup asset preparation failed: #{inspect(reason)}")
    end
  end

  def prepare(project_root, manifest, platform, fetch \\ &download/3)

  def prepare(_project_root, nil, _platform, _fetch), do: {:ok, []}

  def prepare(project_root, manifest, platform, fetch) when platform in [:ios, :android] do
    cache = "_build/mobile_setup/setup-assets"

    with :ok <- check_directory(project_root, "native/#{platform}"),
         {:ok, assets} <- read_manifest(Path.expand(manifest, project_root), platform),
         :ok <- ensure_directory(project_root, cache) do
      assets
      |> Enum.reduce_while({:ok, []}, fn asset, {:ok, results} ->
        path = Path.join([project_root, cache, asset.sha256])

        case fetch_cached(asset, path, fetch) do
          :ok -> {:cont, {:ok, [Map.put(asset, :cache_path, path) | results]}}
          {:error, reason} -> {:halt, {:error, {asset.path, reason}}}
        end
      end)
      |> case do
        {:ok, results} -> {:ok, Enum.reverse(results)}
        error -> error
      end
    end
  end

  @doc false
  def fetch_pinned(project_root, base_url, %{sha256: digest, size: size} = pin, source)
      when is_binary(digest) and is_integer(size) and size in 1..@file_limit do
    cache = "_build/mobile_setup/setup-assets"
    name = "sha256-" <> digest

    with true <- Regex.match?(~r/\A[0-9a-f]{64}\z/, digest),
         true <- is_binary(base_url) and https_url?(base_url),
         :ok <- ensure_directory(project_root, cache) do
      path = Path.join([project_root, cache, digest])
      url = String.trim_trailing(base_url, "/") <> "/" <> name
      asset = Map.put(pin, :url, url)

      fetch =
        if source do
          fn _, temporary, _ ->
            input = Path.join(source, name)

            with :ok <- check_directory(source, "."),
                 :ok <- verified(input, asset) do
              File.cp(input, temporary)
            end
          end
        else
          &download/3
        end

      with :ok <- fetch_pinned_file(asset, path, fetch, source), do: {:ok, path}
    else
      false -> {:error, :invalid_asset_pin_or_url}
      error -> error
    end
  end

  def fetch_pinned(_, _, _, _), do: {:error, :invalid_asset_pin_or_url}

  defp fetch_pinned_file(asset, path, fetch, source) do
    case fetch_cached(asset, path, fetch) do
      {:error, reason}
      when is_nil(source) and reason in [:download_failed, :asset_size_or_checksum_mismatch] ->
        # A truncated HTTPS transfer must never leave a cached file. Retry once,
        # applying the exact same size and checksum checks to the new download.
        fetch_cached(asset, path, fetch)

      result ->
        result
    end
  end

  @doc false
  def with_input_directory(project_root, callback) do
    cache = "_build/mobile_setup/setup-assets"

    with :ok <- ensure_directory(project_root, cache) do
      with_temp(Path.join(project_root, cache), fn payload -> callback.(Path.dirname(payload)) end)
    end
  end

  @doc false
  def valid_https_url?(url) when is_binary(url) and byte_size(url) <= 1800, do: https_url?(url)
  def valid_https_url?(_), do: false

  def copy_template!(source, destination, []) do
    File.cp_r!(source, destination)
  end

  def copy_template!(source, destination, assets) do
    omit = MapSet.new(assets, & &1.path)
    copy_entries!(source, destination, "", omit)
  end

  def materialize!(root, assets) do
    case materialize(root, assets) do
      :ok -> :ok
      {:error, reason} -> Mix.raise("Setup asset installation failed: #{inspect(reason)}")
    end
  end

  def materialize(_root, []), do: :ok

  def materialize(root, assets) do
    # Check every existing destination before writing any of the requested files.
    with :ok <- each(assets, &preflight(root, &1)) do
      each(assets, &install(root, &1))
    end
  end

  defp read_manifest(path, platform) do
    with {:ok, %{type: :regular, size: size}} when size <= @manifest_limit <- File.lstat(path),
         {:ok, contents} <- File.read(path),
         true <- byte_size(contents) <= @manifest_limit,
         %{"format" => 1, "version" => version, "assets" => entries} = manifest <-
           :json.decode(contents),
         true <- map_size(manifest) == 3 and valid_version?(version) and is_list(entries),
         true <- length(entries) in 1..24,
         {:ok, assets} <- parse_entries(entries),
         selected when selected != [] <- Enum.filter(assets, &(&1.platform == platform)) do
      {:ok, selected}
    else
      _ -> {:error, :invalid_manifest_or_missing_platform}
    end
  rescue
    _ -> {:error, :invalid_manifest_or_missing_platform}
  end

  defp valid_version?(version) when is_binary(version),
    do: Regex.match?(~r/\A[A-Za-z0-9][A-Za-z0-9._-]{0,63}\z/, version)

  defp valid_version?(_), do: false

  defp parse_entries(entries) do
    parsed = Enum.map(entries, &parse_entry/1)

    with true <- Enum.all?(parsed, &is_map/1),
         true <- length(Enum.uniq_by(parsed, &{&1.platform, &1.path})) == length(parsed) do
      {:ok, parsed}
    else
      false -> {:error, :invalid_or_duplicate_asset}
    end
  end

  defp parse_entry(
         %{"platform" => platform, "path" => path, "url" => url, "sha256" => hash, "size" => size} =
           entry
       )
       when map_size(entry) == 5 and is_binary(hash) and is_integer(size) and
              size in 1..@file_limit and is_binary(url) and byte_size(url) <= 2048 do
    with {:ok, platform} <- platform_path(platform, path),
         true <- Regex.match?(~r/\A[0-9a-f]{64}\z/, hash),
         true <- https_url?(url) do
      %{platform: platform, path: path, url: url, sha256: hash, size: size}
    end
  end

  defp parse_entry(_), do: nil

  defp platform_path("ios", path) when path in @ios_files, do: {:ok, :ios}
  defp platform_path("android", path) when path in @android_files, do: {:ok, :android}
  defp platform_path(_, _), do: :error

  defp https_url?(url) do
    case URI.new(url) do
      {:ok, %URI{scheme: "https", host: host, userinfo: nil, query: nil, fragment: nil}}
      when is_binary(host) and host != "" ->
        true

      _ ->
        false
    end
  end

  defp fetch_cached(asset, path, fetch) do
    case matching_file(path, asset) do
      :ok ->
        :ok

      status when status in [:missing, :mismatch] ->
        with_temp(Path.dirname(path), fn temporary ->
          with :ok <- fetch.(asset.url, temporary, asset.size),
               :ok <- verified(temporary, asset),
               :ok <- File.rename(temporary, path) do
            :ok
          end
        end)

      error ->
        error
    end
  end

  defp download(url, temporary, size) do
    with curl when is_binary(curl) <- find_curl(),
         :ok <- check_curl_version(curl, Path.dirname(temporary)) do
      options = [
        "--disable",
        "--fail",
        "--silent",
        "--globoff",
        "--proto",
        "=https",
        "--proto-redir",
        "=https",
        "--location",
        "--max-redirs",
        "4",
        "--connect-timeout",
        "10",
        "--max-time",
        "120",
        "--max-filesize",
        Integer.to_string(size),
        "--output",
        temporary,
        "--",
        url
      ]

      case CommandRunner.run_quiet(
             %{executable: curl, args: options, cwd: Path.dirname(temporary)},
             125
           ) do
        {:ok, 0, _output} -> :ok
        _ -> {:error, :download_failed}
      end
    else
      nil -> {:error, :curl_not_found}
      error -> error
    end
  end

  defp find_curl do
    case {System.find_executable("curl"), :os.type()} do
      {"/usr/bin/curl", {:unix, :darwin}} ->
        Enum.find(
          ["/opt/homebrew/opt/curl/bin/curl", "/usr/local/opt/curl/bin/curl"],
          "/usr/bin/curl",
          &File.regular?/1
        )

      {curl, _} ->
        curl
    end
  end

  defp check_curl_version(curl, cwd) do
    with {:ok, 0, output, _} <-
           CommandRunner.run_capture_bounded(
             %{executable: curl, args: ["--disable", "--version"], cwd: cwd},
             5,
             8,
             4096
           ),
         [_, major, minor] <- Regex.run(~r/\Acurl (\d+)\.(\d+)\./, output),
         true <- {String.to_integer(major), String.to_integer(minor)} >= {8, 4} do
      :ok
    else
      _ -> {:error, :curl_8_4_or_newer_required}
    end
  end

  defp preflight(root, asset) do
    with :ok <- check_directory(root, Path.dirname(asset.path)),
         :ok <- verified(asset.cache_path, asset) do
      case matching_file(Path.join(root, asset.path), asset) do
        status when status in [:ok, :missing] -> :ok
        _ -> {:error, {asset.path, :refusing_existing_destination}}
      end
    end
  end

  defp install(root, asset) do
    destination = Path.join(root, asset.path)

    with :ok <- ensure_directory(root, Path.dirname(asset.path)) do
      case matching_file(destination, asset) do
        :ok ->
          :ok

        :missing ->
          with_temp(Path.dirname(destination), fn temporary ->
            with :ok <- File.cp(asset.cache_path, temporary),
                 :ok <- verified(temporary, asset) do
              case File.ln(temporary, destination) do
                :ok -> :ok
                {:error, :eexist} -> verified(destination, asset)
                error -> error
              end
            end
          end)

        _ ->
          {:error, {asset.path, :refusing_existing_destination}}
      end
    end
  end

  defp verified(path, asset) do
    case matching_file(path, asset) do
      :ok -> :ok
      _ -> {:error, :asset_size_or_checksum_mismatch}
    end
  end

  defp matching_file(path, asset) do
    case File.lstat(path) do
      {:ok, %{type: :regular, size: size}} when size == asset.size ->
        hash =
          path
          |> File.stream!(64 * 1024, [])
          |> Enum.reduce(:crypto.hash_init(:sha256), &:crypto.hash_update(&2, &1))
          |> :crypto.hash_final()
          |> Base.encode16(case: :lower)

        if hash == asset.sha256, do: :ok, else: :mismatch

      {:ok, %{type: :regular}} ->
        :mismatch

      {:ok, _} ->
        {:error, :unsafe_file_type}

      {:error, :enoent} ->
        :missing

      error ->
        error
    end
  rescue
    File.Error -> {:error, :unreadable_asset}
  end

  defp with_temp(directory, callback) do
    temp = Path.join(directory, ".asset-" <> Base.encode16(:crypto.strong_rand_bytes(12)))
    path = Path.join(temp, "payload")

    with :ok <- File.mkdir(temp) do
      try do
        with :ok <- File.chmod(temp, 0o700), do: callback.(path)
      after
        File.rm_rf(temp)
      end
    end
  end

  defp check_directory(root, relative), do: walk_directory(root, relative, false)
  defp ensure_directory(root, relative), do: walk_directory(root, relative, true)

  defp walk_directory(root, relative, create?) do
    paths =
      relative
      |> Path.split()
      |> Enum.scan(root, &Path.join(&2, &1))

    each([root | paths], fn path ->
      case File.lstat(path) do
        {:ok, %{type: :directory}} ->
          :ok

        {:error, :enoent} when create? and path != root ->
          case File.mkdir(path) do
            {:error, :eexist} ->
              case File.lstat(path) do
                {:ok, %{type: :directory}} -> :ok
                _ -> {:error, :unsafe_asset_directory}
              end

            result ->
              result
          end

        {:error, :enoent} when not create? and path != root ->
          :ok

        _ ->
          {:error, :unsafe_asset_directory}
      end
    end)
  end

  defp each(items, callback) do
    Enum.reduce_while(items, :ok, fn item, :ok ->
      case callback.(item) do
        :ok -> {:cont, :ok}
        {:error, _} = error -> {:halt, error}
      end
    end)
  end

  defp copy_entries!(source, destination, relative, omit) do
    for name <- File.ls!(Path.join(source, relative)),
        path = Path.join(relative, name),
        not MapSet.member?(omit, path) do
      from = Path.join(source, path)
      to = Path.join(destination, path)

      if File.lstat!(from).type == :directory do
        File.mkdir_p!(to)
        copy_entries!(source, destination, path, omit)
      else
        File.cp_r!(from, to)
      end
    end
  end
end
