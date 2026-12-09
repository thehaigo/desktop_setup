defmodule DesktopSetup.Devex.Deploy.IosArtifact do
  @moduledoc false

  require Record
  Record.defrecordp(:zip_file, Record.extract(:zip_file, from_lib: "stdlib/include/zip.hrl"))

  Record.defrecordp(
    :file_info,
    Record.extract(:file_info, from_lib: "kernel/include/file.hrl")
  )

  @max_plist_bytes 1_048_576
  @plist_timeout_seconds 15
  @plutil "/usr/bin/plutil"

  def stage_export_options(source, output, runner) do
    with {:ok, %{type: :regular, size: size}} when size in 1..@max_plist_bytes <-
           File.lstat(source),
         {:ok, bytes} <- read_plist(source),
         :ok <- with_snapshot(bytes, Path.dirname(output), &export_only(&1, output, runner)) do
      :ok
    else
      _ -> {:error, "App Store export options must be a valid export-only plist (at most 1 MiB)."}
    end
  end

  def bundle_id(ipa, runner) do
    dir = Path.dirname(ipa)

    with {:ok, name, size} <- ipa_plist_entry(ipa),
         {:ok, 0, bytes} <-
           run(
             runner,
             "/usr/bin/env",
             ["-u", "UNZIP", "-u", "UNZIPOPT", "/usr/bin/unzip", "-p", ipa, literal_entry(name)],
             dir,
             {@max_plist_bytes + 1, @max_plist_bytes + 1}
           ),
         true <- byte_size(bytes) == size,
         {:ok, bundle_id} <- with_snapshot(bytes, dir, &read_bundle_id(&1, runner)) do
      {:ok, bundle_id}
    else
      _ -> {:error, "IPA bundle inspection failed: expected one valid top-level app Info.plist."}
    end
  end

  defp ipa_plist_entry(ipa) do
    with {:ok, entries} <- list_zip_entries(ipa),
         [{name, file_info(type: :regular, size: size)}] when size in 1..@max_plist_bytes <-
           plist_entries(entries),
         false <- Regex.match?(~r/[\x00-\x1f\x7f]/, name) do
      {:ok, name, size}
    end
  end

  defp list_zip_entries(ipa) do
    task = Task.async(fn -> :zip.list_dir(String.to_charlist(ipa)) end)

    case Task.yield(task, @plist_timeout_seconds * 1_000) do
      {:ok, entries} ->
        entries

      nil ->
        Task.shutdown(task, :brutal_kill)
        {:error, :zip_directory_timeout}
    end
  end

  defp plist_entries(entries) do
    for zip_file(name: entry, info: info) <- entries,
        name = List.to_string(entry),
        Regex.match?(~r|\APayload/[^/]+\.app/Info\.plist\z|, name),
        do: {name, info}
  end

  # Extract only this exact entry, with a streaming byte limit; ZIP sizes alone
  # do not enforce how much data is actually emitted during decompression.
  defp literal_entry(name), do: Regex.replace(~r/[\\\[\]*?]/, name, &("\\" <> &1))

  defp read_bundle_id(plist, runner) do
    with {:ok, "APPL"} <- extract(plist, "CFBundlePackageType", runner),
         {:ok, id} when id != "" <- extract(plist, "CFBundleIdentifier", runner),
         true <- String.trim(id) == id do
      {:ok, id}
    else
      _ -> :error
    end
  end

  defp export_only(snapshot, output, runner) do
    with {:ok, method} when method in ["app-store", "app-store-connect"] <-
           extract(snapshot, "method", runner),
         :ok <- check_destination(snapshot, runner),
         {:ok, 0, _} <-
           plutil(snapshot, ["-replace", "destination", "-string", "export"], runner),
         {:ok, bytes} <- read_plist(snapshot),
         :ok <- File.write(output, bytes, [:exclusive]) do
      :ok
    end
  end

  defp check_destination(snapshot, runner) do
    # A valid, private snapshot has already yielded a string method. Here an
    # absent destination is the Xcode default and is made explicit before use.
    case plutil(snapshot, ["-type", "destination"], runner) do
      {:ok, 1, _} ->
        :ok

      {:ok, 0, _} ->
        case extract(snapshot, "destination", runner) do
          {:ok, "export"} -> :ok
          _ -> :error
        end

      _ ->
        :error
    end
  end

  defp extract(plist, key, runner) do
    with {:ok, 0, value} <-
           plutil(plist, ["-extract", key, "raw", "-expect", "string", "-o", "-", "-n"], runner) do
      {:ok, value}
    end
  end

  defp plutil(path, args, runner) do
    run(runner, @plutil, args ++ ["--", path], Path.dirname(path), {256, 65_536})
  end

  defp run(runner, executable, args, cwd, {_lines, max_bytes} = limit) do
    command = %{
      executable: executable,
      args: args,
      cwd: cwd,
      capture_output?: true,
      capture_limit: limit
    }

    case runner.(command, @plist_timeout_seconds) do
      {:ok, status, bytes} when is_binary(bytes) and byte_size(bytes) < max_bytes ->
        {:ok, status, bytes}

      _ ->
        :error
    end
  end

  defp read_plist(path) do
    with {:ok, bytes} when is_binary(bytes) and byte_size(bytes) in 1..@max_plist_bytes <-
           File.open(path, [:read, :binary], &IO.binread(&1, @max_plist_bytes + 1)) do
      {:ok, bytes}
    end
  end

  defp with_snapshot(bytes, dir, action) do
    suffix = Base.url_encode64(:crypto.strong_rand_bytes(18), padding: false)
    path = Path.join(dir, ".desktop-deploy-#{suffix}.plist")

    with :ok <- File.write(path, bytes, [:exclusive]) do
      try do
        action.(path)
      after
        File.rm(path)
      end
    end
  end
end
