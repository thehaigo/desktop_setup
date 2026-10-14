defmodule DesktopSetup.AndroidNifAssets do
  @moduledoc false

  @marker ".desktop-runtime-profile"
  @abis ["arm64-v8a", "armeabi-v7a", "x86_64"]

  def read_profile(app_root) when is_binary(app_root) do
    path = Path.join(app_root, @marker)

    case File.read(path) do
      {:ok, contents} -> parse_profile(contents)
      {:error, :enoent} -> {:ok, :template_default}
      {:error, reason} -> {:error, "Could not read #{@marker}: #{inspect(reason)}."}
    end
  end

  def apply_profile(profile, android_project_root)
      when profile in [:template_default, :none, :exqlite, :turso_ex] and
             is_binary(android_project_root) do
    assets_root = Path.join(android_project_root, "app/src/main/assets")

    case profile do
      :template_default ->
        :ok

      :none ->
        remove_exqlite_assets(assets_root)

      :exqlite ->
        validate_exqlite_assets(assets_root)

      :turso_ex ->
        remove_exqlite_assets(assets_root)
    end
  end

  def apply_profile(_, _), do: {:error, "Unsupported Android NIF profile."}

  defp parse_profile(contents) do
    with {:ok, fields} <- parse_fields(contents),
         true <- map_size(fields) == 3,
         "1" <- fields["format"] do
      case {fields["database"], fields["nifs"]} do
        {"none", "none"} ->
          {:ok, :none}

        {"sqlite", "exqlite"} ->
          {:ok, :exqlite}

        {"turso", "turso_ex"} ->
          {:ok, :turso_ex}

        _ ->
          {:error, "Invalid #{@marker}: database and NIF selection do not match."}
      end
    else
      _ -> {:error, "Invalid #{@marker}: expected format=1 and a matching database/NIF profile."}
    end
  end

  defp parse_fields(contents) do
    contents
    |> String.split("\n", trim: true)
    |> Enum.reduce_while({:ok, %{}}, fn line, {:ok, fields} ->
      case String.split(line, "=", parts: 2) do
        [key, value] when key != "" and value != "" ->
          if Map.has_key?(fields, key) do
            {:halt, {:error, :duplicate_key}}
          else
            {:cont, {:ok, Map.put(fields, key, value)}}
          end

        _ ->
          {:halt, {:error, :invalid_line}}
      end
    end)
  end

  defp remove_exqlite_assets(assets_root) do
    Enum.reduce_while(@abis, :ok, fn abi, :ok ->
      path = Path.join(assets_root, "#{abi}-nif-exqlite.zip")

      case File.rm(path) do
        :ok ->
          {:cont, :ok}

        {:error, :enoent} ->
          {:cont, :ok}

        {:error, reason} ->
          {:halt,
           {:error, "Could not remove optional Exqlite asset #{abi} (#{inspect(reason)})."}}
      end
    end)
  end

  defp validate_exqlite_assets(assets_root) do
    Enum.reduce_while(@abis, :ok, fn abi, :ok ->
      path = Path.join(assets_root, "#{abi}-nif-exqlite.zip")

      case :zip.table(String.to_charlist(path)) do
        {:ok, _entries} ->
          case DesktopSetup.AndroidRuntimeHandoff.verify_nif_archive(path, abi) do
            :ok ->
              {:cont, :ok}

            {:error, reason} ->
              {:halt,
               {:error,
                "SQLite profile asset #{Path.basename(path)} is invalid (#{inspect(reason)})."}}
          end

        {:error, reason} ->
          {:halt,
           {:error,
            "SQLite profile asset #{Path.basename(path)} is missing or invalid (#{inspect(reason)})."}}
      end
    end)
  end
end
