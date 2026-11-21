defmodule DesktopSetup.TursoScaffold do
  @moduledoc false

  @packages [
    {:turso_ex, :turso_ex, nil},
    {:turso_ex_ios_device, :turso_ex_ios_device, "native-assets/ios-device"},
    {:turso_ex_ios_simulator, :turso_ex_ios_simulator, "native-assets/ios-simulator"},
    {:turso_ex_android_arm64, :turso_ex_android_arm64, "native-assets/android-arm64-v8a"}
  ]
  @runtime_profile ".desktop-runtime-profile"
  @sqlite_runtime_profile "format=1\ndatabase=sqlite\nnifs=exqlite\n"
  @turso_runtime_profile "format=1\ndatabase=turso\nnifs=turso_ex\n"

  @doc false
  def resolve_source_path(option_path, project_root, mix_contents)
      when is_binary(project_root) and is_binary(mix_contents) do
    path =
      case option_path do
        path when is_binary(path) -> Path.expand(path, project_root)
        nil -> existing_source_path(mix_contents, project_root)
      end

    if is_binary(path) do
      validate_source_path(path)
    else
      {:error,
       "The Turso database requires an explicit local TursoEx checkout. Pass --turso-ex-path PATH."}
    end
  end

  @doc false
  def validate_source_path(path) when is_binary(path) do
    root_mix = Path.join(path, "mix.exs")

    with {:ok, root_contents} <- File.read(root_mix),
         :ok <- validate_project(root_contents, :turso_ex, path),
         :ok <- validate_asset_project(path, :turso_ex_ios_device, "native-assets/ios-device"),
         :ok <-
           validate_asset_project(path, :turso_ex_ios_simulator, "native-assets/ios-simulator"),
         :ok <-
           validate_asset_project(
             path,
             :turso_ex_android_arm64,
             "native-assets/android-arm64-v8a"
           ) do
      {:ok, Path.expand(path)}
    else
      {:error, _} = error -> error
      _ -> {:error, "The --turso-ex-path must point to a valid local TursoEx checkout."}
    end
  end

  @doc false
  def turso_profile?(project_root) when is_binary(project_root) do
    case File.read(Path.join(project_root, ".desktop-runtime-profile")) do
      {:ok, contents} ->
        fields =
          contents
          |> String.split(~r/\r?\n/, trim: true)
          |> Enum.map(&String.split(&1, "=", parts: 2))
          |> Enum.filter(&(length(&1) == 2))
          |> Map.new(fn [key, value] -> {key, value} end)

        fields["format"] == "1" and fields["database"] == "turso" and
          fields["nifs"] == "turso_ex"

      _ ->
        false
    end
  end

  @doc false
  def validate_turso_runtime_profile_transition(project_root) when is_binary(project_root) do
    profile_path = Path.join(project_root, @runtime_profile)

    case File.lstat(profile_path) do
      {:error, :enoent} ->
        :ok

      {:ok, %{type: :regular}} ->
        case File.read(profile_path) do
          {:ok, contents} when contents in [@sqlite_runtime_profile, @turso_runtime_profile] ->
            :ok

          _ ->
            {:error,
             "Refusing to replace an unknown #{@runtime_profile}; only the generated SQLite or Turso profile can be changed automatically."}
        end

      _ ->
        {:error, "Refusing to replace an unsafe #{@runtime_profile} file."}
    end
  end

  @doc false
  def write_turso_runtime_profile(project_root) when is_binary(project_root) do
    with :ok <- validate_turso_runtime_profile_transition(project_root) do
      profile_path = Path.join(project_root, @runtime_profile)

      case File.lstat(profile_path) do
        {:error, :enoent} ->
          case File.write(profile_path, @turso_runtime_profile, [:exclusive]) do
            :ok ->
              :ok

            {:error, reason} ->
              {:error, "Could not write #{@runtime_profile}: #{inspect(reason)}."}
          end

        {:ok, %{type: :regular}} ->
          case File.read(profile_path) do
            {:ok, @turso_runtime_profile} ->
              :ok

            {:ok, @sqlite_runtime_profile} ->
              case File.write(profile_path, @turso_runtime_profile) do
                :ok ->
                  :ok

                {:error, reason} ->
                  {:error, "Could not update #{@runtime_profile}: #{inspect(reason)}."}
              end

            _ ->
              {:error, "Refusing to replace an unknown #{@runtime_profile}."}
          end

        _ ->
          {:error, "Refusing to replace an unsafe #{@runtime_profile} file."}
      end
    end
  end

  @doc false
  def validate_ios_runtime(native_project_root) when is_binary(native_project_root) do
    if DesktopSetup.IosSplitRuntime.selected_in_scaffold?(native_project_root) do
      case DesktopSetup.IosSplitRuntime.validate_scaffold(native_project_root, "turso_ex") do
        :ok -> :ok
        _ -> {:error, "The selected split iOS runtime is not a verified TursoEx package."}
      end
    else
      validate_bundled_ios_runtime(native_project_root)
    end
  end

  defp validate_bundled_ios_runtime(native_project_root) do
    manifest_path = Path.join(native_project_root, "ios-runtime.manifest")

    with {:ok, manifest} <- File.read(manifest_path),
         true <- manifest_field?(manifest, "context.app.database_requirement", "turso"),
         true <- manifest_field?(manifest, "context.nif.profile", "turso_ex"),
         true <- Regex.match?(~r/^artifact\.0\.target=ios-arm64$/m, manifest),
         true <- Regex.match?(~r/^artifact\.1\.target=iossimulator-arm64$/m, manifest),
         true <-
           Regex.match?(
             ~r/^context\.target\.0\.static_library\.\d+\.path=.*turso_ex\.a$/m,
             manifest
           ),
         true <-
           Regex.match?(
             ~r/^context\.target\.1\.static_library\.\d+\.path=.*turso_ex\.a$/m,
             manifest
           ),
         :ok <- verify_ios_runtime_checksums(native_project_root) do
      :ok
    else
      _ ->
        {:error,
         "The iOS runtime does not contain the TursoEx static NIF for both device and Simulator targets. Build it with the Turso runtime profile before generating the Xcode project."}
    end
  end

  @doc false
  def ensure_dependencies(contents, project_root, turso_root)
      when is_binary(contents) and is_binary(project_root) and is_binary(turso_root) do
    contents =
      contents
      |> remove_simple_dependency(:ecto_sqlite3)
      |> remove_simple_dependency(:postgrex)

    entries =
      Enum.map(@packages, fn {dep, _app, subpath} ->
        source = if subpath, do: Path.join(turso_root, subpath), else: turso_root

        {dep, dependency_entry(dep, relative_path_between(project_root, source), subpath != nil),
         source}
      end)

    entries =
      if dependency_declared?(contents, :ecto_sql),
        do: entries,
        else: [{:ecto_sql, "{:ecto_sql, \"~> 3.13\"}", nil} | entries]

    Enum.reduce_while(entries, {:ok, contents}, fn {dep, entry, expected_source}, {:ok, acc} ->
      case existing_dependency_path(acc, dep) do
        nil ->
          if dependency_declared?(acc, dep) do
            {:halt,
             {:error,
              "The #{dep} dependency is already declared without the required local path source."}}
          else
            case insert_dependencies(acc, [entry]) do
              {:ok, updated} -> {:cont, {:ok, updated}}
              {:error, _} = error -> {:halt, error}
            end
          end

        existing_path ->
          if is_nil(expected_source) or
               Path.expand(existing_path, project_root) == Path.expand(expected_source) do
            {:cont, {:ok, acc}}
          else
            {:halt,
             {:error,
              "The #{dep} dependency already points to another source. Remove that dependency and rerun with the intended --turso-ex-path."}}
          end
      end
    end)
  end

  @doc false
  def configure_repo(contents, app_name, app_namespace)
      when is_binary(contents) and is_binary(app_name) and is_binary(app_namespace) do
    contents =
      contents
      |> String.replace("Ecto.Adapters.SQLite3", "TursoEx.Ecto")
      |> String.replace("Ecto.Adapters.Postgres", "TursoEx.Ecto")

    cond do
      not String.contains?(contents, "TursoEx.Ecto") ->
        {:error,
         "Could not find an Ecto SQLite or PostgreSQL Repo adapter to replace with TursoEx.Ecto."}

      String.contains?(contents, "def migration do") ->
        {:ok, contents}

      true ->
        migration = migration_functions(app_name, app_namespace)

        case Regex.run(~r/\nend\s*\z/, contents, return: :index) do
          [{start, length}] ->
            {:ok,
             String.slice(contents, 0, start) <>
               "\n" <> migration <> String.slice(contents, start, length)}

          _ ->
            {:error, "Could not add the Turso migration helper to the generated Repo."}
        end
    end
  end

  defp validate_asset_project(root, app, subpath) do
    package_root = Path.join(root, subpath)
    mix_file = Path.join(package_root, "mix.exs")
    archive = asset_archive_path(subpath)
    checksum_file = Path.join(package_root, "priv/native/SHA256SUMS")

    with {:ok, contents} <- File.read(mix_file),
         :ok <- validate_project(contents, app, package_root),
         true <- File.regular?(checksum_file),
         true <- File.regular?(Path.join(package_root, archive)),
         :ok <- verify_package_archive(package_root, archive) do
      :ok
    else
      {:error, :invalid_asset_checksum} ->
        {:error, "The local TursoEx checkout has an invalid #{app} archive checksum."}

      _ ->
        {:error,
         "The local TursoEx checkout is missing its #{app} native asset package or archive."}
    end
  end

  defp verify_package_archive(package_root, archive) do
    checksum_path = Path.join(package_root, "priv/native/SHA256SUMS")

    with {:ok, contents} <- File.read(checksum_path),
         expected when is_binary(expected) <- checksum_for(contents, archive),
         actual <- file_sha256(Path.join(package_root, archive)),
         true <- actual == expected do
      :ok
    else
      _ -> {:error, :invalid_asset_checksum}
    end
  end

  defp checksum_for(contents, expected_path) do
    matches =
      contents
      |> String.split(~r/\r?\n/, trim: true)
      |> Enum.flat_map(fn line ->
        case String.split(line, ~r/\s+/, parts: 2, trim: true) do
          [sha256, path] ->
            if String.trim_leading(path, "*") == expected_path, do: [sha256], else: []

          _ ->
            []
        end
      end)

    case matches do
      [sha256] ->
        if Regex.match?(~r/\A[0-9a-fA-F]{64}\z/, sha256), do: String.downcase(sha256)

      _ ->
        nil
    end
  end

  defp asset_archive_path("native-assets/ios-device"),
    do: "priv/native/ios/aarch64-apple-ios/libturso_ex.a"

  defp asset_archive_path("native-assets/ios-simulator"),
    do: "priv/native/ios/aarch64-apple-ios-sim/libturso_ex.a"

  defp asset_archive_path("native-assets/android-arm64-v8a"),
    do: "priv/native/android/aarch64-linux-android/libturso_ex.a"

  defp validate_project(contents, app, path) do
    with {:ok, ast} <- Code.string_to_quoted(contents),
         true <- declares_app?(ast, app) do
      :ok
    else
      _ -> {:error, "#{path}/mix.exs does not declare app: #{inspect(app)}."}
    end
  end

  defp declares_app?(ast, app) do
    {_ast, found?} =
      Macro.prewalk(ast, false, fn
        {:app, _meta, [^app]} = node, _found -> {node, true}
        {:app, ^app} = node, _found -> {node, true}
        node, found -> {node, found}
      end)

    found?
  end

  defp existing_source_path(contents, project_root) do
    case existing_dependency_path(contents, :turso_ex) do
      path when is_binary(path) -> Path.expand(path, project_root)
      nil -> nil
    end
  end

  defp existing_dependency_path(contents, dep) do
    pattern = Regex.compile!("\\{\\s*:#{dep}\\s*,\\s*path:\\s*\"([^\"]+)\"")

    case Regex.run(pattern, contents, capture: :all_but_first) do
      [path] -> path
      _ -> nil
    end
  end

  defp dependency_declared?(contents, dep) do
    Regex.match?(Regex.compile!("\\{\\s*:#{dep}\\s*,"), contents)
  end

  defp manifest_field?(manifest, key, value) do
    Regex.match?(Regex.compile!("^#{Regex.escape(key)}=#{Regex.escape(value)}$", "m"), manifest)
  end

  defp verify_ios_runtime_checksums(root) do
    checksum_path = Path.join(root, "SHA256SUMS")

    expected_paths = [
      "liberlang.xcframework/Info.plist",
      "liberlang.xcframework/ios-arm64/liberlang.a",
      "liberlang.xcframework/ios-arm64-simulator/liberlang.a",
      "ios-runtime.manifest"
    ]

    with {:ok, contents} <- File.read(checksum_path) do
      entries =
        contents
        |> String.split(~r/\r?\n/, trim: true)
        |> Enum.reduce(%{}, fn line, acc ->
          case String.split(line, ~r/\s+/, parts: 2, trim: true) do
            [sha256, path] -> Map.put(acc, String.trim_leading(path, "*"), sha256)
            _ -> acc
          end
        end)

      Enum.reduce_while(expected_paths, :ok, fn path, :ok ->
        file = Path.join(root, path)

        with expected when is_binary(expected) <- Map.get(entries, path),
             true <- File.regular?(file),
             actual <- file_sha256(file),
             true <- actual == expected do
          {:cont, :ok}
        else
          _ -> {:halt, {:error, :runtime_checksum_mismatch}}
        end
      end)
    else
      _ -> {:error, :missing_runtime_checksums}
    end
  end

  defp file_sha256(path) do
    path
    |> File.read!()
    |> then(&:crypto.hash(:sha256, &1))
    |> Base.encode16(case: :lower)
  end

  defp remove_simple_dependency(contents, dep) do
    pattern = Regex.compile!("^[ \\t]*\\{:\\s*#{dep},[^\\r\\n]*\\},?\\r?\\n", "m")
    Regex.replace(pattern, contents, "")
  end

  defp dependency_entry(dep, relative, false),
    do: "{#{inspect(dep)}, path: #{inspect(relative)}}"

  defp dependency_entry(dep, relative, true),
    do: "{#{inspect(dep)}, path: #{inspect(relative)}, runtime: false}"

  defp insert_dependencies(contents, entries) do
    case Regex.run(~r/(defp deps do\r?\n)([ \t]*)\[\r?\n/, contents, capture: :all) do
      [matched, _function_opening, indent] ->
        lines = Enum.map_join(entries, "\n", &"#{indent}  #{&1},") <> "\n"
        {:ok, String.replace(contents, matched, matched <> lines, global: false)}

      _ ->
        {:error, "Could not locate the generated dependency list in mix.exs."}
    end
  end

  defp relative_path_between(base_path, target_path) do
    base_parts = Path.expand(base_path) |> Path.split()
    target_parts = Path.expand(target_path) |> Path.split()

    shared_parts =
      Enum.zip(base_parts, target_parts)
      |> Enum.take_while(fn {base_part, target_part} -> base_part == target_part end)
      |> length()

    if shared_parts == 0 do
      Path.expand(target_path)
    else
      upward = List.duplicate("..", length(base_parts) - shared_parts)
      downward = Enum.drop(target_parts, shared_parts)
      Path.join(upward ++ downward)
    end
  end

  defp migration_functions(app_name, app_namespace) do
    """
    def migration do
      migrations_path = Application.app_dir(:#{app_name}, "priv/repo/migrations")

      if File.dir?(migrations_path) do
        Ecto.Migrator.run(__MODULE__, migrations_path, :up, all: true)
      else
        compiled_migrations()
        |> Enum.sort_by(&elem(&1, 0))
        |> Enum.each(fn {version, mod} ->
          try do
            Ecto.Migrator.up(__MODULE__, version, mod)
          rescue
            error ->
              require Logger
              Logger.warning("Migration \#{inspect(mod)} v\#{version} failed: \#{inspect(error)}")
          end
        end)
      end
    end

    defp compiled_migrations do
      {:ok, modules} = :application.get_key(:#{app_name}, :modules)

      Enum.filter(modules, fn module ->
        Atom.to_string(module) |> String.contains?("#{app_namespace}.Migrations.")
      end)
      |> Enum.map(&{&1.version(), &1})
    end
    """
  end
end
