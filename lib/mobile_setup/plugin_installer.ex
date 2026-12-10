defmodule MobileSetup.PluginInstaller do
  @moduledoc false

  @state_file ".mobile-plugins.json"
  @manifest_file "mobile-plugin.json"
  @max_manifest 16_384
  @max_state 262_144
  @max_source 262_144
  @max_plugins 32
  @plugin_name_pattern ~r/\A[a-z][a-z0-9_]{0,31}\z/
  @platforms %{"ios" => ".swift", "android" => ".kt"}
  @reserved_entries ~w(MobilePluginRegistry MobilePlugins RegisteredMobilePlugin)

  def install(root, source, opts \\ []) do
    root = directory!(root)
    priv = Keyword.get_lazy(opts, :priv_root, &priv_dir/0)
    source = plugin_root!(root, priv, source)
    manifest = source |> required!(@manifest_file, @max_manifest) |> json!(@manifest_file)
    validate_plugin!(manifest, :manifest)

    with_lock(root, fn -> do_install(root, priv, source, manifest) end)
  rescue
    e in File.Error -> {:error, Exception.message(e)}
  catch
    {:plugin_error, message} -> {:error, message}
  end

  defp do_install(root, priv, source, manifest) do
    layouts = project_layouts!(root)
    state = read_optional!(root, @state_file, @max_state)
    entries = installed_plugins!(state)

    Enum.each(entries, fn {_, plugin} -> verify_sources!(root, layouts, plugin) end)

    registries =
      Enum.map(layouts, fn {os, layout} ->
        expected = registry(os, layout, entries)
        actual = read_optional!(root, layout.registry, @max_state)
        require!(actual == expected, "Plugin registry was edited: #{layout.registry}.")
        {os, layout, actual}
      end)

    {plugin, source_changes} = prepare_plugin!(root, source, manifest, entries, layouts)
    next = Map.put(entries, plugin["name"], plugin)
    validate_registry_entries!(next)

    runtime_path = "lib/mobile_native.ex"
    runtime = required!(priv, "plugin_runtime/mobile_native.ex", @max_source)
    current_runtime = read_optional!(root, runtime_path, @max_source)

    require!(
      current_runtime in [nil, runtime],
      "Existing #{runtime_path} differs from the bundled runtime; it was not overwritten."
    )

    changes =
      source_changes ++
        [{runtime_path, current_runtime, runtime}] ++
        Enum.map(registries, fn {os, layout, current} ->
          {layout.registry, current, registry(os, layout, next)}
        end) ++
        [{@state_file, state, if(entries == next, do: state, else: encode_state(next))}]

    changes = Enum.reject(changes, fn {_, old, new} -> old == new end)
    apply_changes!(root, changes, [])

    {:ok, %{name: plugin["name"], platforms: platform_names(plugin), changed?: changes != []}}
  end

  defp project_layouts!(root) do
    required!(root, "mix.exs", @max_source)

    %{app_name: app, app_namespace: namespace} =
      MobileSetup.Util.get_host_project_config([], root)

    require!(
      ident?(app, ~r/\A[a-z][a-z0-9_]*\z/) and ident?(namespace, ~r/\A[A-Z][A-Za-z0-9]*\z/),
      "Cannot derive the native package and target from mix.exs."
    )

    kotlin_package = "com.example." <> String.replace(app, "_", "")
    ios = "native/ios/#{namespace}/MobilePlugins"
    android = "native/android/app/src/main/java/" <> String.replace(kotlin_package, ".", "/")

    layouts = %{
      "ios" => %{
        dir: "native/ios",
        registry: "#{ios}/MobilePluginRegistry.swift",
        sources: "#{ios}/Installed"
      },
      "android" => %{
        dir: "native/android",
        registry: "#{android}/MobilePluginRegistry.kt",
        sources: "#{android}/MobilePluginsInstalled",
        package: kotlin_package
      }
    }

    found =
      Map.filter(layouts, fn {_, layout} ->
        case check_path!(root, layout.dir) do
          nil ->
            false

          %File.Stat{type: :directory} ->
            require!(
              read_optional!(root, layout.registry, @max_state) != nil,
              "The scaffold at #{layout.dir} does not support plugins. Update it before installing."
            )

            true

          _ ->
            invalid!("Expected native scaffold directory: #{layout.dir}.")
        end
      end)

    require!(map_size(found) > 0, "Generate a plugin-ready iOS or Android scaffold first.")
    found
  rescue
    e in RuntimeError -> invalid!(Exception.message(e))
  end

  defp plugin_root!(root, priv, source) do
    cond do
      source == "photo_picker" ->
        require!(
          match?(%File.Stat{type: :directory}, check_path!(priv, "plugins/photo_picker")),
          "The bundled photo_picker plugin is missing."
        )

        Path.join(priv, "plugins/photo_picker")

      is_binary(source) and source != "" and not String.starts_with?(source, "-") and
        not String.contains?(source, [":", <<0>>]) and
          (String.contains?(source, "/") or source == ".") ->
        directory!(Path.expand(source, root))

      true ->
        invalid!("Unknown built-in plugin. Use photo_picker or an explicit local directory path.")
    end
  end

  defp installed_plugins!(nil), do: %{}

  defp installed_plugins!(bytes) do
    case json!(bytes, @state_file) do
      %{"schema" => 1, "plugins" => plugins} = state
      when map_size(state) == 2 and is_map(plugins) and map_size(plugins) in 1..@max_plugins ->
        Enum.each(plugins, fn {name, plugin} ->
          validate_plugin!(plugin, :state)
          require!(name == plugin["name"], "Plugin name does not match its lock file key.")
        end)

        validate_registry_entries!(plugins)
        plugins

      _ ->
        invalid!("Invalid plugin lock file: #{@state_file}.")
    end
  end

  defp validate_plugin!(plugin, mode) do
    require!(is_map(plugin), "Plugin manifest must be a JSON object.")
    names = platform_names(plugin)

    require!(
      names != [] and
        Enum.sort(Map.keys(plugin)) == Enum.sort(~w(schema name version actions) ++ names),
      "Plugin metadata must contain schema, name, version, actions and an iOS or Android spec."
    )

    require!(plugin["schema"] === 1, "Unsupported plugin schema.")
    require!(ident?(plugin["name"], @plugin_name_pattern), "Invalid plugin name.")
    require!(ident?(plugin["version"], ~r/\A\d+\.\d+\.\d+\z/), "Invalid plugin version.")

    require!(
      unique_list?(plugin["actions"], 16, &ident?(&1, @plugin_name_pattern)),
      "Plugin actions must be unique identifiers."
    )

    Enum.each(names, fn os ->
      spec = plugin[os]
      keys = if mode == :state, do: ~w(digests entry sources), else: ~w(entry sources)
      require!(is_map(spec) and Enum.sort(Map.keys(spec)) == keys, "Invalid #{os} spec.")
      entry = spec["entry"]
      ext = @platforms[os]

      require!(
        ident?(entry, ~r/\A[A-Z][A-Za-z0-9]*\z/) and entry not in @reserved_entries,
        "Invalid or reserved #{os} entry name."
      )

      names? = fn name ->
        ident?(name, ~r/\A[A-Za-z][A-Za-z0-9_]*\.(swift|kt)\z/) and
          Path.extname(name) == ext and Path.rootname(name) not in @reserved_entries
      end

      require!(
        unique_list?(spec["sources"], 8, names?) and (entry <> ext) in spec["sources"],
        "Invalid #{os} source names or missing #{entry}#{ext}."
      )

      if mode == :state do
        digests = spec["digests"]

        require!(
          is_map(digests) and Enum.sort(Map.keys(digests)) == Enum.sort(spec["sources"]) and
            Enum.all?(Map.values(digests), &match?(<<_::binary-size(64)>>, &1)) and
            Enum.all?(Map.values(digests), &Regex.match?(~r/\A[0-9a-f]+\z/, &1)),
          "Invalid #{os} source digests in #{@state_file}."
        )
      end
    end)
  end

  defp prepare_plugin!(root, source, manifest, entries, layouts) do
    platforms = Enum.filter(platform_names(manifest), &Map.has_key?(layouts, &1))
    require!(platforms != [], "The plugin has no sources for the available native scaffolds.")

    existing = entries[manifest["name"]]
    if existing, do: verify_same_metadata!(existing, manifest)

    {plugin, changes, total} =
      Enum.reduce(platforms, {Map.drop(manifest, Map.keys(@platforms)), [], 0}, fn os,
                                                                                   {plugin,
                                                                                    changes,
                                                                                    total} ->
        spec = manifest[os]
        layout = layouts[os]

        {digests, changes, total} =
          Enum.reduce(spec["sources"], {%{}, changes, total}, fn filename,
                                                                 {digests, changes, total} ->
            bytes = required!(source, "#{os}/#{filename}", @max_source)
            bytes = platform_source!(bytes, os, layout)

            require!(
              byte_size(bytes) <= @max_source,
              "Generated #{os} source exceeds its size limit."
            )

            path = source_path(layout, manifest["name"], filename)
            current = read_optional!(root, path, @max_source)
            require!(current in [nil, bytes], "Plugin source conflicts with #{path}.")

            {Map.put(digests, filename, digest(bytes)), [{path, current, bytes} | changes],
             total + byte_size(bytes)}
          end)

        {Map.put(plugin, os, Map.put(spec, "digests", digests)), changes, total}
      end)

    require!(total <= 1_048_576, "Plugin native sources exceed 1 MiB.")

    if existing do
      require!(
        Enum.all?(platform_names(existing), &(existing[&1] == plugin[&1])),
        "Installed plugin #{plugin["name"]} has different sources; it was not overwritten."
      )
    end

    {plugin, changes}
  end

  defp verify_same_metadata!(existing, manifest) do
    base = ~w(name version actions schema)

    require!(
      Map.take(existing, base) == Map.take(manifest, base),
      "Installed plugin #{existing["name"]} has different metadata; it was not overwritten."
    )
  end

  defp verify_sources!(root, layouts, plugin) do
    Enum.each(platform_names(plugin), fn os ->
      layout = layouts[os]
      require!(layout != nil, "The installed #{os} plugin scaffold is missing.")

      Enum.each(plugin[os]["digests"], fn {filename, expected} ->
        file = source_path(layout, plugin["name"], filename)
        bytes = required!(root, file, @max_source)
        require!(digest(bytes) == expected, "Managed plugin source was edited: #{file}.")
      end)
    end)
  end

  defp validate_registry_entries!(plugins) do
    require!(map_size(plugins) <= @max_plugins, "Too many native plugins.")

    Enum.each(Map.keys(@platforms), fn os ->
      specs = for {_, %{^os => spec}} <- plugins, do: spec
      sources = Enum.flat_map(specs, & &1["sources"])
      names = Enum.map(sources, &String.downcase/1)
      require!(Enum.uniq(names) == names, "Conflicting #{os} entry or source filename.")
    end)
  end

  defp platform_source!(bytes, os, layout) do
    require!(String.valid?(bytes), "Native plugin sources must be UTF-8.")

    case os do
      "ios" ->
        bytes

      "android" ->
        placeholder = "package com.example.template_app"
        lines = String.split(bytes, "\n")
        declarations = Enum.filter(lines, &Regex.match?(~r/^\s*package\s+/, &1))

        require!(
          declarations == [placeholder],
          "Android plugin sources must declare exactly: #{placeholder}"
        )

        Enum.map_join(lines, "\n", fn
          ^placeholder -> "package #{layout.package}"
          line -> line
        end)
    end
  end

  defp registry("ios", _layout, entries) do
    declarations =
      render_plugins(entries, "ios", fn name, spec, actions ->
        ~s|        "#{name}": RegisteredMobilePlugin(plugin: #{spec["entry"]}(), actions: [#{actions}])|
      end)

    value = if declarations == "", do: "[:]", else: "[\n#{declarations}\n    ]"

    "enum MobilePluginRegistry {\n    static let plugins: [String: RegisteredMobilePlugin] = #{value}\n}\n"
  end

  defp registry("android", layout, entries) do
    declarations =
      render_plugins(entries, "android", fn name, spec, actions ->
        ~s|        "#{name}" to RegisteredMobilePlugin(#{spec["entry"]}(), setOf(#{actions}))|
      end)

    value = if declarations == "", do: "emptyMap()", else: "mapOf(\n#{declarations}\n    )"

    "package #{layout.package}\n\nobject MobilePluginRegistry {\n    val plugins: Map<String, RegisteredMobilePlugin> = #{value}\n}\n"
  end

  defp render_plugins(plugins, os, render) do
    plugins
    |> Enum.sort()
    |> Enum.flat_map(fn {name, plugin} ->
      if spec = plugin[os] do
        actions = plugin["actions"] |> Enum.sort() |> Enum.map_join(", ", &~s("#{&1}"))
        [render.(name, spec, actions)]
      else
        []
      end
    end)
    |> Enum.join(",\n")
  end

  defp encode_state(plugins) do
    bytes = IO.iodata_to_binary([:json.encode(%{"schema" => 1, "plugins" => plugins}), "\n"])
    require!(byte_size(bytes) <= @max_state, "The plugin lock file would exceed its size limit.")
    bytes
  end

  defp json!(bytes, file) do
    decoders = %{
      object_start: fn _ -> %{} end,
      object_push: fn key, value, acc ->
        require!(!Map.has_key?(acc, key), "Duplicate JSON field in #{file}.")
        Map.put(acc, key, value)
      end,
      object_finish: fn acc, outer -> {acc, outer} end
    }

    {value, nil, rest} = :json.decode(bytes, nil, decoders)
    require!(String.trim(rest) == "", "Trailing content in #{file}.")
    value
  rescue
    _ in ErlangError -> invalid!("Invalid JSON in #{file}.")
  end

  defp source_path(layout, name, file), do: "#{layout.sources}/#{name}/#{file}"
  defp digest(bytes), do: Base.encode16(:crypto.hash(:sha256, bytes), case: :lower)
  defp platform_names(plugin), do: Enum.filter(~w(ios android), &Map.has_key?(plugin, &1))

  defp ident?(value, pattern),
    do: is_binary(value) and byte_size(value) <= 64 and Regex.match?(pattern, value)

  defp unique_list?(value, max, check),
    do:
      is_list(value) and length(value) in 1..max and Enum.uniq(value) == value and
        Enum.all?(value, check)

  defp priv_dir, do: :mobile_setup |> :code.priv_dir() |> to_string()

  defp directory!(path) do
    path = Path.expand(path)

    # macOS exposes these system directories through fixed aliases.
    path =
      if :os.type() == {:unix, :darwin} and Enum.at(Path.split(path), 1) in ~w(var tmp) do
        "/private" <> path
      else
        path
      end

    [base | parts] = Path.split(path)

    require!(
      match?(%File.Stat{type: :directory}, walk!(base, parts)),
      "Not a directory: #{path}."
    )

    path
  end

  defp check_path!(root, file), do: walk!(root, Path.split(file))
  defp walk!(path, []), do: lstat!(path)

  defp walk!(root, [part | rest]) do
    path = Path.join(root, part)

    case lstat!(path) do
      nil -> nil
      %File.Stat{type: :symlink} -> invalid!("Symbolic links are not allowed: #{path}.")
      stat when rest == [] -> stat
      %File.Stat{type: :directory} -> walk!(path, rest)
      _ -> invalid!("Expected directory: #{path}.")
    end
  end

  defp lstat!(path) do
    case File.lstat(path) do
      {:ok, stat} -> stat
      {:error, :enoent} -> nil
      {:error, reason} -> raise File.Error, action: "inspect", path: path, reason: reason
    end
  end

  defp required!(root, file, max) do
    read_optional!(root, file, max) || invalid!("Missing file: #{file}.")
  end

  defp read_optional!(root, file, max) do
    case check_path!(root, file) do
      nil ->
        nil

      %File.Stat{type: :regular, size: size} when size <= max ->
        path = Path.join(root, file)

        File.open!(path, [:read, :binary], fn io ->
          case IO.binread(io, max + 1) do
            :eof -> ""
            data when is_binary(data) and byte_size(data) <= max -> data
            _ -> invalid!("Cannot read bounded file: #{file}.")
          end
        end)

      _ ->
        invalid!("Expected a regular file up to #{max} bytes: #{file}.")
    end
  end

  defp with_lock(root, fun) do
    lock = Path.join(root, ".mobile-plugins.installing")

    case File.mkdir(lock) do
      :ok ->
        try do
          fun.()
        after
          File.rmdir(lock)
        end

      {:error, :eexist} ->
        invalid!(
          "Another plugin install is active (or left a stale .mobile-plugins.installing directory)."
        )

      {:error, reason} ->
        raise File.Error, action: "lock plugin install", path: lock, reason: reason
    end
  end

  defp apply_changes!(_root, [], _done), do: :ok

  defp apply_changes!(root, [{file, before, after_bytes} = change | rest], done) do
    result =
      try do
        require!(
          read_optional!(root, file, @max_source) == before,
          "Plugin file changed during installation: #{file}."
        )

        replace!(root, file, after_bytes)
        :ok
      rescue
        e in File.Error -> {:error, Exception.message(e)}
      catch
        {:plugin_error, reason} -> {:error, reason}
      end

    case result do
      :ok ->
        apply_changes!(root, rest, [change | done])

      {:error, reason} ->
        failures =
          Enum.reject(done, fn {path, previous, written} ->
            restore(root, path, previous, written)
          end)

        note =
          if failures == [],
            do: "",
            else: " Rollback could not restore: #{Enum.map_join(failures, ", ", &elem(&1, 0))}."

        invalid!(reason <> note)
    end
  end

  defp restore(root, file, previous, written) do
    if read_optional!(root, file, @max_source) == written do
      replace!(root, file, previous)
      true
    else
      false
    end
  rescue
    _ in File.Error -> false
  catch
    {:plugin_error, _} -> false
  end

  defp replace!(root, file, nil), do: File.rm!(Path.join(root, file))

  defp replace!(root, file, bytes) do
    path = Path.join(root, file)
    File.mkdir_p!(Path.dirname(path))

    temp =
      Path.join(
        Path.dirname(path),
        ".mobile-plugin-" <> Base.encode16(:crypto.strong_rand_bytes(8))
      )

    try do
      File.write!(temp, bytes, [:exclusive])
      File.rename!(temp, path)
    after
      File.rm(temp)
    end
  end

  defp require!(false, message), do: invalid!(message)
  defp require!(true, _message), do: :ok
  defp invalid!(message), do: throw({:plugin_error, message})
end
