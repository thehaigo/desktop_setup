defmodule MobileSetup.PluginInstallerTest do
  use ExUnit.Case, async: true

  alias MobileSetup.PluginInstaller
  alias MobileSetup.Test.TempDir

  @ios "native/ios/LibraryBooks/MobilePlugins"
  @android "native/android/app/src/main/java/com/example/librarybooks"
  @ios_registry "#{@ios}/MobilePluginRegistry.swift"
  @android_registry "#{@android}/MobilePluginRegistry.kt"
  @empty_ios "enum MobilePluginRegistry {\n    static let plugins: [String: RegisteredMobilePlugin] = [:]\n}\n"
  @empty_android "package com.example.librarybooks\n\nobject MobilePluginRegistry {\n    val plugins: Map<String, RegisteredMobilePlugin> = emptyMap()\n}\n"
  @state ".mobile-plugins.json"
  @runtime "defmodule MobileNative do\nend\n"

  setup do
    root = TempDir.create!("plugin-host")
    on_exit(fn -> File.rm_rf!(root) end)
    priv = Path.join(root, "test_priv")

    put(
      root,
      "mix.exs",
      "defmodule LibraryBooks.MixProject do\n  def project, do: [app: :library_books]\nend\n"
    )

    put(priv, "plugin_runtime/mobile_native.ex", @runtime)
    put(root, @ios_registry, @empty_ios)
    put(root, @android_registry, @empty_android)
    put_plugin(priv, "plugins/photo_picker", "photo_picker", "PhotoPickerPlugin")
    %{root: root, opts: [priv_root: priv]}
  end

  test "installs both native targets and the Elixir API, then does not rewrite unchanged files",
       ctx do
    assert {:ok, %{name: "photo_picker", platforms: ["ios", "android"], changed?: true}} =
             install(ctx, "photo_picker")

    assert read(ctx.root, @ios_registry) =~
             ~s|"photo_picker": RegisteredMobilePlugin(plugin: PhotoPickerPlugin(), actions: ["pick"])|

    assert read(ctx.root, @android_registry) =~
             ~s|"photo_picker" to RegisteredMobilePlugin(PhotoPickerPlugin(), setOf("pick"))|

    assert read(ctx.root, "#{@ios}/Installed/photo_picker/PhotoPickerPlugin.swift") ==
             "struct PhotoPickerPlugin {}\n"

    assert read(ctx.root, "#{@android}/MobilePluginsInstalled/photo_picker/PhotoPickerPlugin.kt") ==
             "package com.example.librarybooks\n\nclass PhotoPickerPlugin\n"

    assert read(ctx.root, "lib/mobile_native.ex") == @runtime

    assert %{
             "schema" => 1,
             "plugins" => %{
               "photo_picker" => %{
                 "ios" => %{"digests" => %{"PhotoPickerPlugin.swift" => digest}}
               }
             }
           } = :json.decode(read(ctx.root, @state))

    assert byte_size(digest) == 64
    state = Path.join(ctx.root, @state)
    File.touch!(state, {{2025, 1, 1}, {0, 0, 0}})

    assert {:ok, %{changed?: false}} = install(ctx, "photo_picker")

    assert File.stat!(state).mtime == {{2025, 1, 1}, {0, 0, 0}}
  end

  test "installs the shipped sources and runtime from the Mix priv directory", ctx do
    assert {:ok, %{platforms: ["ios", "android"]}} =
             PluginInstaller.install(ctx.root, "photo_picker")

    assert read(ctx.root, "lib/mobile_native.ex") =~ "defmodule MobileNative"

    assert read(ctx.root, "#{@ios}/Installed/photo_picker/PhotoPickerPlugin.swift") =~
             "PHPickerViewController"

    kotlin =
      read(ctx.root, "#{@android}/MobilePluginsInstalled/photo_picker/PhotoPickerPlugin.kt")

    assert kotlin =~ "package com.example.librarybooks"
    assert kotlin =~ "class PhotoPickerPlugin"
  end

  test "installs only existing scaffolds; no target is created implicitly", ctx do
    File.rm_rf!(Path.join(ctx.root, "native/android"))

    assert {:ok, %{platforms: ["ios"]}} = install(ctx, "photo_picker")
    refute File.exists?(Path.join(ctx.root, "native/android"))

    # A newly generated scaffold can receive the same plugin without disturbing iOS.
    put(ctx.root, @android_registry, @empty_android)
    assert {:ok, %{platforms: ["ios", "android"], changed?: true}} = install(ctx, "photo_picker")
    assert {:ok, %{changed?: false}} = install(ctx, "photo_picker")
  end

  test "fails on a legacy scaffold without an opt-in registry", ctx do
    File.rm!(Path.join(ctx.root, @android_registry))
    assert {:error, reason} = install(ctx, "photo_picker")
    assert reason =~ "does not support plugins"
    assert_empty_host(ctx.root)
  end

  test "accepts an explicitly selected local plugin and sorts registry entries", ctx do
    put_plugin(ctx.root, "local/a", "a_test", "ATestPlugin")

    assert {:ok, %{changed?: true}} = install(ctx, "photo_picker")
    assert {:ok, %{name: "a_test", changed?: true}} = install(ctx, "./local/a")

    for registry <- [@ios_registry, @android_registry] do
      assert [{a, _length}] = :binary.matches(read(ctx.root, registry), ~s("a_test"))
      assert [{p, _length}] = :binary.matches(read(ctx.root, registry), ~s("photo_picker"))
      assert a < p
    end

    assert {:error, reason} = install(ctx, "https://example.test/untrusted")
    assert reason =~ "explicit local"
  end

  test "rejects invalid JSON, unknown keys and traversal in source names before writes", ctx do
    for content <- ["not json", ~s({"schema":1,"schema":1})] do
      put(ctx.root, "local/mobile-plugin.json", content)
      assert {:error, _} = install(ctx, "./local")
    end

    valid = manifest("a_test", "ATestPlugin")
    put_json(ctx.root, "local/mobile-plugin.json", Map.put(valid, "post_install", "exec"))
    assert {:error, reason} = install(ctx, "./local")
    assert reason =~ "metadata"

    put_json(
      ctx.root,
      "local/mobile-plugin.json",
      Map.put(valid, "actions", [String.duplicate("a", 33)])
    )

    assert {:error, reason} = install(ctx, "./local")
    assert reason =~ "actions"

    put_json(
      ctx.root,
      "local/mobile-plugin.json",
      put_in(valid, ["ios", "sources"], ["ATestPlugin.swift", "../Outside.swift"])
    )

    assert {:error, reason} = install(ctx, "./local")
    assert reason =~ "source names"
    assert_empty_host(ctx.root)
  end

  test "rejects symbolic links in source, scaffold and writing destinations", ctx do
    put_plugin(ctx.root, "local/source", "a_test", "ATestPlugin")
    source = Path.join(ctx.root, "local/source")
    File.ln_s!(source, Path.join(ctx.root, "local/alias"))
    assert {:error, reason} = install(ctx, "./local/alias")
    assert reason =~ "Symbolic links"

    source_file = Path.join(source, "ios/ATestPlugin.swift")
    File.rename!(source_file, source_file <> ".real")
    File.ln_s!(source_file <> ".real", source_file)
    assert {:error, reason} = install(ctx, "./local/source")
    assert reason =~ "Symbolic links"
    File.rm!(source_file)
    File.rename!(source_file <> ".real", source_file)

    File.ln_s!(source, Path.join(ctx.root, "#{@ios}/Installed"))
    assert {:error, reason} = install(ctx, "./local/source")
    assert reason =~ "Symbolic links"
    assert_empty_host(ctx.root)
    refute File.exists?(Path.join(source, "a_test/ATestPlugin.swift"))
  end

  test "rejects oversized files and incorrect Android package declarations", ctx do
    put_plugin(ctx.root, "local", "a_test", "ATestPlugin")
    put(ctx.root, "local/ios/ATestPlugin.swift", :binary.copy(" ", 262_145))
    assert {:error, reason} = install(ctx, "./local")
    assert reason =~ "262144"

    put(ctx.root, "local/ios/ATestPlugin.swift", "struct ATestPlugin {}\n")
    put(ctx.root, "local/android/ATestPlugin.kt", "package some.other.app\n")
    assert {:error, reason} = install(ctx, "./local")
    assert reason =~ "must declare"
    assert_empty_host(ctx.root)
  end

  test "preserves hand-written registry and Elixir runtime", ctx do
    put(ctx.root, @ios_registry, @empty_ios <> "// custom\n")
    assert {:error, reason} = install(ctx, "photo_picker")
    assert reason =~ "registry was edited"
    assert read(ctx.root, @ios_registry) == @empty_ios <> "// custom\n"

    put(ctx.root, @ios_registry, @empty_ios)
    put(ctx.root, "lib/mobile_native.ex", "# custom\n")
    assert {:error, reason} = install(ctx, "photo_picker")
    assert reason =~ "not overwritten"
    assert read(ctx.root, "lib/mobile_native.ex") == "# custom\n"
    refute File.exists?(Path.join(ctx.root, @state))
    refute File.exists?(Path.join(ctx.root, "#{@ios}/Installed"))
  end

  test "rejects overriding a plugin with edited sources or a conflicting entry", ctx do
    assert {:ok, _} = install(ctx, "photo_picker")
    state = read(ctx.root, @state)

    put_plugin(ctx.root, "local/dupe", "dupe", "PhotoPickerPlugin")
    assert {:error, reason} = install(ctx, "./local/dupe")
    assert reason =~ "Conflicting"

    put_plugin(ctx.root, "local/almost", "photo_picker", "PhotoPickerPlugin")
    put(ctx.root, "local/almost/ios/PhotoPickerPlugin.swift", "// external edit\n")
    assert {:error, reason} = install(ctx, "./local/almost")
    assert reason =~ "conflicts"

    managed = "#{@ios}/Installed/photo_picker/PhotoPickerPlugin.swift"
    put(ctx.root, managed, "// local edit\n")
    assert {:error, reason} = install(ctx, "photo_picker")
    assert reason =~ "Managed plugin source was edited"
    assert read(ctx.root, managed) == "// local edit\n"
    assert read(ctx.root, @state) == state
  end

  test "CLI requires install with exactly one source" do
    for args <- [[], ["install"], ["list"], ["install", "a", "b"], ["add", "photo_picker"]] do
      assert_raise Mix.Error, ~r/Usage: mix mobile.plugin install/, fn ->
        Mix.Tasks.Mobile.Plugin.run(args)
      end
    end
  end

  defp install(%{root: root, opts: opts}, source), do: PluginInstaller.install(root, source, opts)

  defp assert_empty_host(root) do
    refute File.exists?(Path.join(root, @state))
    refute File.exists?(Path.join(root, "lib/mobile_native.ex"))
    assert read(root, @ios_registry) == @empty_ios
    refute File.exists?(Path.join(root, ".mobile-plugins.installing"))
  end

  defp put_plugin(root, dir, name, entry) do
    put_json(root, "#{dir}/mobile-plugin.json", manifest(name, entry))
    put(root, "#{dir}/ios/#{entry}.swift", "struct #{entry} {}\n")

    put(
      root,
      "#{dir}/android/#{entry}.kt",
      "package com.example.template_app\n\nclass #{entry}\n"
    )
  end

  defp manifest(name, entry) do
    %{
      "schema" => 1,
      "name" => name,
      "version" => "1.0.0",
      "actions" => ["pick"],
      "ios" => %{"entry" => entry, "sources" => ["#{entry}.swift"]},
      "android" => %{"entry" => entry, "sources" => ["#{entry}.kt"]}
    }
  end

  defp put_json(root, file, value), do: put(root, file, :json.encode(value))

  defp put(root, file, bytes) do
    path = Path.join(root, file)
    File.mkdir_p!(Path.dirname(path))
    File.write!(path, bytes)
  end

  defp read(root, file), do: File.read!(Path.join(root, file))
end
