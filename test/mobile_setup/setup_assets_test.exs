defmodule MobileSetup.SetupAssetsTest do
  use ExUnit.Case, async: false

  alias MobileSetup.SetupAssets

  @ios "liberlang.xcframework/ios-arm64/liberlang.a"
  @android "app/src/main/assets/arm64-v8a-runtime.zip"

  setup do
    root =
      Path.join(System.tmp_dir!(), "desktop-setup-assets-#{System.unique_integer([:positive])}")

    File.mkdir!(root)
    on_exit(fn -> File.rm_rf!(root) end)
    %{root: root}
  end

  test "fetches the selected platform, copies verified bytes, and reuses cache", %{root: root} do
    configured(root, [asset("ios", @ios, "ios"), asset("android", @android, "android")])
    expect_ios = fn "https://assets.example/ios", output, 3 -> File.write(output, "ios") end

    assert {:ok, [ios]} = SetupAssets.prepare(root, "assets.json", :ios, expect_ios)
    native = Path.join(root, "native/ios")
    File.mkdir_p!(native)

    assert :ok = SetupAssets.materialize(native, [ios])
    assert "ios" == File.read!(Path.join(native, @ios))

    assert {:ok, [^ios]} =
             SetupAssets.prepare(root, "assets.json", :ios, fn _, _, _ -> flunk("cache miss") end)

    assert :ok = SetupAssets.materialize(native, [ios])
    assert "ios" == File.read!(ios.cache_path)
  end

  test "accepts the rebuilt universal iOS simulator archive name", %{root: root} do
    path = "liberlang.xcframework/ios-arm64_x86_64-simulator/simulator-liberlang.a"
    configured(root, [asset("ios", path, "universal")])

    assert {:ok, [%{path: ^path}]} =
             SetupAssets.prepare(root, "assets.json", :ios, fake("universal"))
  end

  test "refetches damaged cache and never promotes corrupt or partial download", %{root: root} do
    configured(root, [asset("android", @android, "good")])
    assert {:ok, [first]} = SetupAssets.prepare(root, "assets.json", :android, fake("good"))
    File.write!(first.cache_path, "evil")

    assert {:error, {@android, :asset_size_or_checksum_mismatch}} =
             SetupAssets.prepare(root, "assets.json", :android, fake("oops"))

    assert ["#{first.sha256}"] == File.ls!(Path.dirname(first.cache_path))
    assert "evil" == File.read!(first.cache_path)

    assert {:error, {@android, :interrupted}} =
             SetupAssets.prepare(root, "assets.json", :android, fn _, path, _ ->
               File.write!(path, "go")
               {:error, :interrupted}
             end)

    assert {:ok, [^first]} = SetupAssets.prepare(root, "assets.json", :android, fake("good"))
    assert "good" == File.read!(first.cache_path)
  end

  test "skips the selected template runtime file, not the rest of the scaffold", %{root: root} do
    configured(root, [asset("android", @android, "from-source")])

    assert {:ok, assets} =
             SetupAssets.prepare(root, "assets.json", :android, fake("from-source"))

    template = Path.join(root, "template")
    native = Path.join(root, "native/android")
    File.mkdir_p!(Path.join(template, Path.dirname(@android)))
    File.mkdir_p!(native)
    File.write!(Path.join(template, @android), "old-template")
    File.write!(Path.join(template, "other.txt"), "keep")

    SetupAssets.copy_template!(template, native, assets)
    assert :ok = SetupAssets.materialize(native, assets)
    assert "from-source" == File.read!(Path.join(native, @android))
    assert "keep" == File.read!(Path.join(native, "other.txt"))
    assert "old-template" == File.read!(Path.join(template, @android))
  end

  test "refuses a mismatched destination and symlinked paths", %{root: root} do
    configured(root, [asset("ios", @ios, "new")])
    assert {:ok, assets} = SetupAssets.prepare(root, "assets.json", :ios, fake("new"))
    native = Path.join(root, "native/ios")
    destination = Path.join(native, @ios)
    File.mkdir_p!(Path.dirname(destination))
    File.write!(destination, "old")

    assert {:error, {@ios, :refusing_existing_destination}} =
             SetupAssets.materialize(native, assets)

    assert "old" == File.read!(destination)

    File.rm!(destination)
    outside = Path.join(root, "outside")
    File.write!(outside, "new")
    File.ln_s!(outside, destination)

    assert {:error, {@ios, :refusing_existing_destination}} =
             SetupAssets.materialize(native, assets)

    assert "new" == File.read!(outside)
  end

  test "does not follow native directory symlink before using assets", %{root: root} do
    configured(root, [asset("ios", @ios, "ios")])
    elsewhere = Path.join(root, "elsewhere")
    File.mkdir_p!(Path.join(elsewhere, "ios"))
    File.ln_s!(elsewhere, Path.join(root, "native"))

    assert {:error, :unsafe_asset_directory} =
             SetupAssets.prepare(root, "assets.json", :ios, fn _, _, _ ->
               flunk("unsafe download")
             end)
  end

  test "validates every entry before starting any download", %{root: root} do
    valid = asset("ios", @ios, "ios")

    invalid_entries = [
      [valid, valid],
      [Map.put(valid, "url", "http://assets.example/a")],
      [Map.put(valid, "url", "https://login:password@assets.example/a")],
      [Map.put(valid, "url", "https://assets.example/a?token=x")],
      [Map.put(valid, "path", "../app.zip")],
      [Map.put(valid, "path", "app/src/main/assets/app.zip")],
      [Map.put(valid, "sha256", "invalid")],
      [Map.put(valid, "size", 999_999_999)],
      [asset("android", @android, "android")]
    ]

    for entries <- invalid_entries do
      configured(root, entries)

      assert {:error, :invalid_manifest_or_missing_platform} =
               SetupAssets.prepare(root, "assets.json", :ios, fn _, _, _ ->
                 flunk("invalid manifest attempted fetch")
               end)
    end

    refute File.exists?(Path.join(root, "_build"))
  end

  test "curl receives HTTPS, time and size bounds and its nonzero exit blocks cache promotion",
       %{root: root} do
    configured(root, [asset("android", @android, "abc")])
    bin = Path.join(root, "bin")
    File.mkdir!(bin)
    curl = Path.join(bin, "curl")

    File.write!(curl, """
    #!/bin/sh
    if [ "$1 $2" = "--disable --version" ]; then
      printf 'curl 8.4.0\n'
      exit 0
    fi

    [ "$1" = "--disable" ] || exit 11
    [ "$*" = "--disable --fail --silent --globoff --proto =https --proto-redir =https --location --max-redirs 4 --connect-timeout 10 --max-time 120 --max-filesize 3 --output ${19} -- https://assets.example/android" ] || exit 12
    printf abc > "${19}"
    exit "$SETUP_ASSETS_TEST_CURL_EXIT"
    """)

    File.chmod!(curl, 0o700)
    exit_env = "SETUP_ASSETS_TEST_CURL_EXIT"
    prior_path = System.fetch_env!("PATH")
    previous_exit = System.get_env(exit_env)

    try do
      System.put_env("PATH", bin <> ":" <> prior_path)
      System.put_env(exit_env, "7")

      assert {:error, {@android, :download_failed}} =
               SetupAssets.prepare(root, "assets.json", :android)

      assert [] == File.ls!(Path.join(root, "_build/mobile_setup/setup-assets"))

      System.put_env(exit_env, "0")
      assert {:ok, [%{cache_path: cache}]} = SetupAssets.prepare(root, "assets.json", :android)
      assert "abc" == File.read!(cache)
    after
      System.put_env("PATH", prior_path)

      if previous_exit,
        do: System.put_env(exit_env, previous_exit),
        else: System.delete_env(exit_env)
    end
  end

  test "is disabled by default", %{root: root} do
    assert {:ok, []} = SetupAssets.prepare(root, nil, :ios)
    refute File.exists?(Path.join(root, "_build"))
  end

  test "both setup tasks use a pinned cached runtime file when generating a scaffold", %{
    root: root
  } do
    File.write!(Path.join(root, "mix.exs"), """
    defmodule SamplePhoenix.MixProject do
      use Mix.Project
      def project, do: [app: :sample_app]
    end
    """)

    configured(root, [asset("ios", @ios, "ios"), asset("android", @android, "android")])
    assert {:ok, [_]} = SetupAssets.prepare(root, "assets.json", :ios, fake("ios"))
    assert {:ok, [_]} = SetupAssets.prepare(root, "assets.json", :android, fake("android"))

    for {module, platform, relative, options} <- [
          {Mix.Tasks.Mobile.Setup.Ios, "ios", @ios, ["--scaffold-only"]},
          {Mix.Tasks.Mobile.Setup.Android, "android", @android, []}
        ] do
      destination = Path.join([root, "native", platform, relative])
      arguments = options ++ ["--assets-manifest", "assets.json"]
      run_setup = fn -> File.cd!(root, fn -> module.run(arguments) end) end

      assert :ok = run_setup.()
      assert platform == File.read!(destination)

      File.rm!(destination)
      assert :ok = run_setup.()
      assert platform == File.read!(destination)
    end
  end

  defp fake(bytes), do: fn _, path, _ -> File.write(path, bytes) end

  defp configured(root, entries) do
    manifest = %{"format" => 1, "version" => "runtime-28.3.1", "assets" => entries}
    File.write!(Path.join(root, "assets.json"), :json.encode(manifest))
  end

  defp asset(platform, path, bytes) do
    %{
      "platform" => platform,
      "path" => path,
      "url" => "https://assets.example/#{platform}",
      "sha256" => :crypto.hash(:sha256, bytes) |> Base.encode16(case: :lower),
      "size" => byte_size(bytes)
    }
  end
end
