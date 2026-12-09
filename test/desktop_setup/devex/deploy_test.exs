defmodule DesktopSetup.Devex.DeployTest do
  use ExUnit.Case, async: false

  alias DesktopSetup.Devex.{CommandRunner, Deploy}

  @app_id "com.example.phone.stg"
  @ios ["--app", "phone", "--os", "ios", "--env", "stg"]
  @android ["--app", "phone", "--os", "android", "--env", "stg"]
  @config """
  phone-ios-stg:
    app_id: com.example.phone.stg
    api_base_url: https://stg.example.com
    xcode_project: native/ios/NanaPhone.xcodeproj
    scheme: "Nana Phone"
    export_options: native/ios/ExportOptions.plist
  phone-ios-prd:
    app_id: com.example.phone
    api_base_url: https://api.example.com
    xcode_project: native/ios/NanaPhone.xcodeproj
    scheme: "Nana Phone"
    export_options: native/ios/ExportOptions.plist
  phone-android-stg:
    app_id: com.example.phone.stg
    api_base_url: https://stg.example.com
    gradle_task: ":app:bundleStgRelease"
    aab_path: native/android/app/build/outputs/bundle/stgRelease/app-stg-release.aab
  """

  setup do
    root =
      Path.join(
        System.tmp_dir!(),
        "desktop-deploy-test-#{Base.encode16(:crypto.strong_rand_bytes(8))}"
      )

    File.mkdir!(root)
    File.write!(Path.join(root, "deploy.yml"), @config)
    File.write!(Path.join(root, "candidate.ipa"), "signed ipa fixture")
    File.write!(Path.join(root, "candidate.aab"), "signed aab fixture")
    File.write!(Path.join(root, "play.json"), "fake")
    on_exit(fn -> File.rm_rf!(root) end)

    for {key, value} <- [
          {"ASC_KEY_ID", "EXAMPLE123"},
          {"ASC_ISSUER_ID", "aabbccdd-0000-1111-2222-0123456789ab"},
          {"PLAY_SERVICE_ACCOUNT_FILE", Path.join(root, "play.json")},
          {"SUPPLY_TRACK_PROMOTE_TO", "production"}
        ] do
      old = System.get_env(key)
      System.put_env(key, value)

      on_exit(fn ->
        if old, do: System.put_env(key, old), else: System.delete_env(key)
      end)
    end

    %{root: root}
  end

  test "plan calls no tools and writes no build or upload files", %{root: root} do
    no_tools = fn _, _ -> flunk("plan ran a tool") end
    original = Enum.sort(File.ls!(root))

    assert {:ok, %{"profile" => "phone-ios-stg", "status" => "planned", "steps" => steps}} =
             Deploy.execute(@ios ++ ~w(--action build --output out --plan), root, no_tools)

    assert "xcode archive" in steps

    assert {:ok, %{"status" => "planned", "steps" => steps}} =
             Deploy.execute(
               @ios ++ ~w(--action upload --artifact candidate.ipa --plan),
               root,
               no_tools
             )

    assert List.last(steps) == "App Store Connect upload"
    assert Enum.sort(File.ls!(root)) == original
  end

  test "rejects absent environment, missing profiles, flags and unsafe or ambiguous settings", %{
    root: root
  } do
    no_tools = fn _, _ -> flunk("invalid config ran a tool") end
    actions = ~w(--action build --output out --plan)
    assert {:error, _} = Deploy.execute(~w(--app phone --os ios) ++ actions, root, no_tools)

    assert {:error, "Selected profile is missing" <> _} =
             Deploy.execute(~w(--app tablet --os android --env prd) ++ actions, root, no_tools)

    assert {:error, _} = Deploy.execute(@ios ++ actions ++ ~w(--env prd), root, no_tools)
    assert {:error, _} = Deploy.execute(@ios ++ actions ++ ~w(--something prod), root, no_tools)

    for config <- [
          String.replace(@config, "https://stg.example.com", "https://stg.example.com?token=abc"),
          String.replace(
            @config,
            "app_id: com.example.phone\n",
            "app_id: com.example.phone.stg\n"
          ),
          @config <> "  secret_key: bad\n",
          String.replace(@config, "native/ios/NanaPhone.xcodeproj", "../other.xcodeproj"),
          @config <> "phone-ios-stg:\n  app_id: com.example.other\n"
        ] do
      File.write!(Path.join(root, "deploy.yml"), config)
      assert {:error, _} = Deploy.execute(@ios ++ actions, root, no_tools)
    end
  end

  test "upload requires explicit exact profile confirmation and correct digest", %{root: root} do
    no_tools = fn _, _ -> flunk("not authorized to invoke a tool") end

    assert {:error, "Upload requires" <> _} =
             Deploy.execute(@ios ++ ~w(--action upload --artifact candidate.ipa), root, no_tools)

    assert {:error, "Artifact SHA-256" <> _} =
             Deploy.execute(ios_upload(String.duplicate("0", 64)), root, no_tools)
  end

  test "iOS verifies identifier then validates and uploads identical staged bytes", %{root: root} do
    bytes = File.read!(Path.join(root, "candidate.ipa"))

    runner = fn %{executable: executable, args: args, cwd: cwd}, _timeout ->
      if executable == "python3" do
        assert File.read!(List.last(args)) == bytes
        send(self(), {:ipa, List.last(args)})
        {:ok, 0, @app_id <> "\n"}
      else
        assert executable == "xcrun"
        ["altool", action, "-f", path | _] = args
        assert File.read!(path) == bytes
        assert Path.dirname(path) == cwd
        send(self(), {action, path})
        {:ok, 0, "output that must not be returned"}
      end
    end

    digest = hash(bytes)

    assert {:ok, result} = Deploy.execute(ios_upload(digest), root, runner)
    assert result["status"] == "uploaded"
    refute result["store_processing_verified"]
    refute inspect(result) =~ "output that must not be returned"
    assert_receive {:ipa, path}
    assert_receive {"--validate-app", ^path}
    assert_receive {"--upload-app", ^path}
    refute File.exists?(path)
  end

  test "wrong identifiers, failed validation and changed staged bytes prevent iOS upload", %{
    root: root
  } do
    digest = hash(File.read!(Path.join(root, "candidate.ipa")))

    for mode <- [:wrong_id, :failure, :mutate] do
      runner = fn
        %{executable: "python3"}, _ when mode == :wrong_id ->
          {:ok, 0, "com.example.other"}

        %{executable: "python3"}, _ ->
          {:ok, 0, @app_id}

        %{args: ["altool", "--validate-app" | _]}, _ when mode == :failure ->
          {:ok, 5, "SENSITIVE"}

        %{args: ["altool", "--validate-app", "-f", file | _]}, _ when mode == :mutate ->
          File.chmod!(file, 0o600)
          File.write!(file, "wrong artifact")
          {:ok, 0, ""}

        _, _ ->
          flunk("upload must not occur")
      end

      assert {:error, message} = Deploy.execute(ios_upload(digest), root, runner)
      refute message =~ "SENSITIVE"
    end
  end

  test "Android validates signature/package and keeps upload restricted to a new internal draft",
       %{root: root} do
    bytes = File.read!(Path.join(root, "candidate.aab"))

    runner = fn command, _ ->
      case command do
        %{executable: "bundletool", args: ["validate" | _]} ->
          {:ok, 0, ""}

        %{executable: "bundletool", args: ["dump", "manifest" | _]} ->
          {:ok, 0, @app_id}

        %{executable: "jarsigner"} ->
          {:ok, 4, "jar verified, with signer errors.\n"}

        %{executable: "/usr/bin/env", args: ["-i" | args], cwd: cwd} ->
          set = Enum.take_while(args, &(&1 != "fastlane"))
          refute Enum.any?(set, &String.starts_with?(&1, "SUPPLY_"))
          ["fastlane", "supply", "--aab", path | rest] = Enum.drop(args, length(set))
          assert File.read!(path) == bytes
          assert Path.dirname(path) == cwd

          assert ["--package_name", @app_id, "--track", "internal", "--release_status", "draft"] in Enum.chunk_every(
                   rest,
                   6,
                   1,
                   :discard
                 )

          refute "--track_promote_to" in rest
          refute "production" in rest
          {:ok, 0, "SUCCESS secret output"}
      end
    end

    assert {:ok, %{"status" => "uploaded"}} =
             Deploy.execute(android_upload(hash(bytes)), root, runner)

    bad_signature = fn
      %{executable: "jarsigner"}, _ -> {:ok, 0, "jar is unsigned."}
      command, timeout -> runner.(command, timeout)
    end

    assert {:error, "AAB is not verifiably signed" <> _} =
             Deploy.execute(android_upload(hash(bytes)), root, bad_signature)
  end

  test "iOS builds in a pinned checkout and rejects plist upload destination before archiving", %{
    root: root
  } do
    args = @ios ++ ~w(--action build --output out)

    runner = fn
      %{executable: "/usr/bin/env", args: args}, _ ->
        assert "MIX_ENV=prod" in args
        assert "NANA_API_BASE_URL=https://stg.example.com" in args

        cond do
          "python3" in args ->
            {:ok, 0, ""}

          "archive" in args ->
            {:ok, 0, ""}

          "-exportArchive" in args ->
            export_dir = arg_value(args, "-exportPath")

            assert arg_value(args, "-exportOptionsPlist") ==
                     Path.join(root, "out/ExportOptions.plist")

            File.mkdir_p!(export_dir)
            File.write!(Path.join(export_dir, "fresh.ipa"), "new archive")
            {:ok, 0, ""}
        end

      %{executable: "python3", args: args}, _ ->
        assert File.read!(List.last(args)) == "new archive"
        {:ok, 0, @app_id}
    end

    assert {:ok, %{"status" => "built", "artifact" => output, "sha256" => digest}} =
             Deploy.execute(args, root, runner)

    assert File.read!(output) == "new archive"
    assert digest == hash("new archive")
    refute File.exists?(Path.join(root, ".desktop-deploy-lock"))

    no_tools = fn _, _ -> flunk("unsafe workspace ran a tool") end

    assert {:error, "This build checkout is pinned" <> _} =
             Deploy.execute(
               ~w(--app phone --os ios --env prd --action build --output prd),
               root,
               no_tools
             )

    denied = fn %{args: argv}, _ ->
      assert "python3" in argv
      refute "xcodebuild" in argv
      {:ok, 1, "blocked destination=upload"}
    end

    assert {:error, "App Store export options" <> _} =
             Deploy.execute(@ios ++ ~w(--action build --output denied), root, denied)
  end

  test "Gradle release task refuses existing output, otherwise stages a checked AAB", %{
    root: root
  } do
    target =
      Path.join(root, "native/android/app/build/outputs/bundle/stgRelease/app-stg-release.aab")

    args = @android ++ ~w(--action build --output out)

    runner = fn
      %{executable: "/usr/bin/env", args: argv}, _ ->
        assert "DESKTOP_DEPLOY_PROFILE=phone-android-stg" in argv
        assert ":app:bundleStgRelease" in argv
        assert "--no-build-cache" in argv
        File.mkdir_p!(Path.dirname(target))
        File.write!(target, "new signed aab")
        {:ok, 0, ""}

      %{executable: "bundletool", args: ["validate" | _]}, _ ->
        {:ok, 0, ""}

      %{executable: "bundletool", args: ["dump" | _]}, _ ->
        {:ok, 0, @app_id}

      %{executable: "jarsigner"}, _ ->
        {:ok, 0, "jar verified."}
    end

    assert {:ok, %{"artifact" => output}} = Deploy.execute(args, root, runner)
    assert File.read!(output) == "new signed aab"

    assert {:error, "Expected AAB already exists" <> _} =
             Deploy.execute(@android ++ ~w(--action build --output another), root, runner)
  end

  test "quiet command runner discards verbose output while preserving the tool exit status", %{
    root: root
  } do
    assert {:ok, 7, ""} =
             CommandRunner.run_quiet(
               %{
                 executable: "/bin/bash",
                 cwd: root,
                 args: ["-c", "for ((i=0;i<4000;i++)); do echo private-output; done; exit 7"]
               },
               5
             )
  end

  test "iOS plist preflight rejects upload with the actual local Python script", %{root: root} do
    python = System.find_executable("python3")

    if python do
      plist = Path.join(root, "native/ios/ExportOptions.plist")
      File.mkdir_p!(Path.dirname(plist))

      File.write!(plist, """
      <?xml version="1.0" encoding="UTF-8"?>
      <plist version="1.0"><dict>
        <key>method</key><string>app-store-connect</string>
        <key>destination</key><string>upload</string>
      </dict></plist>
      """)

      runner = fn
        %{executable: "/usr/bin/env", args: args, cwd: cwd}, timeout ->
          assert "python3" in args
          refute "xcodebuild" in args

          CommandRunner.run_quiet(%{executable: "/usr/bin/env", args: args, cwd: cwd}, timeout)

        _, _ ->
          flunk("only the local plist check may run")
      end

      assert {:error, "App Store export options" <> _} =
               Deploy.execute(@ios ++ ~w(--action build --output preflight), root, runner)

      refute File.exists?(Path.join(root, "preflight/ExportOptions.plist"))
    end
  end

  defp ios_upload(hash),
    do:
      @ios ++
        ~w(--action upload --artifact candidate.ipa --confirm-upload phone-ios-stg --sha256) ++
        [hash]

  defp android_upload(hash),
    do:
      @android ++
        ~w(--action upload --artifact candidate.aab --confirm-upload phone-android-stg --sha256) ++
        [hash]

  defp hash(bytes), do: Base.encode16(:crypto.hash(:sha256, bytes), case: :lower)

  defp arg_value(args, flag), do: Enum.at(args, 1 + Enum.find_index(args, &(&1 == flag)))
end
