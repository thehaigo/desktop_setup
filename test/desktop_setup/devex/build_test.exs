defmodule DesktopSetup.Devex.BuildTest do
  use ExUnit.Case, async: true

  alias DesktopSetup.Devex.Build

  test "plans only the selected platform and points at its existing run_mix script" do
    root = host_project_fixture!()
    on_exit(fn -> File.rm_rf!(root) end)
    create_scaffold!(root, :ios)
    create_scaffold!(root, :android)

    assert {:ok, plan} = Build.plan(["--os", "ios", "--timeout-seconds", "90"], root)
    assert plan.os == :ios
    assert plan.timeout_seconds == 90
    assert [ios] = plan.targets
    assert ios.os == :ios
    assert ios.executable == "/bin/bash"
    assert ios.args == [Path.join(root, "native/ios/run_mix")]
    assert ios.cwd == Path.join(root, "native/ios")
    assert ios.artifact_path == Path.join(root, "native/ios/SampleApp/app.zip")

    assert {:ok, both} = Build.plan(["--os=both"], root)
    assert Enum.map(both.targets, & &1.os) == [:ios, :android]
    assert Enum.map(both.targets, &Path.basename(&1.script_path)) == ["run_mix", "run_mix"]
  end

  test "build templates isolate release versions and preserve previous release and archive outputs" do
    priv = :code.priv_dir(:desktop_setup)

    for relative_path <- ["xcodegen/run_mix", "android_sample/app/run_mix"] do
      script = File.read!(Path.join(priv, relative_path))
      {compile_position, _} = :binary.match(script, "mix compile")
      {assets_position, _} = :binary.match(script, "mix assets.deploy")
      {build_root_position, _} = :binary.match(script, "BUILD_ROOT=\"$(pwd -P)/_build\"")

      {migration_position, _} =
        :binary.match(script, "MIX_ENV=dev mix desktop.migrations.convert || exit $?")

      {release_stage_position, _} =
        :binary.match(script, "mktemp -d \"$BUILD_ROOT/desktop-release-stage.XXXXXX\"")

      {release_position, _} = :binary.match(script, "mix release --path \"$REL_DIR\"")

      {archive_stage_position, _} =
        :binary.match(script, "mktemp -d \"$APP_ARCHIVE_DIR/.desktop-app-archive-stage.XXXXXX\"")

      {archive_position, _} = :binary.match(script, "zip -9r \"$APP_ARCHIVE_STAGE/app.zip\"")
      {verify_position, _} = :binary.match(script, "[ -s \"$APP_ARCHIVE_STAGE/app.zip\" ]")

      {archive_test_position, _} =
        :binary.match(script, "unzip -tq \"$APP_ARCHIVE_STAGE/app.zip\"")

      runtime_preflight_position =
        if String.contains?(relative_path, "android_sample") do
          {position, _} = :binary.match(script, "mix desktop.runtime.preflight --release-archive")
          position
        else
          replace_position =
            :binary.match(script, "mv -f \"$APP_ARCHIVE_STAGE/app.zip\" \"$APP_FILE\"") |> elem(0)

          replace_position
        end

      {replace_position, _} =
        :binary.match(script, "mv -f \"$APP_ARCHIVE_STAGE/app.zip\" \"$APP_FILE\"")

      assert compile_position < assets_position and assets_position < build_root_position and
               migration_position < compile_position and
               build_root_position < release_stage_position and
               release_stage_position < release_position and
               release_position < archive_stage_position and
               archive_stage_position < archive_position and archive_position < verify_position and
               verify_position < archive_test_position and
               (not String.contains?(relative_path, "android_sample") or
                  (archive_test_position < runtime_preflight_position and
                     runtime_preflight_position < replace_position)),
             "#{relative_path} must build into owned staging paths and replace the app archive only after success"

      refute script =~ "rm -rf \"$REL_DIR\""
      refute script =~ "mix release --overwrite"
      assert script =~ "pwd -P"
      assert script =~ "Refusing to remove unexpected staging path"
    end
  end

  test "build scripts reject a corrupt non-empty ZIP and preserve the previous app archive" do
    priv = :code.priv_dir(:desktop_setup)

    fake_bin = DesktopSetup.Test.TempDir.create!("desktop-build-bin")

    real_unzip = System.find_executable("unzip")
    File.mkdir_p!(fake_bin)
    assert real_unzip
    on_exit(fn -> File.rm_rf!(fake_bin) end)

    write_executable!(Path.join(fake_bin, "mise"), "#!/usr/bin/env bash\nexit 0\n")

    write_executable!(
      Path.join(fake_bin, "mix"),
      """
      #!/usr/bin/env bash
      set -euo pipefail
      if [ "${1:-}" = "release" ]; then
        shift
        [ "${1:-}" = "--path" ]
        mkdir -p "$2/lib" "$2/releases"
        printf '16.2 0.1.0\\n' > "$2/releases/start_erl.data"
      elif [ "${1:-}" = "eval" ]; then
        printf 'format=1\\notp_release=28\\nelixir_version=1.19.5\\nerts_version=16.2\\n' > "$DESKTOP_RELEASE_IDENTITY_PATH"
      fi
      """
    )

    write_executable!(
      Path.join(fake_bin, "zip"),
      """
      #!/usr/bin/env bash
      set -euo pipefail
      printf 'not a valid ZIP archive\\n' > "$2"
      """
    )

    write_executable!(
      Path.join(fake_bin, "rsync"),
      """
      #!/usr/bin/env bash
      set -euo pipefail
      mkdir -p "$3"
      cp -R "$2"/. "$3"/
      """
    )

    write_executable!(
      Path.join(fake_bin, "unzip"),
      """
      #!/usr/bin/env bash
      set -euo pipefail
      : > "$ZIP_VERIFY_MARKER"
      exec "$REAL_UNZIP" "$@"
      """
    )

    for {relative_path, native_path, archive_relative_path} <- [
          {"xcodegen/run_mix", "native/ios", "TemplateApp/app.zip"},
          {"android_sample/app/run_mix", "native/android/app", "src/main/assets/app.zip"}
        ] do
      root = DesktopSetup.Test.TempDir.create!("desktop-corrupt-zip")

      native = Path.join(root, native_path)
      script = Path.join(native, "run_mix")
      archive = Path.join(native, archive_relative_path)
      verification_marker = Path.join(root, "unzip-verification-ran")
      File.mkdir_p!(Path.dirname(archive))
      File.write!(archive, "previous valid app archive")
      File.cp!(Path.join(priv, relative_path), script)
      File.chmod!(script, 0o755)
      on_exit(fn -> File.rm_rf!(root) end)

      {_output, status} =
        System.cmd("bash", [script],
          cd: native,
          env: [
            {"PATH", fake_bin <> ":" <> System.get_env("PATH", "")},
            {"REAL_UNZIP", real_unzip},
            {"ZIP_VERIFY_MARKER", verification_marker}
          ],
          stderr_to_stdout: true
        )

      assert status != 0, "#{relative_path} accepted a corrupt but non-empty archive"

      assert File.exists?(verification_marker),
             "#{relative_path} did not run ZIP integrity validation"

      assert File.read!(archive) == "previous valid app archive"
    end
  end

  test "build templates keep the native scaffold mise toolchain after changing directories" do
    priv = :code.priv_dir(:desktop_setup)

    for {relative_path, project_cd} <- [
          {"xcodegen/run_mix", "cd ../../"},
          {"android_sample/app/run_mix", "cd ../../../"}
        ] do
      script = File.read!(Path.join(priv, relative_path))
      {base_position, _} = :binary.match(script, "BASE=\"$(pwd)\"")
      {mise_position, _} = :binary.match(script, "eval \"$(mise env -s bash)\"")
      {cd_position, _} = :binary.match(script, project_cd)

      assert base_position < mise_position and mise_position < cd_position,
             "#{relative_path} must load its toolchain before leaving the native scaffold"

      refute script =~ "mise activate bash"
    end
  end

  test "requires one supported OS and a bounded positive timeout" do
    root = host_project_fixture!()
    on_exit(fn -> File.rm_rf!(root) end)

    assert {:error, message} = Build.plan([], root)
    assert message =~ "Choose a build target"
    assert {:error, _} = Build.plan(["--os", "macos"], root)
    assert {:error, _} = Build.plan(["--os", "ios", "--os", "android"], root)
    assert {:error, _} = Build.plan(["--os", "ios", "--timeout-seconds", "0"], root)
    assert {:error, _} = Build.plan(["--os", "ios", "--timeout-seconds", "86401"], root)
    assert {:error, _} = Build.plan(["--os", "ios", "unexpected"], root)
  end

  test "reports a missing platform scaffold before running any command" do
    root = host_project_fixture!()
    on_exit(fn -> File.rm_rf!(root) end)

    assert {:error, message} = Build.plan(["--os", "android"], root)
    assert message =~ "native/android/app/run_mix"
  end

  test "returns JSON-ready success with a verified artifact reference" do
    root = host_project_fixture!()
    on_exit(fn -> File.rm_rf!(root) end)
    create_scaffold!(root, :ios)
    assert {:ok, plan} = Build.plan(["--os", "ios"], root)

    result =
      Build.run(plan, fn target, 1800 ->
        File.mkdir_p!(Path.dirname(target.artifact_path))
        File.write!(target.artifact_path, "fixture bundle")
        {:ok, 0}
      end)

    assert result["schema_version"] == 1
    assert result["operation"] == "build"
    assert result["target"] == %{"os" => "ios", "device" => :null}
    assert result["status"] == "succeeded"
    assert result["exit_code"] == 0
    assert result["artifact_ref"] == %{"path" => Path.join(root, "native/ios/SampleApp/app.zip")}
    json = result |> :json.encode() |> IO.iodata_to_binary()
    assert String.starts_with?(json, "{")
    assert json =~ "\"device\":null"
  end

  test "propagates failed command exit status and does not report a stale artifact" do
    root = host_project_fixture!()
    on_exit(fn -> File.rm_rf!(root) end)
    create_scaffold!(root, :ios)
    assert {:ok, plan} = Build.plan(["--os", "ios"], root)
    File.mkdir_p!(Path.dirname(hd(plan.targets).artifact_path))
    File.write!(hd(plan.targets).artifact_path, "previous bundle")

    result = Build.run(plan, fn _target, _timeout -> {:ok, 17} end)

    assert result["status"] == "failed"
    assert result["exit_code"] == 17
    assert result["artifact_ref"] == :null
    assert hd(result["steps"])["error"] == "build command failed"
    assert File.read!(hd(plan.targets).artifact_path) == "previous bundle"
  end

  test "restores the previous artifact when the command runner raises" do
    root = host_project_fixture!()
    on_exit(fn -> File.rm_rf!(root) end)
    create_scaffold!(root, :ios)
    assert {:ok, plan} = Build.plan(["--os", "ios"], root)
    artifact_path = hd(plan.targets).artifact_path
    File.mkdir_p!(Path.dirname(artifact_path))
    File.write!(artifact_path, "previous bundle")

    result = Build.run(plan, fn _target, _timeout -> raise "fixture runner crash" end)

    assert result["status"] == "failed"
    assert result["artifact_ref"] == :null
    assert File.read!(artifact_path) == "previous bundle"
  end

  test "marks timeouts and unavailable runners as unsuccessful outcomes" do
    root = host_project_fixture!()
    on_exit(fn -> File.rm_rf!(root) end)
    create_scaffold!(root, :ios)
    assert {:ok, plan} = Build.plan(["--os", "ios"], root)

    timed_out = Build.run(plan, fn _target, _timeout -> {:error, :timeout} end)
    unsupported = Build.run(plan, fn _target, _timeout -> {:error, :unsupported} end)

    assert timed_out["status"] == "timed_out"
    assert timed_out["exit_code"] == 124
    assert unsupported["status"] == "unsupported"
    assert unsupported["exit_code"] == 1
  end

  test "treats a zero exit without the expected bundle as a failed build" do
    root = host_project_fixture!()
    on_exit(fn -> File.rm_rf!(root) end)
    create_scaffold!(root, :ios)
    assert {:ok, plan} = Build.plan(["--os", "ios"], root)
    File.mkdir_p!(Path.dirname(hd(plan.targets).artifact_path))
    File.write!(hd(plan.targets).artifact_path, "previous bundle")

    result = Build.run(plan, fn _target, _timeout -> {:ok, 0} end)

    assert result["status"] == "failed"
    assert result["exit_code"] == 1
    assert result["artifact_ref"] == :null
    assert hd(result["steps"])["error"] =~ "artifact is missing"
    assert File.read!(hd(plan.targets).artifact_path) == "previous bundle"
  end

  test "system runner kills the command process group when the timeout expires" do
    assert {:error, :timeout} =
             DesktopSetup.Devex.CommandRunner.run(
               %{executable: "/bin/bash", args: ["-c", "sleep 20"], cwd: System.tmp_dir!()},
               1
             )
  end

  defp host_project_fixture! do
    root = DesktopSetup.Test.TempDir.create!("desktop-build")

    File.write!(
      Path.join(root, "mix.exs"),
      """
      defmodule SampleApp.MixProject do
        use Mix.Project
        def project, do: [app: :sample_app, version: "0.1.0"]
      end
      """
    )

    root
  end

  defp create_scaffold!(root, :ios) do
    script = Path.join(root, "native/ios/run_mix")
    File.mkdir_p!(Path.dirname(script))
    File.write!(script, "#!/usr/bin/env bash\nexit 0\n")
  end

  defp create_scaffold!(root, :android) do
    script = Path.join(root, "native/android/app/run_mix")
    File.mkdir_p!(Path.dirname(script))
    File.write!(script, "#!/usr/bin/env bash\nexit 0\n")
  end

  defp write_executable!(path, contents) do
    File.write!(path, contents)
    File.chmod!(path, 0o755)
  end
end
