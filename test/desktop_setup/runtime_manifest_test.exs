defmodule DesktopSetup.RuntimeManifestTest do
  use ExUnit.Case, async: true
  import ExUnit.CaptureIO

  alias DesktopSetup.RuntimeManifest

  test "verifies source hashes and reports match, difference, and missing receiver files" do
    root = fixture_dir!()
    source = Path.join(root, "source")
    receiver = Path.join(root, "receiver")
    on_exit(fn -> File.rm_rf!(root) end)
    File.mkdir_p!(source)
    File.mkdir_p!(Path.join(receiver, "android_sample/runtime"))
    File.write!(Path.join(source, "match.a"), "same runtime")
    File.write!(Path.join(source, "different.a"), "new runtime")
    File.write!(Path.join(source, "missing.a"), "third runtime")
    File.write!(Path.join(receiver, "android_sample/runtime/match.a"), "same runtime")
    File.write!(Path.join(receiver, "android_sample/runtime/different.a"), "old runtime")

    contents =
      manifest([
        {"match.a", "android_sample/runtime/match.a", "same runtime"},
        {"different.a", "android_sample/runtime/different.a", "new runtime"},
        {"missing.a", "android_sample/runtime/missing.a", "third runtime"}
      ])

    assert {:ok, report} = RuntimeManifest.inspect_manifest(contents, source, receiver)

    assert Enum.map(report["artifacts"], & &1["receiver_state"]) == [
             "match",
             "different",
             "missing"
           ]

    assert report["artifacts"] |> Enum.at(1) |> Map.fetch!("receiver_sha256") ==
             sha256("old runtime")
  end

  test "rejects changed source artifacts before receiver comparison" do
    root = fixture_dir!()
    on_exit(fn -> File.rm_rf!(root) end)
    File.mkdir_p!(root)
    File.write!(Path.join(root, "runtime.a"), "changed")

    contents = manifest([{"runtime.a", "embedded/runtime.a", "original"}])

    assert {:error, issues} = RuntimeManifest.inspect_manifest(contents, root, root)
    assert Enum.any?(issues, &(&1.reason == :digest_mismatch))
  end

  test "reports missing source files and marks symlinked receiver paths unsafe" do
    root = fixture_dir!()
    source = Path.join(root, "source")
    receiver = Path.join(root, "receiver")
    outside = Path.join(root, "outside.a")
    on_exit(fn -> File.rm_rf!(root) end)
    File.mkdir_p!(source)
    File.mkdir_p!(Path.join(receiver, "android_sample/runtime"))
    File.write!(outside, "original")

    missing_contents = manifest([{"missing.a", "android_sample/runtime/missing.a", "original"}])

    assert {:error, [%{reason: :missing_artifact}]} =
             RuntimeManifest.inspect_manifest(missing_contents, source, receiver)

    File.write!(Path.join(source, "linked.a"), "original")
    File.ln_s!(outside, Path.join(receiver, "android_sample/runtime/linked.a"))

    linked_contents = manifest([{"linked.a", "android_sample/runtime/linked.a", "original"}])

    assert {:ok, report} = RuntimeManifest.inspect_manifest(linked_contents, source, receiver)
    assert [%{"receiver_state" => "unsafe"}] = report["artifacts"]
  end

  test "rejects traversal and unsupported schema before touching files" do
    contents =
      String.replace(
        manifest([{"runtime.a", "embedded/runtime.a", "original"}]),
        "artifact.0.path=runtime.a",
        "artifact.0.path=../outside.a"
      )

    assert {:error, %{reason: :invalid_artifact}} = RuntimeManifest.parse(contents)

    assert {:error, %{reason: :unsupported_schema_version}} =
             RuntimeManifest.parse(
               String.replace(contents, "schema_version=1", "schema_version=9")
             )
  end

  test "runtime inspect --json emits the common observation while default output remains text" do
    root = fixture_dir!()
    source = Path.join(root, "source")
    on_exit(fn -> File.rm_rf!(root) end)
    File.mkdir_p!(source)
    File.write!(Path.join(source, "runtime.a"), "runtime bytes")
    manifest_path = Path.join(root, "runtime.manifest")

    File.write!(
      manifest_path,
      manifest([{"runtime.a", "desktop_runtime/runtime.a", "runtime bytes"}])
    )

    Mix.Task.reenable("desktop.runtime.inspect")

    output =
      capture_io(fn ->
        Mix.Task.run("desktop.runtime.inspect", [
          "--manifest",
          manifest_path,
          "--source-root",
          source,
          "--json"
        ])
      end)

    result = :json.decode(String.trim(output))
    assert result["operation"] == "runtime.inspect"
    assert result["observation"]["operation"] == "runtime.inspect"
    assert result["observation"]["status"] == "success"
    assert hd(result["observation"]["artifact_refs"])["hash_status"] == "verified"

    assert Enum.any?(
             result["observation"]["verification_evidence"],
             &(&1["layer"] == "runtime_receiver")
           )
  end

  defp manifest(artifacts) do
    fields = [
      "manifest_format=elixir-desktop-runtime-manifest",
      "platform=android",
      "schema_version=1"
    ]

    encoded_artifacts =
      artifacts
      |> Enum.with_index()
      |> Enum.flat_map(fn {{path, destination, content}, index} ->
        [
          "artifact.#{index}.destination=#{destination}",
          "artifact.#{index}.path=#{path}",
          "artifact.#{index}.provenance=unknown",
          "artifact.#{index}.sha256=#{sha256(content)}",
          "artifact.#{index}.size_bytes=#{byte_size(content)}"
        ]
      end)

    Enum.join(fields ++ encoded_artifacts, "\n") <> "\n"
  end

  defp fixture_dir! do
    DesktopSetup.Test.TempDir.create!("desktop-runtime-manifest")
  end

  defp sha256(binary), do: :crypto.hash(:sha256, binary) |> Base.encode16(case: :lower)
end
