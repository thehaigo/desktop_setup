defmodule DesktopSetup.Devex.IexDevBundleTest do
  use ExUnit.Case, async: true

  alias DesktopSetup.Devex.IexDevBundle

  test "builds a target-specific fixed support bundle and verifies every payload" do
    root = DesktopSetup.Test.TempDir.create!("desktop-iex-support-bundle")
    on_exit(fn -> File.rm_rf(root) end)
    target = target()
    output = Path.join(root, "bundle")

    assert {:ok, built} = IexDevBundle.build(output, target, :desktop_iex_reload_acceptance)
    assert {:ok, id} = IexDevBundle.bundle_id(target, :desktop_iex_reload_acceptance)
    assert built.manifest["bundle_id"] == id
    assert built.manifest["target"] == target

    assert built.manifest["modules"] |> Enum.map(& &1["name"]) |> Enum.sort() ==
             Enum.map(IexDevBundle.support_modules(), fn module ->
               module |> Atom.to_string() |> String.replace_prefix("Elixir.", "")
             end)
             |> Enum.sort()

    assert {:ok, verified} = IexDevBundle.verify(output)
    assert map_size(verified.modules) == length(IexDevBundle.support_modules())

    assert {:ok, %{reused: true}} =
             IexDevBundle.build(output, target, :desktop_iex_reload_acceptance)

    [entry | _] = verified.manifest["modules"]
    path = Path.join(output, entry["path"])
    assert :ok = File.write(path, "tampered", [:binary])
    assert {:error, :iex_module_hash_mismatch} = IexDevBundle.verify(output)
  end

  test "rejects a runtime mismatch and does not remove a pre-existing output" do
    root = DesktopSetup.Test.TempDir.create!("desktop-iex-support-bundle-existing")
    on_exit(fn -> File.rm_rf(root) end)
    output = Path.join(root, "existing")
    File.mkdir!(output)
    marker = Path.join(output, "keep.txt")
    File.write!(marker, "preserve")

    mismatch = Map.put(target(), "otp_release", "25")

    assert {:error, _reason} =
             IexDevBundle.build(
               Path.join(root, "other"),
               mismatch,
               :desktop_iex_reload_acceptance
             )

    assert {:error, _reason} =
             IexDevBundle.build(output, target(), :desktop_iex_reload_acceptance)

    assert File.read!(marker) == "preserve"
  end

  defp target do
    %{
      "app_id" => "com.example.desktopiexreloadacceptance",
      "app_build_id" => String.duplicate("a", 64),
      "device" => "12345678-1234-1234-1234-123456789abc",
      "elixir_version" => System.version(),
      "erts_version" => List.to_string(:erlang.system_info(:version)),
      "otp_release" => System.otp_release(),
      "os" => "ios",
      "target_arch" => "ios-simulator-arm64"
    }
  end
end
