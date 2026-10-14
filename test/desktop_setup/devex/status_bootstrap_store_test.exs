defmodule DesktopSetup.Devex.StatusBootstrapStoreTest do
  use ExUnit.Case, async: true
  import Bitwise, only: [band: 2]

  alias DesktopSetup.Devex.{StatusBootstrapStore, StatusDevBundle}

  @now ~U[2026-10-06 12:00:00Z]
  @target %{
    "os" => "ios",
    "device" => "C815636D-EC97-4443-8184-A35C80BAAF30",
    "app_id" => "com.example.desktopdevfixture"
  }
  @capability "AAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAA"

  test "consumes a valid app-private bootstrap exactly once and deletes it" do
    root = temp_status_root()
    bootstrap = bootstrap()

    assert :ok = StatusBootstrapStore.write(root, bootstrap, @target, @now)
    assert File.regular?(StatusBootstrapStore.bootstrap_path(root))
    assert {:ok, ^bootstrap} = StatusBootstrapStore.consume(root, @target, @now)
    refute File.exists?(StatusBootstrapStore.bootstrap_path(root))
    assert {:error, :bootstrap_missing} = StatusBootstrapStore.consume(root, @target, @now)

    cleanup(root)
  end

  test "claims one file among concurrent readers and removes it before returning" do
    root = temp_status_root()
    assert :ok = StatusBootstrapStore.write(root, bootstrap(), @target, @now)

    results =
      1..16
      |> Task.async_stream(
        fn _ -> StatusBootstrapStore.consume(root, @target, @now) end,
        max_concurrency: 16,
        timeout: 2_000
      )
      |> Enum.map(fn {:ok, result} -> result end)

    assert Enum.count(results, &match?({:ok, _}, &1)) == 1
    refute File.exists?(StatusBootstrapStore.bootstrap_path(root))

    assert Enum.all?(results, fn
             {:ok, _} -> true
             {:error, reason} -> reason in [:bootstrap_missing, :bootstrap_already_consumed]
           end)

    cleanup(root)
  end

  test "deletes malformed and expired bootstrap files before returning a safe error" do
    root = temp_status_root()
    path = StatusBootstrapStore.bootstrap_path(root)
    File.write!(path, :json.encode(bootstrap(%{"expires_at" => DateTime.to_iso8601(@now)})))

    assert {:error, :invalid_or_expired_bootstrap} =
             StatusBootstrapStore.consume(root, @target, @now)

    refute File.exists?(path)

    File.write!(path, "not-json")

    assert {:error, :invalid_or_expired_bootstrap} =
             StatusBootstrapStore.consume(root, @target, @now)

    refute File.exists?(path)

    cleanup(root)
  end

  test "does not follow a symlink bootstrap file" do
    root = temp_status_root()

    outside =
      Path.join(
        System.tmp_dir!(),
        "desktop-status-bootstrap-#{System.unique_integer([:positive])}"
      )

    File.write!(outside, :json.encode(bootstrap()))
    File.ln_s!(outside, StatusBootstrapStore.bootstrap_path(root))

    assert {:error, :invalid_or_expired_bootstrap} =
             StatusBootstrapStore.consume(root, @target, @now)

    assert File.regular?(outside)

    File.rm!(StatusBootstrapStore.bootstrap_path(root))
    File.rm!(outside)
    cleanup(root)
  end

  test "status bundle fixed support modules are separate from reload allowlists" do
    attrs = bundle_attrs()
    root = temp_status_root()
    output = Path.join(root, "bundle")

    assert {:ok, bundle} = StatusDevBundle.build(output, attrs)
    assert {:ok, verified} = StatusDevBundle.verify(output)
    assert verified.manifest["bundle_id"] == bundle.manifest["bundle_id"]
    assert verified.manifest["status_module_allowlist"] == ["DesktopSetup.Devex.RuntimeStatus"]

    assert Enum.map(verified.manifest["modules"], & &1["name"]) |> Enum.sort() ==
             Enum.map(
               StatusDevBundle.support_modules(),
               &(&1 |> Atom.to_string() |> String.replace_prefix("Elixir.", ""))
             )
             |> Enum.sort()

    refute File.exists?(Path.join(output, "modules"))

    cleanup(root)
  end

  test "status bundle creates missing parent directories with private permissions" do
    root = temp_status_root()
    output = Path.join(root, "build/dev/desktop_dev/status-bundles/bundle")

    assert {:ok, bundle} = StatusDevBundle.build_in(output, bundle_attrs(), root)
    assert {:ok, _verified} = StatusDevBundle.verify(output)
    assert bundle.path == output

    for path <- [
          Path.join(root, "build"),
          Path.join(root, "build/dev"),
          Path.join(root, "build/dev/desktop_dev"),
          Path.join(root, "build/dev/desktop_dev/status-bundles"),
          output,
          Path.join(output, "ebin")
        ] do
      assert {:ok, stat} = File.stat(path)
      assert band(stat.mode, 0o777) == 0o700
    end

    cleanup(root)
  end

  test "status bundle refuses symlinked parent directories" do
    root = temp_status_root()
    real_parent = Path.join(root, "real-parent")
    link_parent = Path.join(root, "linked-parent")
    File.mkdir!(real_parent)
    real_output = Path.join(real_parent, "nested/bundle")
    assert {:ok, original} = StatusDevBundle.build_in(real_output, bundle_attrs(), root)
    File.ln_s!(real_parent, link_parent)

    output = Path.join(link_parent, "nested/bundle")

    assert {:error, :unsafe_status_bundle_parent} =
             StatusDevBundle.build_in(output, bundle_attrs(), root)

    assert {:ok, verified} = StatusDevBundle.verify(real_output)
    assert verified.manifest["bundle_id"] == original.manifest["bundle_id"]
    cleanup(root)
  end

  test "status bundle refuses output paths outside its creation root" do
    root = temp_status_root()
    outside = Path.join(Path.dirname(root), "outside-status-bundle")

    assert {:error, :unsafe_status_bundle_parent} =
             StatusDevBundle.build_in(outside, bundle_attrs(), root)

    refute File.exists?(outside)
    cleanup(root)
  end

  test "status bundle verification rejects tampered support BEAM and symlink modules" do
    root = temp_status_root()
    output = Path.join(root, "bundle")
    assert {:ok, bundle} = StatusDevBundle.build(output, bundle_attrs())
    [entry | _] = bundle.manifest["modules"]
    module_path = Path.join(output, entry["path"])
    bytes = File.read!(module_path)
    File.write!(module_path, bytes <> <<0>>)
    assert {:error, :status_module_hash_mismatch} = StatusDevBundle.verify(output)

    File.write!(module_path, bytes)
    File.rm!(module_path)
    File.ln_s!(System.find_executable("true"), module_path)
    assert {:error, :status_module_unavailable} = StatusDevBundle.verify(output)

    cleanup(root)
  end

  defp temp_status_root do
    root =
      Path.join(DesktopSetup.Test.TempDir.create!("desktop-status-private"), "desktop_dev/status")

    File.mkdir_p!(root)
    root
  end

  defp cleanup(path) do
    ancestor = path |> Path.dirname() |> Path.dirname()
    File.rm_rf(ancestor)
  end

  defp bundle_attrs do
    %{
      target: @target,
      target_arch: "ios-simulator-arm64",
      app: :desktop_setup,
      app_version: "0.2.0",
      app_build_id: String.duplicate("b", 64),
      runtime_profile: %{"database" => "none", "nifs" => "none"},
      status_module_allowlist: [DesktopSetup.Devex.RuntimeStatus]
    }
  end

  defp bootstrap(overrides \\ %{}) do
    Map.merge(
      %{
        "schema_version" => 1,
        "operation" => "status",
        "target" => @target,
        "endpoint" => %{
          "scheme" => "https",
          "host" => "127.0.0.1",
          "port" => 43_121,
          "path" => "/v1/status"
        },
        "server_certificate_sha256" => String.duplicate("a", 64),
        "capability" => @capability,
        "issued_at" => DateTime.to_iso8601(@now),
        "expires_at" => DateTime.add(@now, 60, :second) |> DateTime.to_iso8601()
      },
      overrides
    )
  end
end
