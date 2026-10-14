defmodule DesktopSetup.Test.DevControlFixtures do
  alias DesktopSetup.Devex.{DevBundle, ReplayGuard}

  def compile_module(value \\ :old) do
    module = "DesktopDevFixture.Module#{System.unique_integer([:positive, :monotonic])}"
    compile_module(module, value)
  end

  def compile_module(module, value) when is_binary(module) do
    source = "defmodule #{module} do\n def value, do: #{inspect(value)}\nend"
    [{module_atom, beam}] = Code.compile_string(source)
    %{name: DevBundle.normalize_module(module_atom), beam: beam}
  end

  def attrs(modules, overrides \\ []) do
    names = Enum.map(modules, & &1.name)

    Map.merge(
      %{
        environment: :dev,
        app_id: "com.example.desktopdevfixture",
        os: :ios,
        target_arch: "ios-simulator-arm64",
        app: :desktop_dev_fixture,
        app_version: "0.1.0",
        source_revision: "fixture-revision",
        mix_exs_sha256: String.duplicate("a", 64),
        mix_lock_sha256: nil,
        elixir_version: System.version(),
        otp_release: System.otp_release(),
        erts_version: :erlang.system_info(:version) |> List.to_string(),
        allowlist: names,
        modules: modules
      },
      Map.new(overrides)
    )
  end

  def write_bundle(modules \\ nil, overrides \\ []) do
    modules = modules || [compile_module(:new)]

    temp_root = DesktopSetup.Test.TempDir.create!("desktop-dev-fixture")
    output = Path.join(temp_root, "bundle")

    {:ok, bundle} = DevBundle.write(output, attrs(modules, overrides))
    Map.put(bundle, :temp_root, temp_root)
  end

  def cleanup_bundle(%{temp_root: temp_root}), do: File.rm_rf(temp_root)

  def runtime_identity(identity),
    do: Map.take(identity, ~w(app_id os target_arch otp_release erts_version elixir_version))

  def target(bundle, overrides \\ %{}) do
    identity = runtime_identity(bundle.manifest["identity"])

    Map.merge(
      %{
        "target" => %{
          "os" => identity["os"],
          "device" => "C815636D-EC97-4443-8184-A35C80BAAF30",
          "app_id" => identity["app_id"]
        },
        "build_id" => String.duplicate("b", 64),
        "runtime_identity" => identity,
        "runtime_status" => %{
          "app_version" => bundle.manifest["identity"]["app_version"],
          "app_build_id" => String.duplicate("b", 64),
          "runtime_profile" => %{"database" => "none", "nifs" => "none"},
          "loaded_module_count" => length(:code.all_loaded())
        },
        "vm_metrics" => %{
          "memory_bytes" => %{"total" => 100_000_000, "processes" => 20_000_000},
          "process_count" => 100,
          "process_limit" => 1_000_000,
          "schedulers" => %{
            "normal_total" => 8,
            "normal_online" => 8,
            "dirty_cpu_total" => 8,
            "dirty_cpu_online" => 8,
            "dirty_io_total" => 10
          },
          "capture_duration_us" => 250
        },
        "allowlist" =>
          Map.new(bundle.manifest["modules"], fn module ->
            {module["name"], %{"restart_required" => false}}
          end),
        "loaded_module_hashes" => %{}
      },
      Map.new(overrides)
    )
  end

  def auth_session(now \\ DateTime.utc_now(), overrides \\ %{}) do
    Map.merge(
      %{
        authenticated: true,
        principal_id: "fixture.operator",
        session_id: "fixture-session-#{System.unique_integer([:positive, :monotonic])}",
        authorized_operation: "status",
        authorized_target: nil,
        authorized_app_id: nil,
        authorized_module: nil,
        expires_at: DateTime.add(now, 60, :second),
        credential_sentinel: "SENTINEL_AUTH_CREDENTIAL"
      },
      Map.new(overrides)
    )
  end

  def auth_session_for(request, now \\ DateTime.utc_now(), overrides \\ %{}) do
    auth_session(
      now,
      Map.merge(
        %{
          authorized_operation: request["operation"],
          authorized_target: request["target"],
          authorized_app_id: request["target"]["app_id"],
          authorized_module: if(request["operation"] == "reload", do: request["module"])
        },
        Map.new(overrides)
      )
    )
  end

  def callbacks(initial_beam, opts \\ []) do
    {:ok, replay_guard} = ReplayGuard.start_link()

    ExUnit.Callbacks.on_exit(fn ->
      if Process.alive?(replay_guard), do: GenServer.stop(replay_guard)
    end)

    Process.put(:desktop_dev_loaded_beam, initial_beam)
    Process.put(:desktop_dev_callbacks, opts)

    %{
      snapshot: fn _module -> {:ok, Process.get(:desktop_dev_loaded_beam)} end,
      load: fn _module, beam ->
        Process.put(:desktop_dev_loaded_beam, beam)
        send(self(), {:desktop_dev_load, beam})

        if Keyword.get(Process.get(:desktop_dev_callbacks), :fail_load, false),
          do: {:error, :load_failed},
          else: :ok
      end,
      verify: fn _module, expected_digest ->
        actual = Process.get(:desktop_dev_loaded_beam) |> sha256()

        if Keyword.get(Process.get(:desktop_dev_callbacks), :fail_verify, false) or
             actual != expected_digest,
           do: {:error, :verify_failed},
           else: :ok
      end,
      restore: fn _module, beam ->
        if Keyword.get(Process.get(:desktop_dev_callbacks), :fail_restore, false) do
          {:error, :restore_failed}
        else
          Process.put(:desktop_dev_loaded_beam, beam)
          :ok
        end
      end,
      audit: fn event ->
        send(self(), {:desktop_dev_audit, event})

        fail? =
          (event["phase"] == "reload_complete" and
             Keyword.get(Process.get(:desktop_dev_callbacks), :fail_completion_audit, false)) or
            (event["phase"] == "reload_start" and
               Keyword.get(Process.get(:desktop_dev_callbacks), :fail_start_audit, false))

        if fail?,
          do: {:error, :audit_unavailable},
          else: :ok
      end,
      claim_request: fn session_id, request_id, operation, expires_at, now ->
        ReplayGuard.claim(replay_guard, session_id, request_id, operation, expires_at, now)
      end
    }
  end

  def loaded_beam, do: Process.get(:desktop_dev_loaded_beam)

  defp sha256(binary), do: :crypto.hash(:sha256, binary) |> Base.encode16(case: :lower)
end
