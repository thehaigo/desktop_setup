defmodule DesktopSetup.Devex.StatusTargetAdapter do
  @moduledoc """
  Stages a verified status bundle in an exact app-private target directory.

  iOS support is limited to Simulator data containers. Android uses `run-as`
  and a bounded stdin stream so the bootstrap capability never appears in an
  argv, environment variable, command output, or shared temporary directory.
  The returned callbacks are invoked only by an explicitly confirmed
  `StatusHostSession`; this module does not discover or contact targets itself.

  Cleanup completion means that the exact owned `desktop_dev/status` root was
  removed. Created ancestor directories are removed only while still owned and
  empty; if app data made one nonempty, cleanup preserves it and still reports
  completion after the status root is gone. Ownership checks use `lstat` before
  path-based operations and assume the app-private parent is trusted; this does
  not eliminate a same-parent replacement race between the check and operation.
  """

  alias DesktopSetup.Devex.{
    CommandRunner,
    IexBootstrap,
    IexBootstrapStore,
    IexDevBundle,
    StatusBootstrapStore,
    StatusDevBundle,
    StatusDiagnostic
  }

  @timeout_seconds 20
  @diagnostic_timeout_seconds 2
  @max_capture_bytes 8_192
  @max_capture_lines 32

  @doc "Returns operation-specific stage/launch/cleanup callbacks for one explicit target."
  def callbacks(target, opts \\ [])

  def callbacks(target, opts) when is_map(target) and is_list(opts) do
    cwd = Keyword.get(opts, :cwd, File.cwd!())
    operation = Keyword.get(opts, :operation, :status)
    root_name = if operation == :iex, do: "iex", else: "status"

    command =
      Keyword.get(opts, :command, fn executable, args, timeout ->
        run_command(executable, args, timeout, cwd)
      end)

    stream = Keyword.get(opts, :stream, &stream_command/4)
    state_key = make_ref()

    stage = fn bundle_path, bootstrap, selected_target ->
      if selected_target == target do
        stage_target(
          bundle_path,
          bootstrap,
          target,
          state_key,
          command,
          stream,
          cwd,
          operation,
          root_name
        )
      else
        {:error, :status_target_mismatch}
      end
    end

    launch = fn selected_target ->
      if selected_target == target,
        do: launch_target(target, command, cwd),
        else: {:error, :status_target_mismatch}
    end

    cleanup = fn selected_target ->
      if selected_target == target,
        do: cleanup_target(target, state_key, command, cwd),
        else: {:error, :status_target_mismatch}
    end

    diagnostic = fn selected_target ->
      if selected_target == target,
        do:
          if(operation == :status,
            do: read_target_diagnostic(target, state_key, command, cwd),
            else: {:error, :diagnostic_unavailable}
          ),
        else: {:error, :status_target_mismatch}
    end

    %{stage: stage, launch: launch, diagnostic: diagnostic, cleanup: cleanup}
  end

  def callbacks(_, _), do: {:error, :invalid_status_target}

  defp stage_target(
         bundle_path,
         bootstrap,
         target,
         state_key,
         command,
         stream,
         cwd,
         operation,
         root_name
       ) do
    with {:ok, bundle} <- verify_operation_bundle(operation, bundle_path),
         true <- bundle.manifest["target"] == target,
         true <- valid_target?(target, operation),
         :ok <- validate_operation_bootstrap(operation, bootstrap, target) do
      case target["os"] do
        "ios" ->
          stage_ios(bundle, bootstrap, target, state_key, command, cwd, operation, root_name)

        "android" ->
          stage_android(
            bundle,
            bootstrap,
            target,
            state_key,
            command,
            stream,
            cwd,
            operation,
            root_name
          )

        _ ->
          {:error, :unsupported_status_target}
      end
    else
      _ -> {:error, :status_bundle_mismatch}
    end
  rescue
    _ -> {:error, :status_stage_failed}
  catch
    _, _ -> {:error, :status_stage_failed}
  end

  defp stage_ios(bundle, bootstrap, target, state_key, command, cwd, operation, root_name) do
    with {:ok, container} <- ios_container(target, command, cwd),
         status_root <-
           Path.join([container, "Library", target["app_id"], "desktop_dev", root_name]),
         :ok <-
           remember_new_root(state_key, "ios", status_root, target, nil, container, root_name),
         :ok <- create_ios_parent_chain(container, target["app_id"], state_key),
         :ok <-
           stage_files(
             bundle,
             bootstrap,
             target,
             status_root,
             state_key,
             &mark_ios_root_owned/1,
             operation
           ) do
      :ok
    else
      _ -> {:error, :status_stage_failed}
    end
  rescue
    _ -> {:error, :status_stage_failed}
  end

  defp stage_android(
         bundle,
         bootstrap,
         target,
         state_key,
         command,
         stream,
         cwd,
         operation,
         root_name
       ) do
    adb_args = ["-s", target["device"]]

    with {:ok, home} <- android_home(target, command, cwd),
         status_root <- Path.join([home, "files/desktop_dev", root_name]),
         :ok <-
           remember_remote_new_root(
             state_key,
             "android",
             status_root,
             target,
             bootstrap["endpoint"]["port"],
             home,
             root_name
           ),
         {:ok, parent_created?} <-
           android_prepare(adb_args, target, home, command, cwd, root_name),
         :ok <- mark_owned(state_key, parent_created?),
         :ok <-
           android_stream_bundle(
             adb_args,
             bundle,
             bootstrap,
             target,
             home,
             stream,
             cwd,
             operation,
             root_name
           ),
         :ok <- android_reverse(adb_args, bootstrap["endpoint"]["port"], command, cwd) do
      :ok
    else
      _ -> {:error, :status_stage_failed}
    end
  rescue
    _ -> {:error, :status_stage_failed}
  end

  defp stage_files(bundle, bootstrap, target, status_root, state_key, own_root, operation) do
    ebin = Path.join(status_root, "ebin")

    with :ok <- mkdir_private(status_root),
         :ok <- own_root.(state_key),
         :ok <- mkdir_private(ebin),
         :ok <-
           write_private_new(
             Path.join(status_root, "manifest.json"),
             :json.encode(bundle.manifest) |> IO.iodata_to_binary()
           ),
         :ok <- write_bundle_modules(bundle, ebin),
         :ok <- write_operation_bootstrap(operation, status_root, bootstrap, target),
         :ok <- write_operation_diagnostic(operation, status_root) do
      :ok
    end
  end

  defp write_bundle_modules(bundle, ebin) do
    Enum.reduce_while(bundle.manifest["modules"], :ok, fn entry, :ok ->
      case write_private_new(
             Path.join(ebin, Path.basename(entry["path"])),
             bundle.modules[entry["name"]]
           ) do
        :ok -> {:cont, :ok}
        error -> {:halt, error}
      end
    end)
  end

  defp verify_operation_bundle(:status, path), do: StatusDevBundle.verify(path)
  defp verify_operation_bundle(:iex, path), do: IexDevBundle.verify(path)
  defp verify_operation_bundle(_, _), do: {:error, :unsupported_dev_bundle}

  defp validate_operation_bootstrap(:status, _bootstrap, _target), do: :ok

  defp validate_operation_bootstrap(:iex, bootstrap, target) do
    case IexBootstrap.validate(bootstrap, target) do
      {:ok, _grant} -> :ok
      _ -> {:error, :invalid_bootstrap}
    end
  end

  defp write_operation_bootstrap(:status, root, bootstrap, target),
    do: StatusBootstrapStore.write(root, bootstrap, target)

  defp write_operation_bootstrap(:iex, root, bootstrap, target),
    do: IexBootstrapStore.write(root, bootstrap, target)

  defp write_operation_bootstrap(_, _, _, _), do: {:error, :unsupported_dev_operation}

  defp write_operation_diagnostic(:status, root),
    do:
      StatusBootstrapStore.write_diagnostic(
        root,
        :target_bootstrap,
        :entrypoint_not_observed,
        :host
      )

  defp write_operation_diagnostic(:iex, _root), do: :ok

  defp operation_bootstrap_entries(:status, bootstrap) do
    [
      {"bootstrap.json", :json.encode(bootstrap) |> IO.iodata_to_binary()},
      {
        "diagnostic.json",
        :json.encode(StatusDiagnostic.new(:target_bootstrap, :entrypoint_not_observed, :host))
        |> IO.iodata_to_binary()
      }
    ]
  end

  defp operation_bootstrap_entries(:iex, bootstrap),
    do: [{"bootstrap.json", :json.encode(bootstrap) |> IO.iodata_to_binary()}]

  defp operation_bootstrap_entries(_, _), do: []

  defp android_prepare(adb_args, target, home, command, cwd, root_name) do
    files_root = Path.join(home, "files")
    dev_root = Path.join(files_root, "desktop_dev")
    status_root = Path.join(dev_root, root_name)
    ebin = Path.join(status_root, "ebin")

    script =
      "set -e; test -d #{files_root}; test ! -L #{files_root}; " <>
        "created_dev=0; created_status=0; created_ebin=0; " <>
        "trap 'if [ \"$created_ebin\" = 1 ]; then rmdir #{ebin} 2>/dev/null || true; fi; " <>
        "if [ \"$created_status\" = 1 ]; then rmdir #{status_root} 2>/dev/null || true; fi; " <>
        "if [ \"$created_dev\" = 1 ]; then rmdir #{dev_root} 2>/dev/null || true; fi' EXIT; " <>
        "if [ -e #{dev_root} ]; then test -d #{dev_root} && test ! -L #{dev_root}; " <>
        "else mkdir #{dev_root}; chmod 700 #{dev_root}; created_dev=1; fi; " <>
        "test ! -e #{status_root}; mkdir #{status_root}; created_status=1; " <>
        "chmod 700 #{status_root}; mkdir #{ebin}; created_ebin=1; chmod 700 #{ebin}; " <>
        "trap - EXIT; printf '%s' \"$created_dev\""

    args = adb_args ++ ["shell", "-T", "run-as", target["app_id"], "sh", "-c", script]

    with {:ok, output} <- run_capture(command, "adb", args, cwd),
         parent_created? <- String.trim(output),
         true <- parent_created? in ["0", "1"] do
      {:ok, parent_created? == "1"}
    else
      _ -> {:error, :target_directory_create_failed}
    end
  end

  defp android_stream_bundle(
         adb_args,
         bundle,
         bootstrap,
         target,
         home,
         stream,
         cwd,
         operation,
         root_name
       ) do
    entries =
      [{"manifest.json", :json.encode(bundle.manifest) |> IO.iodata_to_binary()}] ++
        Enum.map(bundle.manifest["modules"], fn entry ->
          {"ebin/" <> Path.basename(entry["path"]), bundle.modules[entry["name"]]}
        end) ++
        operation_bootstrap_entries(operation, bootstrap)

    Enum.reduce_while(entries, :ok, fn {relative_path, bytes}, :ok ->
      if is_binary(bytes) and byte_size(bytes) in 1..max_entry_bytes(relative_path, operation) do
        path = Path.join([home, "files/desktop_dev", root_name, relative_path])

        script =
          "umask 077; test ! -e #{path} && head -c #{byte_size(bytes)} > #{path} && chmod 600 #{path}"

        args = adb_args ++ ["shell", "-T", "run-as", target["app_id"], "sh", "-c", script]

        case stream.("adb", args, bytes, cwd) do
          :ok -> {:cont, :ok}
          _ -> {:halt, {:error, :status_stream_failed}}
        end
      else
        {:halt, {:error, :status_stream_failed}}
      end
    end)
  end

  defp max_entry_bytes("bootstrap.json", :status), do: StatusBootstrapStore.max_bytes()
  defp max_entry_bytes("bootstrap.json", :iex), do: IexBootstrapStore.max_bytes()
  defp max_entry_bytes("diagnostic.json", :status), do: StatusDiagnostic.max_bytes()
  defp max_entry_bytes("manifest.json", :status), do: StatusDevBundle.max_manifest_bytes()
  defp max_entry_bytes("manifest.json", :iex), do: IexDevBundle.max_manifest_bytes()
  defp max_entry_bytes("ebin/" <> _, :status), do: StatusDevBundle.max_module_bytes()
  defp max_entry_bytes("ebin/" <> _, :iex), do: IexDevBundle.max_module_bytes()
  defp max_entry_bytes(_, _), do: 0

  defp android_home(target, command, cwd) do
    args = ["-s", target["device"], "shell", "-T", "run-as", target["app_id"], "pwd"]

    with {:ok, output} <- run_capture(command, "adb", args, cwd),
         home <- String.trim(output),
         true <- android_home_matches?(home, target["app_id"]) do
      {:ok, home}
    else
      _ -> {:error, :android_private_directory_unavailable}
    end
  end

  defp android_home_matches?(home, app_id) do
    home in ["/data/user/0/#{app_id}", "/data/data/#{app_id}"]
  end

  defp android_reverse(adb_args, port, command, cwd)
       when is_integer(port) and port in 1..65_535 do
    run_ok(command, "adb", adb_args ++ ["reverse", "tcp:#{port}", "tcp:#{port}"], cwd)
  end

  defp android_reverse(_, _, _, _), do: {:error, :invalid_status_port}

  defp ios_container(target, command, cwd) do
    with {:ok, output} <-
           run_capture(
             command,
             "xcrun",
             ["simctl", "get_app_container", target["device"], target["app_id"], "data"],
             cwd
           ),
         container <- String.trim(output),
         true <- Path.type(container) == :absolute,
         {:ok, %{type: :directory}} <- File.lstat(container) do
      {:ok, Path.expand(container)}
    else
      _ -> {:error, :ios_simulator_container_unavailable}
    end
  end

  defp launch_target(%{"os" => "ios"} = target, command, cwd) do
    run_ok(
      command,
      "xcrun",
      ["simctl", "launch", "--terminate-running-process", target["device"], target["app_id"]],
      cwd
    )
  end

  defp launch_target(%{"os" => "android"} = target, command, cwd) do
    args = ["-s", target["device"]]

    with :ok <-
           run_ok(command, "adb", args ++ ["shell", "am", "force-stop", target["app_id"]], cwd),
         :ok <-
           run_ok(command, "adb", args ++ ["shell", "monkey", "-p", target["app_id"], "1"], cwd) do
      :ok
    else
      _ -> {:error, :status_launch_failed}
    end
  end

  defp launch_target(_, _, _), do: {:error, :unsupported_status_target}

  defp cleanup_target(_target, state_key, command, cwd) do
    state = Process.get(state_key)

    result =
      case state do
        %{os: "ios", status_root: _root} = ios_state ->
          cleanup_ios_state(ios_state)

        %{
          owned: true,
          os: "android",
          app_id: app_id,
          device: device,
          port: port,
          private_home: home
        } = state ->
          android_cleanup(
            device,
            app_id,
            home,
            port,
            Map.get(state, :parent_created, false),
            command,
            cwd,
            Map.get(state, :root_name, "status")
          )

        _ ->
          :ok
      end

    Process.delete(state_key)
    result
  rescue
    _ -> {:error, :status_cleanup_failed}
  end

  defp read_target_diagnostic(%{"os" => "ios"}, state_key, _command, _cwd) do
    case Process.get(state_key) do
      %{os: "ios", status_root: root} = state ->
        read_ios_diagnostic(root, state)

      _ ->
        {:error, :diagnostic_unavailable}
    end
  rescue
    _ -> {:error, :diagnostic_unavailable}
  end

  defp read_target_diagnostic(
         %{"os" => "android", "app_id" => app_id, "device" => device},
         state_key,
         command,
         cwd
       ) do
    case Process.get(state_key) do
      %{owned: true, os: "android", private_home: home} ->
        path = Path.join([home, "files", "desktop_dev", "status", "diagnostic.json"])

        args = ["-s", device, "shell", "-T", "run-as", app_id, "cat", path]

        case run_capture(
               command,
               "adb",
               args,
               cwd,
               @diagnostic_timeout_seconds,
               StatusDiagnostic.max_bytes()
             ) do
          {:ok, output} ->
            case decode_diagnostic_output(output) do
              {:ok, diagnostic} -> observed_diagnostic(diagnostic, :marker_read)
              {:error, :marker_invalid} -> host_diagnostic(:marker_invalid)
            end

          _ ->
            host_diagnostic(:marker_read_failed)
        end

      _ ->
        {:error, :diagnostic_unavailable}
    end
  rescue
    _ -> host_diagnostic(:marker_read_failed)
  catch
    _, _ -> host_diagnostic(:marker_read_failed)
  end

  defp read_target_diagnostic(_, _, _, _), do: {:error, :diagnostic_unavailable}

  defp read_ios_diagnostic(root, state) do
    case File.lstat(root) do
      {:error, :enoent} ->
        host_diagnostic(:root_missing)

      {:ok, %File.Stat{type: :directory} = stat} ->
        with :ok <- verify_ios_parent_chain_state(state),
             true <- same_directory?(stat, state.status_root_identity),
             {:ok, diagnostic} <- StatusBootstrapStore.read_diagnostic_result(root) do
          observed_diagnostic(diagnostic, :marker_read)
        else
          {:error, reason}
          when reason in [:root_missing, :marker_missing, :marker_invalid, :marker_read_failed] ->
            host_diagnostic(reason)

          _ ->
            host_diagnostic(:ownership_mismatch)
        end

      _ ->
        host_diagnostic(:ownership_mismatch)
    end
  rescue
    _ -> host_diagnostic(:marker_read_failed)
  catch
    _, _ -> host_diagnostic(:marker_read_failed)
  end

  defp host_diagnostic(reason) do
    diagnostic = StatusDiagnostic.new(:target_diagnostic, reason, :host)
    observation = reason

    observed_diagnostic(diagnostic, observation)
  end

  defp observed_diagnostic(diagnostic, observation) do
    case StatusDiagnostic.with_observation(diagnostic, observation) do
      {:ok, observed} -> {:ok, observed}
      _ -> {:error, :diagnostic_unavailable}
    end
  end

  defp decode_diagnostic_output(output) when is_binary(output) do
    with document when is_map(document) <- :json.decode(output),
         {:ok, diagnostic} <- StatusDiagnostic.validate(document) do
      {:ok, diagnostic}
    else
      _ -> {:error, :marker_invalid}
    end
  rescue
    _ -> {:error, :marker_invalid}
  catch
    _, _ -> {:error, :marker_invalid}
  end

  defp android_cleanup(device, app_id, home, port, parent_created?, command, cwd, root_name) do
    adb_args = ["-s", device]
    files_root = Path.join(home, "files")
    dev_root = Path.join(files_root, "desktop_dev")
    status_root = Path.join(dev_root, root_name)

    parent_cleanup = if parent_created?, do: "rmdir #{dev_root} 2>/dev/null || true; ", else: ""

    script =
      "test -d #{files_root} && test ! -L #{files_root} && test ! -L #{dev_root} && " <>
        "if [ -d #{status_root} ] && [ ! -L #{status_root} ]; then " <>
        "rm -rf #{status_root}; else test ! -e #{status_root}; fi; " <>
        parent_cleanup

    remove_files =
      run_ok(
        command,
        "adb",
        adb_args ++ ["shell", "-T", "run-as", app_id, "sh", "-c", script],
        cwd
      )

    reverse =
      if is_integer(port) and port in 1..65_535,
        do: run_ok(command, "adb", adb_args ++ ["reverse", "--remove", "tcp:#{port}"], cwd),
        else: :ok

    if remove_files == :ok and reverse == :ok, do: :ok, else: {:error, :status_cleanup_failed}
  end

  defp create_ios_parent_chain(container, app_id, state_key) do
    with {:ok, %File.Stat{type: :directory} = container_stat} <- File.lstat(container),
         :ok <- record_ios_base(state_key, container, container_stat) do
      ["Library", app_id, "desktop_dev"]
      |> Enum.reduce_while({:ok, container}, fn component, {:ok, parent} ->
        path = Path.join(parent, component)

        with :ok <- verify_ios_parent_chain(state_key),
             {:ok, _entry} <- ensure_ios_parent_directory(path, state_key) do
          {:cont, {:ok, path}}
        else
          _ -> {:halt, {:error, :unsafe_status_parent}}
        end
      end)
      |> case do
        {:ok, _path} -> :ok
        error -> error
      end
    else
      _ -> {:error, :unsafe_status_parent}
    end
  rescue
    _ -> {:error, :unsafe_status_parent}
  end

  defp ensure_ios_parent_directory(path, state_key) do
    case File.lstat(path) do
      {:ok, %File.Stat{type: :directory} = stat} ->
        entry = ios_directory_entry(path, stat, false)
        record_ios_parent(state_key, entry)
        {:ok, entry}

      {:ok, _} ->
        {:error, :unsafe_status_parent}

      {:error, :enoent} ->
        create_ios_parent_directory(path, state_key)

      {:error, _} ->
        {:error, :unsafe_status_parent}
    end
  end

  defp create_ios_parent_directory(path, state_key) do
    case File.mkdir(path) do
      :ok ->
        with {:ok, %File.Stat{type: :directory} = stat} <- File.lstat(path) do
          entry = ios_directory_entry(path, stat, true)
          record_ios_parent(state_key, entry)

          with :ok <- File.chmod(path, 0o700),
               {:ok, %File.Stat{type: :directory} = current} <- File.lstat(path),
               true <- same_directory?(current, entry.identity) do
            {:ok, entry}
          else
            _ -> {:error, :status_directory_permissions_failed}
          end
        else
          _ -> {:error, :unsafe_status_parent}
        end

      {:error, :eexist} ->
        {:error, :unsafe_status_parent}

      {:error, _} ->
        {:error, :status_directory_create_failed}
    end
  rescue
    _ -> {:error, :status_directory_create_failed}
  end

  defp record_ios_base(state_key, path, stat) do
    case Process.get(state_key) do
      %{os: "ios"} = state ->
        Process.put(state_key, %{state | ios_base: ios_directory_entry(path, stat, false)})
        :ok

      _ ->
        {:error, :status_ownership_unavailable}
    end
  end

  defp record_ios_parent(state_key, entry) do
    case Process.get(state_key) do
      %{os: "ios"} = state ->
        Process.put(state_key, %{state | ios_parent_chain: state.ios_parent_chain ++ [entry]})
        :ok

      _ ->
        {:error, :status_ownership_unavailable}
    end
  end

  defp ios_directory_entry(path, %File.Stat{} = stat, created?) do
    %{path: path, identity: directory_identity(stat), created: created?}
  end

  defp directory_identity(%File.Stat{} = stat),
    do: {stat.major_device, stat.minor_device, stat.inode}

  defp same_directory?(%File.Stat{type: :directory} = stat, identity),
    do: directory_identity(stat) == identity

  defp verify_ios_parent_chain(state_key),
    do: verify_ios_parent_chain_state(Process.get(state_key))

  defp verify_ios_parent_chain_state(%{os: "ios", ios_base: %{} = base, ios_parent_chain: chain}) do
    Enum.reduce_while([base | chain], :ok, fn entry, :ok ->
      case File.lstat(entry.path) do
        {:ok, %File.Stat{type: :directory} = stat} ->
          if same_directory?(stat, entry.identity),
            do: {:cont, :ok},
            else: {:halt, {:error, :unsafe_status_parent}}

        _ ->
          {:halt, {:error, :unsafe_status_parent}}
      end
    end)
  end

  defp verify_ios_parent_chain_state(_), do: {:error, :status_ownership_unavailable}

  defp mark_ios_root_owned(state_key) do
    with :ok <- verify_ios_parent_chain(state_key),
         %{os: "ios", owned: false, status_root: root} = state <- Process.get(state_key),
         {:ok, %File.Stat{type: :directory} = stat} <- File.lstat(root) do
      Process.put(state_key, %{
        state
        | owned: true,
          status_root_identity: directory_identity(stat)
      })

      :ok
    else
      _ -> {:error, :status_ownership_unavailable}
    end
  end

  defp cleanup_ios_state(%{owned: false, status_root: status_root}) do
    case File.lstat(status_root) do
      {:error, :enoent} -> :ok
      _ -> {:error, :status_root_unconfirmed}
    end
  rescue
    _ -> {:error, :status_root_unconfirmed}
  end

  defp cleanup_ios_state(state) do
    # Completion is the exact owned status-root removal; newly nonempty app
    # parents are retained by remove_ios_created_parents/1 as application data.
    case verify_ios_root_parent_chain_state(state) do
      :ok ->
        case remove_ios_status_root(state.status_root, state[:status_root_identity]) do
          :ok ->
            case remove_ios_created_parents(Enum.reverse(state.ios_parent_chain)) do
              :ok -> :ok
              _ -> {:error, :owned_parent_unconfirmed}
            end

          _ ->
            {:error, :status_root_unconfirmed}
        end

      _ ->
        {:error, :owned_parent_unconfirmed}
    end
  rescue
    _ -> {:error, :owned_parent_unconfirmed}
  end

  defp verify_ios_root_parent_chain_state(%{
         os: "ios",
         ios_base: %{path: base_path, identity: base_identity},
         ios_parent_chain: chain,
         status_root: status_root
       }) do
    with true <- descendant_path?(status_root, base_path),
         {:ok, %File.Stat{type: :directory} = base_stat} <- File.lstat(base_path),
         true <- same_directory?(base_stat, base_identity),
         true <- Enum.all?(chain, &real_directory?(&1.path)) do
      :ok
    else
      _ -> {:error, :owned_parent_unconfirmed}
    end
  end

  defp verify_ios_root_parent_chain_state(_), do: {:error, :owned_parent_unconfirmed}

  defp descendant_path?(path, base_path) do
    relative = Path.relative_to(Path.expand(path), Path.expand(base_path))

    relative != "." and Path.type(relative) != :absolute and relative != ".." and
      not String.starts_with?(relative, "../")
  end

  defp real_directory?(path) do
    case File.lstat(path) do
      {:ok, %File.Stat{type: :directory}} -> true
      _ -> false
    end
  end

  defp remove_ios_status_root(root, nil) do
    case File.lstat(root) do
      {:error, :enoent} -> :ok
      _ -> {:error, :status_cleanup_failed}
    end
  end

  defp remove_ios_status_root(root, identity) do
    case File.lstat(root) do
      {:ok, %File.Stat{type: :directory} = stat} ->
        if same_directory?(stat, identity) do
          case File.rm_rf(root) do
            {:ok, _removed_paths} -> :ok
            {:error, _reason, _failed_path} -> {:error, :status_cleanup_failed}
          end
        else
          {:error, :status_cleanup_failed}
        end

      {:error, :enoent} ->
        :ok

      _ ->
        {:error, :status_cleanup_failed}
    end
  end

  defp remove_ios_created_parents(entries) do
    Enum.reduce_while(entries, :ok, fn
      %{created: false}, :ok ->
        {:cont, :ok}

      %{created: true, path: path, identity: identity}, :ok ->
        case File.lstat(path) do
          {:ok, %File.Stat{type: :directory} = stat} ->
            if same_directory?(stat, identity) do
              case File.rmdir(path) do
                :ok -> {:cont, :ok}
                {:error, :enoent} -> {:cont, :ok}
                {:error, reason} when reason in [:eexist, :enotempty] -> {:cont, :ok}
                _ -> {:halt, {:error, :status_cleanup_failed}}
              end
            else
              {:cont, :ok}
            end

          {:ok, _replaced_entry} ->
            {:cont, :ok}

          {:error, :enoent} ->
            {:cont, :ok}

          _ ->
            {:halt, {:error, :status_cleanup_failed}}
        end
    end)
  end

  defp remember_new_root(state_key, os, status_root, target, port, private_home, root_name) do
    case File.lstat(status_root) do
      {:error, :enoent} ->
        state = %{
          os: os,
          status_root: status_root,
          target: target,
          port: port,
          private_home: private_home,
          root_name: root_name,
          owned: false
        }

        state =
          if os == "ios",
            do:
              Map.merge(state, %{ios_base: nil, ios_parent_chain: [], status_root_identity: nil}),
            else: state

        Process.put(state_key, state)

        :ok

      _ ->
        {:error, :status_directory_already_exists}
    end
  end

  defp remember_remote_new_root(state_key, os, status_root, target, port, private_home, root_name) do
    Process.put(state_key, %{
      os: os,
      status_root: status_root,
      target: target,
      app_id: target["app_id"],
      device: target["device"],
      port: port,
      private_home: private_home,
      root_name: root_name,
      owned: false
    })

    :ok
  end

  defp mark_owned(state_key, parent_created?) do
    case Process.get(state_key) do
      %{owned: false} = state ->
        Process.put(state_key, Map.merge(state, %{owned: true, parent_created: parent_created?}))
        :ok

      %{owned: true} ->
        :ok

      _ ->
        {:error, :status_ownership_unavailable}
    end
  end

  defp mkdir_private(path) do
    case File.mkdir(path) do
      :ok ->
        case File.chmod(path, 0o700) do
          :ok ->
            :ok

          _ ->
            _ = File.rmdir(path)
            {:error, :status_directory_permissions_failed}
        end

      {:error, :eexist} ->
        {:error, :status_directory_already_exists}

      {:error, _} ->
        {:error, :status_directory_create_failed}
    end
  end

  defp write_private_new(path, bytes) when is_binary(bytes) do
    case File.open(path, [:write, :binary, :exclusive]) do
      {:ok, io} ->
        result =
          with :ok <- File.chmod(path, 0o600),
               :ok <- IO.binwrite(io, bytes) do
            :ok
          end

        close = File.close(io)
        if result == :ok and close == :ok, do: :ok, else: {:error, :status_file_write_failed}

      {:error, _} ->
        {:error, :status_file_write_failed}
    end
  end

  defp run_ok(command, executable, args, _cwd) do
    case command.(executable, args, @timeout_seconds) do
      {:ok, 0, _output} -> :ok
      _ -> {:error, :target_command_failed}
    end
  rescue
    _ -> {:error, :target_command_failed}
  end

  defp run_capture(
         command,
         executable,
         args,
         _cwd,
         timeout_seconds \\ @timeout_seconds,
         max_bytes \\ @max_capture_bytes
       ) do
    case command.(executable, args, timeout_seconds) do
      {:ok, 0, output} when is_binary(output) and byte_size(output) <= max_bytes ->
        {:ok, output}

      _ ->
        {:error, :target_command_failed}
    end
  rescue
    _ -> {:error, :target_command_failed}
  end

  defp run_command(executable, args, timeout_seconds, cwd) do
    case System.find_executable(executable) do
      nil ->
        {:error, :executable_unavailable}

      path ->
        command = %{executable: path, args: args, cwd: cwd}

        case CommandRunner.run_capture_bounded(
               command,
               timeout_seconds,
               @max_capture_lines,
               @max_capture_bytes
             ) do
          {:ok, 0, output, _summary} -> {:ok, 0, output}
          {:ok, status, _output, _summary} -> {:error, {:exit_status, status}}
          {:error, :timeout, _output, _summary} -> {:error, :timeout}
          _ -> {:error, :command_failed}
        end
    end
  rescue
    _ -> {:error, :command_failed}
  end

  defp stream_command(executable, args, bytes, cwd)
       when is_binary(executable) and is_list(args) and is_binary(bytes) and
              is_binary(cwd) do
    with path when is_binary(path) <- System.find_executable(executable),
         {:ok, port} <- open_stream_port(path, args, cwd),
         true <- Port.command(port, bytes) do
      await_stream_port(port, System.monotonic_time(:millisecond) + @timeout_seconds * 1_000)
    else
      _ -> {:error, :stream_failed}
    end
  rescue
    _ -> {:error, :stream_failed}
  end

  defp stream_command(_, _, _, _), do: {:error, :stream_failed}

  defp open_stream_port(path, args, cwd) do
    port =
      Port.open({:spawn_executable, String.to_charlist(path)}, [
        :binary,
        :exit_status,
        :use_stdio,
        :stderr_to_stdout,
        :hide,
        args: Enum.map(args, &String.to_charlist/1),
        cd: String.to_charlist(cwd)
      ])

    {:ok, port}
  rescue
    _ -> {:error, :stream_spawn_failed}
  end

  defp await_stream_port(port, deadline) do
    remaining = max(deadline - System.monotonic_time(:millisecond), 0)

    receive do
      {^port, {:data, _output}} -> await_stream_port(port, deadline)
      {^port, {:exit_status, 0}} -> :ok
      {^port, {:exit_status, _status}} -> {:error, :stream_failed}
      {^port, :closed} -> {:error, :stream_failed}
    after
      remaining ->
        _ = Port.close(port)
        {:error, :stream_timeout}
    end
  end

  defp valid_target?(target, :status), do: valid_target?(target)

  defp valid_target?(target, :iex) do
    Map.keys(target) |> Enum.sort() ==
      Enum.sort(
        ~w(app_build_id app_id device elixir_version erts_version otp_release os target_arch)
      ) and
      target["os"] in ["ios", "android"] and is_binary(target["app_id"]) and
      Regex.match?(~r/\A[A-Za-z0-9-]+(?:\.[A-Za-z0-9-]+)+\z/, target["app_id"]) and
      is_binary(target["device"]) and byte_size(target["device"]) in 1..128
  rescue
    _ -> false
  end

  defp valid_target?(target) do
    Map.keys(target) |> Enum.sort() == Enum.sort(~w(app_id os device)) and
      target["os"] in ["ios", "android"] and
      is_binary(target["app_id"]) and
      Regex.match?(~r/\A[A-Za-z0-9-]+(?:\.[A-Za-z0-9-]+)+\z/, target["app_id"]) and
      is_binary(target["device"]) and byte_size(target["device"]) in 1..128
  end
end
