defmodule DesktopSetup.IosCarthage do
  @moduledoc false

  @minimum_ios_version "17.4"
  @checkout_components ["Carthage", "Checkouts", "ZIPFoundation", "ZIPFoundation.xcodeproj"]
  @deployment_target ~r/(IPHONEOS_DEPLOYMENT_TARGET\s*=\s*)([0-9]+(?:\.[0-9]+)*)(\s*;)/

  @doc "Updates ZIPFoundation's checked-out project to the iOS minimum used by the template."
  def patch_zipfoundation_checkout!(native_project_path) when is_binary(native_project_path) do
    with {:ok, project_file} <- zipfoundation_project_file(native_project_path),
         {:ok, source} <- File.read(project_file),
         {:ok, patched} <- update_deployment_targets(source, @minimum_ios_version),
         :ok <- revalidate_project_file(native_project_path, project_file),
         :ok <- write_if_changed(project_file, source, patched) do
      :ok
    else
      _ ->
        Mix.raise(
          "Could not update the ZIPFoundation iOS deployment target to #{@minimum_ios_version}; the Carthage checkout was left in place."
        )
    end
  end

  @doc false
  def update_deployment_targets(project, minimum \\ @minimum_ios_version)

  def update_deployment_targets(project, minimum)
      when is_binary(project) and is_binary(minimum) do
    with {:ok, minimum_parts} <- version_parts(minimum),
         [_ | _] <- Regex.scan(@deployment_target, project) do
      updated =
        Regex.replace(@deployment_target, project, fn match ->
          [prefix, current, suffix] =
            Regex.run(@deployment_target, match, capture: :all_but_first)

          case version_parts(current) do
            {:ok, current_parts} when current_parts < minimum_parts -> prefix <> minimum <> suffix
            _ -> match
          end
        end)

      {:ok, updated}
    else
      [] -> {:error, :deployment_target_not_found}
      _ -> {:error, :invalid_deployment_target}
    end
  rescue
    _ -> {:error, :invalid_deployment_target}
  end

  def update_deployment_targets(_, _), do: {:error, :invalid_deployment_target}

  defp zipfoundation_project_file(native_project_path) do
    root = Path.expand(native_project_path)

    with {:ok, %{type: :directory}} <- File.lstat(root),
         {:ok, project_directory} <- checkout_project_directory(root),
         project_file <- Path.join(project_directory, "project.pbxproj"),
         {:ok, %{type: :regular}} <- File.lstat(project_file) do
      {:ok, project_file}
    else
      _ -> {:error, :unsafe_checkout_path}
    end
  rescue
    _ -> {:error, :unsafe_checkout_path}
  end

  defp checkout_project_directory(root) do
    Enum.reduce_while(@checkout_components, {:ok, root}, fn component, {:ok, parent} ->
      path = Path.join(parent, component)

      case File.lstat(path) do
        {:ok, %{type: :directory}} -> {:cont, {:ok, path}}
        _ -> {:halt, {:error, :unsafe_checkout_path}}
      end
    end)
  end

  defp revalidate_project_file(native_project_path, expected_file) do
    case zipfoundation_project_file(native_project_path) do
      {:ok, ^expected_file} -> :ok
      _ -> {:error, :unsafe_checkout_path}
    end
  end

  defp write_if_changed(_path, source, source), do: :ok

  defp write_if_changed(path, _source, patched), do: File.write(path, patched)

  defp version_parts(version) do
    if Regex.match?(~r/\A[0-9]+(?:\.[0-9]+)*\z/, version) do
      {:ok, Enum.map(String.split(version, "."), &String.to_integer/1)}
    else
      {:error, :invalid_deployment_target}
    end
  end
end
