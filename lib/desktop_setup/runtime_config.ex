defmodule DesktopSetup.RuntimeConfig do
  @moduledoc false

  @config_name "desktop_runtime.conf"
  @header_name "desktop_runtime_config.hpp"
  @status_header_name "desktop_status_startup.hpp"

  def copy_ios_files!(project_root) when is_binary(project_root) do
    template_dir = Path.join(:code.priv_dir(:desktop_setup), "desktop_runtime")
    app_sources = Path.join(project_root, "TemplateApp")

    File.mkdir_p!(app_sources)
    File.cp!(Path.join(template_dir, @config_name), Path.join(app_sources, @config_name))
    File.cp!(Path.join(template_dir, @header_name), Path.join(project_root, @header_name))

    File.cp!(
      Path.join(template_dir, @status_header_name),
      Path.join(project_root, @status_header_name)
    )

    :ok
  end

  def copy_android_files!(project_root) when is_binary(project_root) do
    template_dir = Path.join(:code.priv_dir(:desktop_setup), "desktop_runtime")
    cpp_dir = Path.join(project_root, "app/src/main/cpp")
    assets_dir = Path.join(project_root, "app/src/main/assets")

    File.mkdir_p!(cpp_dir)
    File.mkdir_p!(assets_dir)
    File.cp!(Path.join(template_dir, @config_name), Path.join(assets_dir, @config_name))
    File.cp!(Path.join(template_dir, @header_name), Path.join(cpp_dir, @header_name))

    File.cp!(
      Path.join(template_dir, @status_header_name),
      Path.join(cpp_dir, @status_header_name)
    )

    :ok
  end
end
