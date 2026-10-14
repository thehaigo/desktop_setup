#ifndef DESKTOP_STATUS_STARTUP_HPP
#define DESKTOP_STATUS_STARTUP_HPP

#include <algorithm>
#include <cstdlib>
#include <string>
#include <sys/stat.h>
#include <vector>

namespace desktop_status_startup {

inline std::string status_root_for_home(const std::string &home) {
  std::string normalized = home;
  while (normalized.size() > 1 && normalized[normalized.size() - 1] == '/') {
    normalized.erase(normalized.size() - 1);
  }
  if (normalized.empty()) {
    return std::string();
  }
  if (normalized == "/") {
    return normalized + "desktop_dev/status";
  }
  return normalized + "/desktop_dev/status";
}

inline std::string iex_root_for_home(const std::string &home) {
  std::string normalized = home;
  while (normalized.size() > 1 && normalized[normalized.size() - 1] == '/') {
    normalized.erase(normalized.size() - 1);
  }
  if (normalized.empty()) {
    return std::string();
  }
  if (normalized == "/") {
    return normalized + "desktop_dev/iex";
  }
  return normalized + "/desktop_dev/iex";
}

inline std::string normalized_home(const std::string &home) {
  std::string normalized = home;
  while (normalized.size() > 1 && normalized[normalized.size() - 1] == '/') {
    normalized.erase(normalized.size() - 1);
  }
  return normalized;
}

inline bool regular_file(const std::string &path) {
  struct stat info;
  return lstat(path.c_str(), &info) == 0 && S_ISREG(info.st_mode);
}

inline bool directory(const std::string &path) {
  struct stat info;
  return lstat(path.c_str(), &info) == 0 && S_ISDIR(info.st_mode);
}

inline bool has_private_status_layout(const std::string &home,
                                      const std::string &status_root) {
  const std::string desktop_dev =
      status_root.substr(0, status_root.find_last_of('/'));
  return directory(home) && directory(desktop_dev) && directory(status_root) &&
         directory(status_root + "/ebin") &&
         regular_file(status_root + "/manifest.json") &&
         regular_file(status_root + "/bootstrap.json");
}

inline bool has_private_iex_layout(const std::string &home,
                                   const std::string &iex_root) {
  const std::string desktop_dev =
      iex_root.substr(0, iex_root.find_last_of('/'));
  return directory(home) && directory(desktop_dev) && directory(iex_root) &&
         directory(iex_root + "/ebin") &&
         regular_file(iex_root + "/manifest.json") &&
         regular_file(iex_root + "/bootstrap.json");
}

inline bool publish_status_root(const std::string &status_root) {
  return status_root.empty() ||
         setenv("ELIXIRDESKTOP_DEV_STATUS_ROOT", status_root.c_str(), 1) == 0;
}

inline bool publish_iex_root(const std::string &iex_root) {
  return iex_root.empty() ||
         setenv("ELIXIRDESKTOP_DEV_IEX_ROOT", iex_root.c_str(), 1) == 0;
}

inline bool prepare_launch(const std::string &home,
                           std::vector<std::string> &launch_args,
                           std::string &status_root, std::string &error) {
  const std::string app_home = normalized_home(home);
  status_root = status_root_for_home(app_home);
  error.clear();

  if (status_root.empty()) {
    return true;
  }

  const std::string ebin = status_root + "/ebin";
  if (!has_private_status_layout(app_home, status_root)) {
    status_root.clear();
    return true;
  }

  const std::vector<std::string>::iterator insertion =
      std::find(launch_args.begin(), launch_args.end(), "-start_epmd");
  if (insertion == launch_args.end()) {
    status_root.clear();
    error = "status_args_anchor_missing";
    return false;
  }

  launch_args.insert(insertion,
                     {"-pa", ebin, "-s",
                      "Elixir.DesktopSetup.Devex.StatusTargetRuntime", "run"});
  return true;
}

inline bool prepare_iex_launch(const std::string &home,
                               std::vector<std::string> &launch_args,
                               std::string &iex_root, std::string &error) {
  const std::string app_home = normalized_home(home);
  iex_root = iex_root_for_home(app_home);
  error.clear();

  if (iex_root.empty()) {
    return true;
  }

  const std::string ebin = iex_root + "/ebin";
  if (!has_private_iex_layout(app_home, iex_root)) {
    iex_root.clear();
    return true;
  }

  const std::vector<std::string>::iterator insertion =
      std::find(launch_args.begin(), launch_args.end(), "-start_epmd");
  if (insertion == launch_args.end()) {
    iex_root.clear();
    error = "iex_args_anchor_missing";
    return false;
  }

  launch_args.insert(insertion,
                     {"-pa", ebin, "-s",
                      "Elixir.DesktopSetup.Devex.IexTargetRuntime", "run"});
  return true;
}

} // namespace desktop_status_startup

#endif // DESKTOP_STATUS_STARTUP_HPP
