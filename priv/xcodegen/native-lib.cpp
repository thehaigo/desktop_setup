#ifndef native_lib_hpp
#define native_lib_hpp

#include <string>
#include <thread>
#include <unistd.h>
#include <dlfcn.h>
#include <fstream>
#include <limits.h>
#include <sstream>
#include <vector>
#include <algorithm>
#include <sys/stat.h>


#include <CoreFoundation/CoreFoundation.h>
#include "desktop_runtime_config.hpp"
#include "desktop_status_startup.hpp"
extern "C" {
CF_EXPORT void CFLog(int32_t level, CFStringRef format, ...);
}

static std::string log_file;
extern "C" {
extern void erl_start(int argc, char **argv);
}

void ensure_slash(std::string& str)
{
    if (!str.empty() && str[str.size()-1] != '/') {
        str.append("/");
    }
}

#define ERROR(x) { printf(x); return x; }
const char* startErlang(std::string root_dir, std::string log_dir, const char *app_version, const char *erts_version, desktop_runtime_config::Config runtime_config)
{
    std::string bin_dir = getenv("BINDIR");
    // keeping it static to keep the environment variable alive
    char *path = getenv("PATH");
    // keeping it static to keep the environment variable alive
    static std::string env_path = std::string("PATH=").append(path).append(":").append(bin_dir);

    chdir(root_dir.c_str());
    putenv((char *)env_path.c_str());

    std::string config_path = root_dir + "releases/" + app_version + "/sys";
    std::string boot_path = root_dir + "releases/" + app_version + "/start";
    std::string lib_path = root_dir + "lib";
    std::string home_dir;
    std::string update_dir = root_dir + "update";
    if (const char* h = getenv("HOME")) {
        home_dir = h;
    } else {
        home_dir = root_dir + "home";
    }

    const std::vector<std::string> base_args = {
            "test_main",
            "-sbwt",
            "none",
            // Reduced literal super carrier to 10mb because of spurious error message on 9th gen iPads
            // "erts_mmap: Failed to create super carrier of size 1024 MB"
            "-MIscs",
            "10",
            //"-Mea",
            //"min",
            "--",
            // "-init_debug",
            "-root",
            root_dir.c_str(),
            "-progname",
            "erl",
            "--",
            "-home",
            home_dir.c_str(), // Was without slash / at the end
            "--",
            "-kernel",
            "shell_history",
            "enabled",
            "--",
            // "-heart",
            // "-pa",
            // update_dir.c_str(),
            "-start_epmd",
            "false",
            //"-kernel",
            //"inet_dist_use_interface",
            //"{127,0,0,1}",
            "-elixir",
            "ansi_enabled",
            "true",
            "-noshell",
            "-s",
            "elixir",
            "start_cli",
            "-mode",
            "interactive",
            "-config",
            config_path.c_str(),
            "-boot",
            boot_path.c_str(),
            "-bindir",
            bin_dir.c_str(),
            "-boot_var",
            "RELEASE_LIB",
            lib_path.c_str(),
            "--",
            "--",
            "-extra",
            "--no-halt",
    };

    std::vector<std::string> launch_args = base_args;
#if defined(ELIXIRDESKTOP_DEV_STATUS_ENABLED)
    std::string status_root;
    std::string status_error;
    if (!desktop_status_startup::prepare_launch(home_dir, launch_args, status_root, status_error)) {
        return "runtime_config_error:native_status_args_invalid";
    }
    std::string iex_root;
    std::string iex_error;
    if (!desktop_status_startup::prepare_iex_launch(home_dir, launch_args, iex_root, iex_error)) {
        return "runtime_config_error:native_iex_args_invalid";
    }
    if (!status_root.empty() && !iex_root.empty()) {
        return "runtime_config_error:native_dev_bootstrap_conflict";
    }
    if (!desktop_status_startup::publish_status_root(status_root)) {
        return "runtime_config_error:native_status_environment_invalid";
    }
    if (!desktop_status_startup::publish_iex_root(iex_root)) {
        return "runtime_config_error:native_iex_environment_invalid";
    }
#endif

    std::vector<std::string> args;
    std::string argv_error;
    if (!desktop_runtime_config::build_argv(launch_args, runtime_config, args, argv_error)) {
        return "runtime_config_error:native_argv_invalid";
    }

    // erl_start accepts mutable char**; keep owned buffers alive through the call.
    desktop_runtime_config::MutableArgv argv(args);
    erl_start(argv.argc(), argv.data());
    return "ok";
}

static bool readRuntimeConfig(std::string& contents, std::string& error)
{
    CFURLRef resource_url = CFBundleCopyResourceURL(
            CFBundleGetMainBundle(), CFSTR("desktop_runtime"), CFSTR("conf"), NULL);
    if (!resource_url) {
        error = "missing bundled desktop_runtime.conf";
        return false;
    }

    char path[PATH_MAX];
    const bool path_ok = CFURLGetFileSystemRepresentation(resource_url, true,
                                                           reinterpret_cast<UInt8*>(path),
                                                           sizeof(path));
    CFRelease(resource_url);
    if (!path_ok) {
        error = "bundled runtime config path is unavailable";
        return false;
    }

    std::ifstream file(path, std::ios::binary);
    if (!file) {
        error = "bundled desktop_runtime.conf cannot be read";
        return false;
    }

    contents.resize(desktop_runtime_config::kMaxConfigBytes + 1);
    file.read(&contents[0], static_cast<std::streamsize>(contents.size()));
    const std::streamsize read_bytes = file.gcount();
    contents.resize(static_cast<std::size_t>(read_bytes));
    if (read_bytes > static_cast<std::streamsize>(desktop_runtime_config::kMaxConfigBytes)) {
        error = "runtime config exceeds 4096 bytes";
        return false;
    }
    return true;
}

extern "C" {
const char* start_erlang(const char* root, const char* home) {
    static std::string root_dir = root;
    static std::string log_dir = home;
    
    ensure_slash(root_dir);
    ensure_slash(log_dir);
    log_file = log_dir + "elixir.log";

    std::string boot_file = root_dir + "releases/start_erl.data";
    FILE *fp = fopen(boot_file.c_str(), "rb");
    if (!fp) ERROR("Could not locate start_erl.data");

    static char line_buffer[128];
    size_t read = fread(line_buffer, 1, sizeof(line_buffer) - 1, fp);
    fclose(fp);
    line_buffer[read] = 0;

    char* erts_version = strtok(line_buffer, " ");
    if (!erts_version) ERROR("Could not identify erts version in start_erl.data file");

    char* app_version = strtok(0, " ");
    if (!app_version) ERROR("Could not identify app version in start_erl.data file");

    std::string config_contents;
    std::string config_error;
    desktop_runtime_config::Config runtime_config;
    if (!readRuntimeConfig(config_contents, config_error)) {
        static std::string runtime_status;
        runtime_status = "runtime_config_error:" + config_error;
        return runtime_status.c_str();
    }
    if (!desktop_runtime_config::parse(config_contents, runtime_config, config_error)) {
        static std::string runtime_status;
        runtime_status = "runtime_config_error:" + config_error;
        return runtime_status.c_str();
    }

    static std::string runtime_status;
    const std::vector<std::string> config_keys = runtime_config.keys();
    runtime_status = "runtime_config_loaded:";
    if (config_keys.empty()) {
        runtime_status += "defaults";
    } else {
        for (std::size_t i = 0; i < config_keys.size(); ++i) {
            if (i > 0) runtime_status += ",";
            runtime_status += config_keys[i];
        }
    }

    std::thread erlang([=]{
        return startErlang(root_dir, log_dir, app_version, erts_version, runtime_config);
    });
    erlang.detach();
    return runtime_status.c_str();
}
}


#endif /* native_lib_hpp */
