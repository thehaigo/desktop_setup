#include "../../priv/desktop_runtime/desktop_runtime_config.hpp"

#include <cassert>
#include <fstream>
#include <iterator>
#include <string>
#include <vector>

using desktop_runtime_config::Config;
using desktop_runtime_config::MutableArgv;
using desktop_runtime_config::build_argv;
using desktop_runtime_config::parse;

static const std::vector<std::string> kLegacyArgv = {
    "test_main", "-sbwt", "none", "-MIscs", "10", "--", "-root", "/app",
    "-progname", "erl", "--", "-home", "/home", "--", "-kernel",
    "shell_history", "enabled", "--", "-start_epmd", "false", "-elixir",
    "ansi_enabled", "true", "-noshell", "-s", "elixir", "start_cli",
    "-mode", "interactive", "-config", "/app/releases/1/sys", "-boot",
    "/app/releases/1/start", "-bindir", "/app/bin", "-boot_var",
    "RELEASE_LIB", "/app/lib", "--", "--", "-extra", "--no-halt"
};

static const std::vector<std::string> kAndroidLegacyArgv = {
    "test_main", "-sbwt", "none", "-MIscs", "10", "--", "-root", "/app",
    "-progname", "erl", "--", "-home", "/home", "--", "-kernel",
    "shell_history", "enabled", "--", "-pa", "/app/update", "-start_epmd",
    "false", "-elixir", "ansi_enabled", "true", "-noshell", "-s", "elixir",
    "start_cli", "-mode", "interactive", "-config", "/app/releases/1/sys",
    "-boot", "/app/releases/1/start", "-bindir", "/app/bin", "-boot_var",
    "RELEASE_LIB", "/app/lib", "--", "--", "-extra", "--no-halt"
};

static bool rejects(const std::string& source) {
    Config config;
    std::string error;
    return !parse(source, config, error) && !error.empty();
}

int main(int argc, char** argv) {
    Config config;
    std::string error;
    std::vector<std::string> result;

    std::string template_contents = "format=1\n";
    if (argc == 2) {
        std::ifstream template_file(argv[1], std::ios::binary);
        assert(template_file.good());
        template_contents.assign(std::istreambuf_iterator<char>(template_file),
                                 std::istreambuf_iterator<char>());
    }
    assert(parse(template_contents, config, error));
    assert(config.keys().empty());
    assert(config.argv().empty());
    assert(build_argv(kLegacyArgv, config, result, error));
    assert(result == kLegacyArgv);
    assert(build_argv(kAndroidLegacyArgv, config, result, error));
    assert(result == kAndroidLegacyArgv);

    assert(parse("format=1\n", config, error));
    assert(build_argv(kLegacyArgv, config, result, error));
    assert(result == kLegacyArgv);
    assert(build_argv(kAndroidLegacyArgv, config, result, error));
    assert(result == kAndroidLegacyArgv);

    const std::string variant =
        "format=1\n"
        "normal_schedulers=2\n"
        "dirty_cpu_schedulers=1\n"
        "normal_busywait=none\n"
        "dirty_cpu_busywait=short\n";
    assert(parse(variant, config, error));
    assert((config.keys() == std::vector<std::string>{
        "normal_schedulers", "dirty_cpu_schedulers", "normal_busywait",
        "dirty_cpu_busywait"
    }));
    assert(build_argv(kLegacyArgv, config, result, error));
    const std::vector<std::string> expected_prefix = {
        "test_main", "-sbwt", "none", "-MIscs", "10", "-S", "2:2",
        "-SDcpu", "1:1", "-sbwt", "none", "-sbwtdcpu", "short", "--"
    };
    assert(result.size() == kLegacyArgv.size() + 8);
    assert(std::vector<std::string>(result.begin(), result.begin() + expected_prefix.size()) ==
           expected_prefix);
    assert(std::vector<std::string>(result.begin() + expected_prefix.size(), result.end()) ==
           std::vector<std::string>(kLegacyArgv.begin() + 6, kLegacyArgv.end()));

    MutableArgv native_argv(result);
    assert(native_argv.argc() == static_cast<int>(result.size()));
    for (std::size_t i = 0; i < result.size(); ++i) {
        assert(std::string(native_argv.data()[i]) == result[i]);
    }
    native_argv.data()[0][0] = 'T';
    assert(std::string(native_argv.data()[0]) == "Test_main");
    assert(result[0] == "test_main");

    assert(rejects("normal_schedulers=2\n"));
    assert(rejects("format=2\n"));
    assert(rejects("format=1\nnormal_schedulers=0\n"));
    assert(rejects("format=1\nnormal_schedulers=17\n"));
    assert(rejects("format=1\nnormal_schedulers=02\n"));
    assert(rejects("format=1\ndirty_cpu_schedulers=3\nnormal_schedulers=2\n"));
    assert(rejects("format=1\nnormal_busywait=invalid\n"));
    assert(rejects("format=1\nnormal_schedulers=2\nnormal_schedulers=3\n"));
    assert(rejects("format=1\neval=os:cmd\n"));
    assert(rejects("format=1\nnode=example@host\n"));
    assert(rejects("format=1\ncookie=secret\n"));
    assert(rejects("format=1\nboot_path=/tmp/boot\n"));
    assert(rejects("format=1\nnormal_schedulers=2=3\n"));
    assert(rejects(std::string("format=1\n") + std::string(257, 'x') + "=y\n"));
    assert(rejects(std::string("format=1\n") + std::string(4096, '#')));

    Config untouched;
    assert(parse("format=1\n", untouched, error));
    assert(!build_argv(std::vector<std::string>{"no-separator"}, config, result, error));
    assert(result.empty());

    return 0;
}
