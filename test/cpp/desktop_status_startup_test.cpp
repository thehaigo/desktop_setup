#include "../../priv/desktop_runtime/desktop_status_startup.hpp"

#include <iostream>
#include <string>
#include <vector>

int main(int argc, char** argv) {
    if (argc < 2 || argc > 3) {
        return 2;
    }

    const std::string home(argv[1]);
    std::vector<std::string> args{"fixture", "-start_epmd", "false"};
    if (argc == 3 && std::string(argv[2]) == "without-anchor") {
        args = std::vector<std::string>{"fixture", "-noshell"};
    }

    std::string status_root;
    std::string error;
    if (!desktop_status_startup::prepare_launch(home, args, status_root, error)) {
        return 3;
    }
    if (!desktop_status_startup::publish_status_root(status_root)) {
        return 4;
    }

    const char* environment = std::getenv("ELIXIRDESKTOP_DEV_STATUS_ROOT");
    std::cout << "ROOT=" << status_root << "\n";
    std::cout << "ENV=" << (environment == NULL ? "" : environment) << "\n";
    for (std::vector<std::string>::const_iterator it = args.begin(); it != args.end(); ++it) {
        std::cout << "ARG=" << *it << "\n";
    }
    return 0;
}
