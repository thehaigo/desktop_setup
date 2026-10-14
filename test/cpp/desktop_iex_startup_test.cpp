#include "../../priv/desktop_runtime/desktop_status_startup.hpp"

#include <iostream>
#include <string>
#include <vector>

int main(int argc, char** argv) {
    if (argc != 2) {
        return 2;
    }

    const std::string home(argv[1]);
    std::vector<std::string> args{"fixture", "-start_epmd", "false"};
    std::string iex_root;
    std::string error;
    if (!desktop_status_startup::prepare_iex_launch(home, args, iex_root, error)) {
        return 3;
    }
    if (!desktop_status_startup::publish_iex_root(iex_root)) {
        return 4;
    }

    const char* environment = std::getenv("ELIXIRDESKTOP_DEV_IEX_ROOT");
    std::cout << "ROOT=" << iex_root << "\n";
    std::cout << "ENV=" << (environment == NULL ? "" : environment) << "\n";
    for (std::vector<std::string>::const_iterator it = args.begin(); it != args.end(); ++it) {
        std::cout << "ARG=" << *it << "\n";
    }
    return 0;
}
