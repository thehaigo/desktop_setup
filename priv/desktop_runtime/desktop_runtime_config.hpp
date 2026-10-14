#ifndef DESKTOP_RUNTIME_CONFIG_HPP
#define DESKTOP_RUNTIME_CONFIG_HPP

#include <algorithm>
#include <cctype>
#include <sstream>
#include <string>
#include <vector>

namespace desktop_runtime_config {

static const std::size_t kMaxConfigBytes = 4096;
static const std::size_t kMaxLineBytes = 256;
static const int kMaxSchedulers = 16;

struct Config {
    bool has_normal_schedulers;
    int normal_schedulers;
    bool has_dirty_cpu_schedulers;
    int dirty_cpu_schedulers;
    bool has_normal_busywait;
    std::string normal_busywait;
    bool has_dirty_cpu_busywait;
    std::string dirty_cpu_busywait;

    Config()
        : has_normal_schedulers(false), normal_schedulers(0),
          has_dirty_cpu_schedulers(false), dirty_cpu_schedulers(0),
          has_normal_busywait(false), has_dirty_cpu_busywait(false) {}

    std::vector<std::string> keys() const {
        std::vector<std::string> result;
        if (has_normal_schedulers) result.push_back("normal_schedulers");
        if (has_dirty_cpu_schedulers) result.push_back("dirty_cpu_schedulers");
        if (has_normal_busywait) result.push_back("normal_busywait");
        if (has_dirty_cpu_busywait) result.push_back("dirty_cpu_busywait");
        return result;
    }

    std::vector<std::string> argv() const {
        std::vector<std::string> result;
        if (has_normal_schedulers) {
            // erl_start receives beam.smp's internal argv form, not erl wrapper
            // syntax. OTP's startup parser expects emulator flags with a '-'.
            result.push_back("-S");
            result.push_back(std::to_string(normal_schedulers) + ":" +
                             std::to_string(normal_schedulers));
        }
        if (has_dirty_cpu_schedulers) {
            result.push_back("-SDcpu");
            result.push_back(std::to_string(dirty_cpu_schedulers) + ":" +
                             std::to_string(dirty_cpu_schedulers));
        }
        if (has_normal_busywait) {
            result.push_back("-sbwt");
            result.push_back(normal_busywait);
        }
        if (has_dirty_cpu_busywait) {
            result.push_back("-sbwtdcpu");
            result.push_back(dirty_cpu_busywait);
        }
        return result;
    }
};

inline std::string trim(const std::string& value) {
    std::size_t first = 0;
    while (first < value.size() && std::isspace(static_cast<unsigned char>(value[first]))) {
        ++first;
    }
    std::size_t last = value.size();
    while (last > first && std::isspace(static_cast<unsigned char>(value[last - 1]))) {
        --last;
    }
    return value.substr(first, last - first);
}

inline bool parse_scheduler_count(const std::string& value, int& result) {
    if (value.empty()) return false;
    if (value.size() > 1 && value[0] == '0') return false;
    for (std::size_t i = 0; i < value.size(); ++i) {
        if (value[i] < '0' || value[i] > '9') return false;
    }
    if (value.size() > 2) return false;
    const int number = (value[0] - '0') * (value.size() == 2 ? 10 : 1) +
                       (value.size() == 2 ? value[1] - '0' : 0);
    if (number < 1 || number > kMaxSchedulers) return false;
    result = number;
    return true;
}

inline bool allowed_busywait(const std::string& value) {
    static const char* choices[] = {
        "none", "very_short", "short", "medium", "long", "very_long"
    };
    for (std::size_t i = 0; i < sizeof(choices) / sizeof(choices[0]); ++i) {
        if (value == choices[i]) return true;
    }
    return false;
}

inline std::string line_error(const char* message, std::size_t line) {
    return std::string(message) + " at line " + std::to_string(line);
}

inline bool parse(const std::string& contents, Config& output, std::string& error) {
    output = Config();
    error.clear();
    if (contents.size() > kMaxConfigBytes) {
        error = "config exceeds 4096 bytes";
        return false;
    }

    Config candidate;
    bool has_version = false;
    std::vector<std::string> seen;
    std::istringstream input(contents);
    std::string raw_line;
    std::size_t line_number = 0;

    while (std::getline(input, raw_line)) {
        ++line_number;
        if (raw_line.size() > kMaxLineBytes) {
            error = line_error("line exceeds 256 bytes", line_number);
            return false;
        }
        const std::string line = trim(raw_line);
        if (line.empty() || line[0] == '#') continue;

        const std::size_t separator = line.find('=');
        if (separator == std::string::npos || line.find('=', separator + 1) != std::string::npos) {
            error = line_error("expected one key=value pair", line_number);
            return false;
        }

        const std::string key = trim(line.substr(0, separator));
        const std::string value = trim(line.substr(separator + 1));
        if (key.empty() || value.empty()) {
            error = line_error("key and value must be non-empty", line_number);
            return false;
        }
        if (std::find(seen.begin(), seen.end(), key) != seen.end()) {
            error = line_error("duplicate key", line_number);
            return false;
        }
        seen.push_back(key);

        if (key == "format") {
            if (value != "1") {
                error = line_error("unsupported runtime config format", line_number);
                return false;
            }
            has_version = true;
        } else if (key == "normal_schedulers") {
            if (!parse_scheduler_count(value, candidate.normal_schedulers)) {
                error = line_error("normal_schedulers must be an integer from 1 to 16", line_number);
                return false;
            }
            candidate.has_normal_schedulers = true;
        } else if (key == "dirty_cpu_schedulers") {
            if (!parse_scheduler_count(value, candidate.dirty_cpu_schedulers)) {
                error = line_error("dirty_cpu_schedulers must be an integer from 1 to 16", line_number);
                return false;
            }
            candidate.has_dirty_cpu_schedulers = true;
        } else if (key == "normal_busywait") {
            if (!allowed_busywait(value)) {
                error = line_error("unsupported normal_busywait value", line_number);
                return false;
            }
            candidate.has_normal_busywait = true;
            candidate.normal_busywait = value;
        } else if (key == "dirty_cpu_busywait") {
            if (!allowed_busywait(value)) {
                error = line_error("unsupported dirty_cpu_busywait value", line_number);
                return false;
            }
            candidate.has_dirty_cpu_busywait = true;
            candidate.dirty_cpu_busywait = value;
        } else {
            error = line_error("unknown runtime config key", line_number);
            return false;
        }
    }

    if (!has_version) {
        error = "missing format=1";
        return false;
    }
    if (candidate.has_normal_schedulers && candidate.has_dirty_cpu_schedulers &&
        candidate.dirty_cpu_schedulers > candidate.normal_schedulers) {
        error = "dirty_cpu_schedulers cannot exceed normal_schedulers";
        return false;
    }

    output = candidate;
    return true;
}

inline bool build_argv(const std::vector<std::string>& existing,
                       const Config& config,
                       std::vector<std::string>& result,
                       std::string& error) {
    result = existing;
    error.clear();
    const std::vector<std::string> extras = config.argv();
    if (extras.empty()) return true;

    std::vector<std::string>::iterator separator =
        std::find(result.begin(), result.end(), "--");
    if (separator == result.end()) {
        error = "native Erlang argv is missing its existing -- separator";
        result.clear();
        return false;
    }
    result.insert(separator, extras.begin(), extras.end());
    return true;
}

class MutableArgv {
public:
    explicit MutableArgv(const std::vector<std::string>& arguments) {
        storage_.reserve(arguments.size());
        for (std::size_t i = 0; i < arguments.size(); ++i) {
            storage_.push_back(std::vector<char>(arguments[i].begin(), arguments[i].end()));
            storage_.back().push_back('\0');
        }

        pointers_.reserve(storage_.size());
        for (std::size_t i = 0; i < storage_.size(); ++i) {
            pointers_.push_back(&storage_[i][0]);
        }
    }

    int argc() const {
        return static_cast<int>(pointers_.size());
    }

    char** data() {
        return pointers_.data();
    }

private:
    std::vector<std::vector<char> > storage_;
    std::vector<char*> pointers_;
};

}  // namespace desktop_runtime_config

#endif  // DESKTOP_RUNTIME_CONFIG_HPP
