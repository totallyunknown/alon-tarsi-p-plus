#pragma once
// Declarative command arguments. A command declares positional parameters (required, or optional with a
// default) and options (flags --name, or --name VALUE / --name=VALUE with a default); parseArgs checks the
// command line against the declaration; printHelp shows it.
#include "util.h"

#include <cstdio>
#include <map>
#include <set>
#include <string>
#include <vector>

struct Param {
    const char *name;
    const char *def;  // nullptr: required
    const char *help;
};
struct Option {
    const char *name;  // without the leading --
    const char *def;   // nullptr: a flag without value
    const char *help;
};

class Args {
  public:
    std::string command;
    const std::string &str(const std::string &name) const;
    bool flag(const std::string &name) const { return flags_.count(name) > 0; }
    // true if the parameter or option was given on the command line (not only its default)
    bool given(const std::string &name) const { return given_.count(name) > 0; }

  private:
    friend Args parseArgs(const struct CommandSpec &spec, const std::vector<std::string> &words);
    std::map<std::string, std::string> values_;
    std::set<std::string> flags_, given_;
};

struct CommandSpec {
    const char *name;
    const char *summary;
    std::vector<Param> params;
    std::vector<Option> options;
    int (*run)(const Args &args);
};

// words: the arguments after the command name
Args parseArgs(const CommandSpec &spec, const std::vector<std::string> &words);
std::string usageLine(const CommandSpec &spec);
void printHelp(const CommandSpec &spec, FILE *out);

// the commands (cmd_point.cpp, cmd_family.cpp)
int cmdPplus7Point(const Args &args);
int cmdPplus7Grid(const Args &args);
int cmdPplus7Run(const Args &args);
int cmdPplus7Repair(const Args &args);
int cmdPplus7Prove(const Args &args);
int cmdPplus7Contract(const Args &args);
