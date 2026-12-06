// Parser of declared command arguments and the generated help (args.h).
#include "args.h"

const std::string &Args::str(const std::string &name) const {
    auto it = values_.find(name);
    if (it == values_.end())
        throw std::logic_error("argument not declared: " + name);
    return it->second;
}

std::string usageLine(const CommandSpec &spec) {
    std::string s = spec.name;
    for (auto &p : spec.params)
        s += p.def ? std::string(" [") + p.name + "]" : std::string(" ") + p.name;
    for (auto &o : spec.options)
        s += o.def ? std::string(" [--") + o.name + " " + o.def + "]" : std::string(" [--") + o.name + "]";
    return s;
}

void printHelp(const CommandSpec &spec, FILE *out) {
    fprintf(out, "%s\n  %s\n", usageLine(spec).c_str(), spec.summary);
    for (auto &p : spec.params)
        fprintf(out, "    %-14s %s%s\n", p.name, p.help,
                p.def ? (std::string(" (default ") + p.def + ")").c_str() : "");
    for (auto &o : spec.options)
        fprintf(out, "    --%-12s %s%s\n", o.name, o.help,
                o.def ? (std::string(" (default ") + o.def + ")").c_str() : "");
}

Args parseArgs(const CommandSpec &spec, const std::vector<std::string> &words) {
    Args a;
    a.command = spec.name;
    for (auto &p : spec.params)
        if (p.def)
            a.values_[p.name] = p.def;
    for (auto &o : spec.options)
        if (o.def)
            a.values_[o.name] = o.def;
    size_t pos = 0;
    for (size_t i = 0; i < words.size(); i++) {
        const std::string &w = words[i];
        if (w.size() > 2 && w.compare(0, 2, "--") == 0) {
            std::string name = w.substr(2), value;
            const size_t eq = name.find('=');
            if (eq != std::string::npos) {
                value = name.substr(eq + 1);
                name = name.substr(0, eq);
            }
            const Option *opt = nullptr;
            for (auto &o : spec.options)
                if (name == o.name)
                    opt = &o;
            if (!opt)
                throw UsageError(std::string(spec.name) + ": unknown option --" + name +
                                 "\nusage: " + usageLine(spec));
            if (opt->def) {
                if (eq == std::string::npos) {
                    if (i + 1 >= words.size())
                        throw UsageError(std::string(spec.name) + ": --" + name + " needs a value");
                    value = words[++i];
                }
                a.values_[name] = value;
            } else
                a.flags_.insert(name);
            a.given_.insert(name);
            continue;
        }
        if (pos >= spec.params.size())
            throw UsageError(std::string(spec.name) + ": too many arguments ('" + w +
                             "')\nusage: " + usageLine(spec));
        a.values_[spec.params[pos].name] = w;
        a.given_.insert(spec.params[pos].name);
        pos++;
    }
    for (size_t k = pos; k < spec.params.size(); k++)
        if (!spec.params[k].def)
            throw UsageError(std::string(spec.name) + ": missing " + spec.params[k].name +
                             "\nusage: " + usageLine(spec));
    return a;
}
