// pplus7: computation of W_p(P*) for the Alon-Tarsi conjecture at n = p + 7 (Theorem 3.13, Appendix A).
//   pplus7 [--quiet|--live] COMMAND [ARGS...]
//   pplus7 help [COMMAND]
// COMMAND is one of pplus7-point, pplus7-grid, pplus7-run, pplus7-repair, pplus7-prove, pplus7-contract (the
// prefix "pplus7-" may be left out). Global options, anywhere on the command line: --quiet (no progress lines
// on stderr), --live (progress lines also when stderr is not a terminal). Results go to stdout, progress to
// stderr.
#include "args.h"

#include <cstdio>
#include <exception>

namespace {

const Option THREADS = {"threads", "1", "number of threads"};

const std::vector<CommandSpec> &allCommands() {
    static const std::vector<CommandSpec> commands = {
        {"pplus7-point",
         "point evaluator of Theorem A.4 modulo a prime: C_0..C_7 of the point formula (A.3) at "
         "(z, r0, r1, r2, r3)",
         {{"z", "", "z (integer, reduced mod p)"},
          {"r0", "", "radius of the pair block {0,1}"},
          {"r1", "", "radius of {2,3}"},
          {"r2", "", "radius of {4,5}"},
          {"r3", "", "radius of {6,7}"}},
         {{"prime", "113", "the prime p, 7 < p < 2^62"},
          {"no-weyl", nullptr, "traces without the Weyl reduction (all rows of K^2, K^3; for checks)"},
          {"lanes", "",
           "L = 1, 2, 4, 8 or 16 primes in one pass (P and the next primes below it), each lane compared "
           "with "
           "the single-prime evaluator"},
          {"reps", "1", "with --lanes: repetitions of the lane pass for the timing"},
          {"check", "",
           "instead of one point: every line \"tag z r0 r1 r2 r3 | c0 ... c7\" of FILE, compared with the "
           "stored values"}},
         cmdPplus7Point},
        {"pplus7-grid",
         "grid of the family run n = p + 7 for several target primes: integer z-values and radii regular "
         "modulo "
         "every prime",
         {},
         {{"primes", "", "target primes, comma-separated"},
          {"out", "", "grid file (lines \"z fit r_0 ... r_(nodes-1)\")"},
          {"nfit", "78", "z-values for the interpolation (z-degree 77, Proposition 3.10(c))"},
          {"nhold", "2", "withheld z-values (checks)"},
          {"nodes", "18", "radial nodes per z (individual lambda-degree 17)"},
          {"total", "38", "bound of the key sum (total lambda-degree 38)"}},
         cmdPplus7Grid},
        {"pplus7-run",
         "family run: marked values C_0..C_7 at every grid point modulo the target primes, several primes "
         "per "
         "lane (products below 2^62), one value file per prime",
         {{"grid", nullptr, "grid file of pplus7-grid"}},
         {{"primes", "", "target primes, comma-separated (grouped into lane moduli in this order)"},
          {"out", "", "prefix of the value files PREFIX-pP.txt"},
          {"total", "38", "bound of the key sum"},
          {"limit", "0", "only the first N points (local checks; 0: all)"},
          THREADS},
         cmdPplus7Run},
        {"pplus7-repair",
         "family run: replace the grid radii divisible by P (T = r_1 r_2 r_3 r_4 must be a unit for the odd "
         "sectors) and evaluate the keys that use them again modulo P",
         {{"grid", nullptr, "grid file"}, {"values", nullptr, "marked values modulo P"}},
         {{"prime", "", "the prime P"},
          {"out", "", "prefix of PREFIX-grid.txt and PREFIX-values.txt"},
          {"total", "38", "bound of the key sum"},
          THREADS},
         cmdPplus7Repair},
        {"pplus7-prove",
         "family run, last step: reconstruction of R_d^sym modulo p from the marked values, the functional "
         "W_p(P*) (Theorem 3.13) with the controls S_0..S_8, and the verdict for n = p + 7",
         {{"grid", nullptr, "grid file"},
          {"values", nullptr, "marked values modulo p (lines \"z<z>_<x>_<a>_<b>_<c> C_0 ... C_7\")"}},
         {{"prime", "", "the prime p (7 < p < 2^21)"},
          {"total", "38", "bound of the key sum"},
          {"sectors", "01234567", "sectors to reconstruct and contract"},
          {"write-blocks", "", "write the elementary blocks to PREFIX-sectorD.txt"},
          THREADS},
         cmdPplus7Prove},
        {"pplus7-contract",
         "from stored elementary blocks: the contraction W_p(P*), rho_d, the controls S_0..S_8 and the "
         "verdict, "
         "without point values",
         {{"blocks", nullptr,
           "comma-separated files of blocks \"d q g1 g2 g3 g4 coef\" (together all eight sectors)"}},
         {{"prime", "", "the prime p (7 < p < 2^21)"}, THREADS},
         cmdPplus7Contract},
    };
    return commands;
}

const CommandSpec *findCommand(const std::string &name) {
    for (auto &c : allCommands())
        if (name == c.name || "pplus7-" + name == c.name)
            return &c;
    return nullptr;
}

void printOverview(FILE *out) {
    fprintf(out, "usage: pplus7 [--quiet|--live] COMMAND [ARGS...]\n"
                 "       pplus7 help [COMMAND]\n\ncommands:\n");
    for (auto &c : allCommands())
        fprintf(out, "  %-14s %s\n", c.name, c.summary);
}

}  // namespace

int main(int argc, char **argv) {
    std::vector<std::string> words;
    for (int i = 1; i < argc; i++) {
        const std::string a = argv[i];
        if (a == "--quiet")
            setProgressLive(false);
        else if (a == "--live")
            setProgressLive(true);
        else
            words.push_back(a);
    }
    if (words.empty() || words[0] == "help" || words[0] == "--help" || words[0] == "-h") {
        if (words.size() >= 2) {
            const CommandSpec *spec = findCommand(words[1]);
            if (!spec) {
                fprintf(stderr, "unknown command %s\n", words[1].c_str());
                return 1;
            }
            printHelp(*spec, stdout);
            return 0;
        }
        printOverview(words.empty() ? stderr : stdout);
        return words.empty() ? 1 : 0;
    }
    const CommandSpec *spec = findCommand(words[0]);
    if (!spec) {
        fprintf(stderr, "unknown command %s\n\n", words[0].c_str());
        printOverview(stderr);
        return 1;
    }
    try {
        const Args args = parseArgs(*spec, std::vector<std::string>(words.begin() + 1, words.end()));
        const int rc = spec->run(args);
        fflush(stdout);
        return rc;
    } catch (UsageError &e) {
        fprintf(stderr, "%s\n", e.what());
        return 1;
    } catch (std::exception &e) {
        fflush(stdout);
        fprintf(stderr, "Error: %s\n", e.what());
        return 1;
    }
}
