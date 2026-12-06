// The family run n = p + 7 (family.h, Section 3 and Appendix A.4):
// - pplus7-grid: grid of marked points regular modulo every target prime;
// - pplus7-run: marked values at every grid point, several primes per lane;
// - pplus7-repair: radii divisible by a prime replaced, their keys evaluated again;
// - pplus7-prove: reconstruction, contraction, W_p(P*), controls and verdict for n = p + 7;
// - pplus7-contract: contraction, W_p(P*), controls and verdict from stored elementary blocks.
#include "args.h"
#include "family.h"
#include "lanekernel.h"

#include <array>
#include <atomic>
#include <cstring>
#include <cstdio>
#include <map>
#include <memory>
#include <sstream>
#include <thread>

namespace {

std::vector<uint32_t> parsePrimes(const std::string &s) {
    std::vector<uint32_t> out;
    std::stringstream ss(s);
    std::string tok;
    while (std::getline(ss, tok, ','))
        if (!tok.empty())
            out.push_back((uint32_t)std::stoul(tok));
    if (out.empty())
        throw UsageError("pplus7: --primes needs a comma-separated list of primes");
    return out;
}

long long modp(long long x, long long p) {
    x %= p;
    return x < 0 ? x + p : x;
}
long long invp(long long a, long long p) {
    long long r0 = p, r1 = modp(a, p), s0 = 0, s1 = 1;
    while (r1) {
        const long long q = r0 / r1;
        long long t = r0 - q * r1;
        r0 = r1, r1 = t;
        t = s0 - q * s1;
        s0 = s1, s1 = t;
    }
    return modp(s0, p);
}

}  // namespace

int cmdPplus7Grid(const Args &args) {
    const std::vector<uint32_t> primes = parsePrimes(args.str("primes"));
    const int nfit = std::stoi(args.str("nfit")), nhold = std::stoi(args.str("nhold"));
    const int nodes = std::stoi(args.str("nodes")), total = std::stoi(args.str("total"));
    const pplus7::FamilyGrid G = pplus7::makeFamilyGrid(primes, nfit, nhold, nodes, total);
    pplus7::writeFamilyGrid(args.str("out"), G);
    const size_t keys = pplus7::familyKeys(nodes, total).size();
    printf("pplus7-grid: %zu primes, %zu z-values (%d fit, %d withheld), %d radial nodes, %zu keys per z, "
           "%zu points "
           "-> %s\n",
           primes.size(), G.z.size(), nfit, nhold, nodes, keys, keys * G.z.size(), args.str("out").c_str());
    return 0;
}

namespace {
int verdict(long long p, const long long W[8], const long long S[8][9], bool ok);
}

int cmdPplus7Prove(const Args &args) {
    const long long p = std::stoll(args.str("prime"));
    const int total = std::stoi(args.str("total")), threads = std::stoi(args.str("threads"));
    const std::string sectors = args.str("sectors");
    const pplus7::FamilyGrid G = pplus7::readFamilyGrid(args.str("grid"));
    const pplus7::FamilyValues V((uint32_t)p, G, args.str("values"));
    printf("pplus7-prove p = %lld (n = %lld): grid %zu z-values x %d nodes; read %ld values, %ld bad lines\n",
           p, p + 7, G.z.size(), G.nodes(), V.read, V.bad);
    long long W[8] = {0}, S[8][9] = {{0}};
    bool present[8] = {false}, ok = V.bad == 0;
    for (char sc : sectors) {
        const int d = sc - '0';
        const pplus7::SectorReconstruction R = pplus7::reconstructSector((uint32_t)p, G, V, d, total);
        printf("sector %d: missing %ld symmetric %d holdouts %d terms %ld zdeg %d zord %d ind %d tot %d "
               "min_e4 %d, "
               "%zu elementary blocks\n",
               d, R.missing, (int)R.symmetric, (int)R.holdouts, R.terms, R.zdeg, R.zord, R.ind, R.tot,
               R.minExp, R.blocks.size());
        ok &= R.missing == 0 && R.symmetric && R.holdouts;
        if (args.given("write-blocks")) {
            const std::string nm = args.str("write-blocks") + "-sector" + sc + ".txt";
            FILE *g = fopen(nm.c_str(), "w");
            for (auto &b : R.blocks)
                fprintf(g, "%d %d %d %d %d %d %u\n", b.d, b.q, b.g[0], b.g[1], b.g[2], b.g[3], b.coef);
            fclose(g);
        }
        const pplus7::SectorContraction C = pplus7::contractSector((uint32_t)p, R.blocks, threads);
        printf("sector %d: blocks %ld tables %ld gamma_groups %ld valuation_failures %d W_positive %u "
               "S_N(0..8)",
               d, C.blocks, C.tables, C.groups, C.divisibilityFailures, C.wPositive);
        for (int N = 0; N <= 8; N++)
            printf(" %u", C.S[N]);
        printf("\n");
        fflush(stdout);
        ok &= C.divisibilityFailures == 0;
        present[d] = true;
        W[d] = C.wPositive;
        for (int N = 0; N <= 8; N++)
            S[d][N] = C.S[N];
    }
    if (sectors != "01234567") {
        printf("partial run (sectors %s): no verdict\n", sectors.c_str());
        return ok ? 0 : 3;
    }
    return verdict(p, W, S, ok && present[0]);
}

namespace {
// rho_d = W_d (d = 0), 2 W_d (d >= 1, exchange symmetry), (A.5); control (a) of Section A.4.4:
// S_N(P*) = (Z_4, 0, ..., 0, -7 Z_4 D_8) mod p (D_8 = 8! 7! U_8)
int verdict(long long p, const long long W[8], const long long S[8][9], bool ok) {
    long long tot = 0, SN[9];
    printf("rho_d");
    for (int d = 0; d < 8; d++) {
        const long long rho = W[d] * (d ? 2 : 1) % p;
        tot = (tot + rho) % p;
        printf(" %lld", rho);
    }
    printf("\n");
    const long long Z4 = modp(3009871872000LL, p);
    long long D8 = modp(6210846720LL, p);
    for (long long k = 2; k <= 8; k++)
        D8 = D8 * k % p;
    for (long long k = 2; k <= 7; k++)
        D8 = D8 * k % p;
    bool sok = true;
    printf("S_N(P*) N = 0..8:");
    for (int N = 0; N <= 8; N++) {
        long long s = S[0][N];
        for (int d = 1; d < 8; d++)
            s += 2 * S[d][N];
        SN[N] = s % p;
        const long long expect = N == 0 ? Z4 : N == 8 ? modp(-7 * Z4 % p * D8, p) : 0;
        sok &= SN[N] == expect;
        printf(" %lld", SN[N]);
    }
    printf("  (expected Z_4, 0, ..., 0, -7 Z_4 D_8: %s)\n", sok ? "equal" : "DIFFERENT");
    ok &= sok;
    // Theorem 3.13: D_(p+7) / p^3 == 720^2 W_p(P*) / Z_4, and A_6(p + 7, 1) / p == 7 D_(p+7) / (720 p^3) mod p
    const long long Dp3 = modp(720LL * 720 % p * tot % p * invp(Z4, p), p);
    const long long Ap = modp(7 * Dp3 % p * invp(720 % p, p), p);
    printf("W_%lld(P*) = %lld, D_%lld / %lld^3 == %lld, A_6(%lld,1) / %lld == %lld (mod %lld)\n", p, tot,
           p + 7, p, Dp3, p + 7, p, Ap, p);
    if (!ok)
        printf("controls FAILED: no verdict\n");
    else if (tot)
        printf("verdict: W_p(P*) != 0, so v_p(D_%lld) = 3 and the Alon-Tarsi conjecture holds for n = %lld\n",
               p + 7, p + 7);
    else
        printf("verdict: W_p(P*) = 0, this prime does not decide n = %lld\n", p + 7);
    return ok ? 0 : 3;
}
}  // namespace

// pplus7-contract FILE1,FILE2,... --prime P: the contraction and the verdict from stored elementary blocks
// (lines "d q g1 g2 g3 g4 coef", together all eight sectors), without point values
int cmdPplus7Contract(const Args &args) {
    const long long p = std::stoll(args.str("prime"));
    const int threads = std::stoi(args.str("threads"));
    std::vector<pplus7::FamilyBlock> bl[8];
    long bad = 0;
    pplus7::FamilyBlock b;
    char line[256];
    std::stringstream files(args.str("blocks"));
    std::string path;
    while (std::getline(files, path, ',')) {
        FILE *f = fopen(path.c_str(), "r");
        if (!f)
            throw std::runtime_error("pplus7-contract: cannot read " + path);
        while (fgets(line, sizeof line, f)) {
            unsigned coef;
            if (sscanf(line, "%d %d %d %d %d %d %u", &b.d, &b.q, &b.g[0], &b.g[1], &b.g[2], &b.g[3], &coef) !=
                    7 ||
                b.d < 0 || b.d > 7 || coef >= p) {
                bad++;
                continue;
            }
            b.coef = coef;
            bl[b.d].push_back(b);
        }
        fclose(f);
    }
    printf("pplus7-contract p = %lld (n = %lld): blocks per sector", p, p + 7);
    for (int d = 0; d < 8; d++)
        printf(" %zu", bl[d].size());
    printf(", %ld bad lines\n", bad);
    long long W[8] = {0}, S[8][9] = {{0}};
    bool ok = bad == 0;
    for (int d = 0; d < 8; d++) {
        ok &= !bl[d].empty();
        const pplus7::SectorContraction C = pplus7::contractSector((uint32_t)p, bl[d], threads);
        printf("sector %d: blocks %ld tables %ld gamma_groups %ld valuation_failures %d W_positive %u "
               "S_N(0..8)",
               d, C.blocks, C.tables, C.groups, C.divisibilityFailures, C.wPositive);
        for (int N = 0; N <= 8; N++)
            printf(" %u", C.S[N]);
        printf("\n");
        fflush(stdout);
        ok &= C.divisibilityFailures == 0;
        W[d] = C.wPositive;
        for (int N = 0; N <= 8; N++)
            S[d][N] = C.S[N];
    }
    return verdict(p, W, S, ok);
}

namespace {

// composite lane moduli: the primes in the given order, as many per modulus as fit below 2^62
std::vector<std::vector<uint32_t>> groupPrimes(const std::vector<uint32_t> &primes) {
    std::vector<std::vector<uint32_t>> g;
    unsigned __int128 m = 1;
    for (uint32_t p : primes) {
        if (g.empty() || m * p >= ((unsigned __int128)1 << 62)) {
            g.push_back({});
            m = 1;
        }
        g.back().push_back(p);
        m *= p;
    }
    return g;
}

template <int L>
int runFamily(const pplus7::FamilyGrid &G, const std::vector<std::vector<uint32_t>> &groups, int threads,
              long limit, const std::string &prefix, int total) {
    std::array<uint64_t, L> mods;
    for (int j = 0; j < L; j++) {  // unused lanes repeat the first modulus
        const auto &grp = groups[j < (int)groups.size() ? j : 0];
        uint64_t m = 1;
        for (uint32_t p : grp)
            m *= p;
        mods[j] = m;
    }
    const pplus7::LanePointEvaluator<L> lev(mods);
    const auto keys = pplus7::familyKeys(G.nodes(), total);
    std::vector<std::pair<int, int>> pts;  // (z index, key index)
    for (int iz = 0; iz < (int)G.z.size(); iz++)
        for (int k = 0; k < (int)keys.size(); k++)
            pts.push_back({iz, k});
    if (limit > 0 && (long)pts.size() > limit)
        pts.resize(limit);
    const int ng = (int)groups.size();
    std::vector<uint32_t> primes;  // all primes; offset of each lane's first prime
    std::vector<int> first(ng);
    for (int j = 0; j < ng; j++) {
        first[j] = (int)primes.size();
        primes.insert(primes.end(), groups[j].begin(), groups[j].end());
    }
    const int np = (int)primes.size();
    std::vector<std::array<uint32_t, 8>> val(pts.size() * np);
    std::vector<uint8_t> okv(pts.size() * np, 0);
    std::atomic<size_t> nxt(0);
    std::atomic<long> fallback(0), failed(0);
    {
        Progress prog("pplus7-run points", (long)pts.size());
        std::vector<std::thread> th;
        for (int t = 0; t < threads; t++)
            th.emplace_back([&]() {
                std::array<pplus7::PointStatus, L> st;
                std::array<std::array<uint64_t, 8>, L> C;
                // degenerate lane (no unit pivot modulo the product): its primes one by one, in this thread
                std::vector<std::unique_ptr<pplus7::PointEvaluator>> ev(np);
                for (;;) {
                    const size_t i = nxt.fetch_add(1);
                    if (i >= pts.size())
                        break;
                    const auto [iz, k] = pts[i];
                    const long long rad[4] = {G.rad[iz][keys[k][0]], G.rad[iz][keys[k][1]],
                                              G.rad[iz][keys[k][2]], G.rad[iz][keys[k][3]]};
                    lev.eval(G.z[iz], rad, st, C);
                    for (int j = 0; j < ng; j++)
                        for (int q = 0; q < (int)groups[j].size(); q++) {
                            const int pi = first[j] + q;
                            const uint32_t p = primes[pi];
                            auto &out = val[i * np + pi];
                            if (st[j] == pplus7::PointStatus::Ok) {
                                for (int d = 0; d < 8; d++)
                                    out[d] = (uint32_t)(C[j][d] % p);
                                okv[i * np + pi] = 1;
                                continue;
                            }
                            fallback++;
                            if (!ev[pi])
                                ev[pi] = std::make_unique<pplus7::PointEvaluator>(p);
                            uint64_t r[4], c[8];
                            for (int a = 0; a < 4; a++)
                                r[a] = (uint64_t)(((rad[a] % p) + p) % p);
                            if (ev[pi]->eval((uint64_t)(((G.z[iz] % p) + p) % p), r, c) !=
                                pplus7::PointStatus::Ok) {
                                failed++;
                                continue;
                            }
                            for (int d = 0; d < 8; d++)
                                out[d] = (uint32_t)c[d];
                            okv[i * np + pi] = 1;
                        }
                    prog.tick();
                }
            });
        for (auto &x : th)
            x.join();
    }
    printf("pplus7-run: %zu points, %d lanes (moduli", pts.size(), ng);
    for (int j = 0; j < ng; j++)
        printf(" %llu", (unsigned long long)mods[j]);
    printf("), %ld values computed prime by prime after a degenerate lane, %ld missing\n", fallback.load(),
           failed.load());
    for (int pi = 0; pi < np; pi++) {
        const uint32_t p = primes[pi];
        const std::string name = prefix + "-p" + std::to_string(p) + ".txt";
        FILE *f = fopen(name.c_str(), "w");
        if (!f)
            throw std::runtime_error("pplus7-run: cannot write " + name);
        for (size_t i = 0; i < pts.size(); i++) {
            if (!okv[i * np + pi])
                continue;  // missing value: the reconstruction reports it
            const auto [iz, k] = pts[i];
            fprintf(f, "z%lld_%d_%d_%d_%d", G.z[iz], keys[k][0], keys[k][1], keys[k][2], keys[k][3]);
            for (int d = 0; d < 8; d++)
                fprintf(f, " %u", val[i * np + pi][d]);
            fprintf(f, "\n");
        }
        fclose(f);
        printf("  p = %u -> %s\n", p, name.c_str());
    }
    return failed ? 3 : 0;
}

}  // namespace

int cmdPplus7Run(const Args &args) {
    const pplus7::FamilyGrid G = pplus7::readFamilyGrid(args.str("grid"));
    const std::vector<uint32_t> primes = parsePrimes(args.str("primes"));
    const auto groups = groupPrimes(primes);
    const int threads = std::stoi(args.str("threads"));
    const long limit = std::stol(args.str("limit"));
    const std::string prefix = args.str("out");
    const int total = std::stoi(args.str("total"));
    switch (groups.size()) {
    case 1:
        return runFamily<1>(G, groups, threads, limit, prefix, total);
    case 2:
        return runFamily<2>(G, groups, threads, limit, prefix, total);
    case 3:
    case 4:
        return runFamily<4>(G, groups, threads, limit, prefix, total);
    }
    throw UsageError("pplus7-run: at most four lane moduli (about 248 bits of primes)");
}

// pplus7-repair GRID VALUES --prime P --out PREFIX: radii divisible by P replaced (repairFamilyGrid), the
// keys that use them evaluated again modulo P; writes PREFIX-grid.txt and PREFIX-values.txt (all other values
// copied)
int cmdPplus7Repair(const Args &args) {
    const uint32_t p = (uint32_t)std::stoul(args.str("prime"));
    const int total = std::stoi(args.str("total")), threads = std::stoi(args.str("threads"));
    const pplus7::FamilyGrid G = pplus7::readFamilyGrid(args.str("grid"));
    std::vector<std::pair<int, int>> replaced;
    const pplus7::FamilyGrid R = pplus7::repairFamilyGrid(G, p, total, replaced);
    const auto keys = pplus7::familyKeys(G.nodes(), total);
    std::vector<std::pair<int, int>> redo;  // (z index, key index)
    for (int iz = 0; iz < (int)G.z.size(); iz++) {
        std::vector<char> bad(G.nodes(), 0);
        for (auto &rk : replaced)
            if (rk.first == iz)
                bad[rk.second] = 1;
        for (int k = 0; k < (int)keys.size(); k++)
            if (bad[keys[k][0]] || bad[keys[k][1]] || bad[keys[k][2]] || bad[keys[k][3]])
                redo.push_back({iz, k});
    }
    std::vector<std::array<uint64_t, 8>> val(redo.size());
    std::vector<uint8_t> ok(redo.size(), 0);
    {
        Progress prog("pplus7-repair points", (long)redo.size());
        std::atomic<size_t> nxt(0);
        std::vector<std::thread> th;
        for (int t = 0; t < threads; t++)
            th.emplace_back([&]() {
                const pplus7::PointEvaluator ev(p);
                for (;;) {
                    const size_t i = nxt.fetch_add(1);
                    if (i >= redo.size())
                        break;
                    const auto [iz, k] = redo[i];
                    uint64_t r[4], c[8];
                    for (int a = 0; a < 4; a++)
                        r[a] = (uint64_t)(R.rad[iz][keys[k][a]] % p);
                    if (ev.eval((uint64_t)(R.z[iz] % p), r, c) == pplus7::PointStatus::Ok) {
                        for (int d = 0; d < 8; d++)
                            val[i][d] = c[d];
                        ok[i] = 1;
                    }
                    prog.tick();
                }
            });
        for (auto &x : th)
            x.join();
    }
    std::map<std::string, size_t> idx;
    auto keyName = [&](int iz, int k) {
        char buf[96];
        snprintf(buf, sizeof buf, "z%lld_%d_%d_%d_%d", R.z[iz], keys[k][0], keys[k][1], keys[k][2],
                 keys[k][3]);
        return std::string(buf);
    };
    for (size_t i = 0; i < redo.size(); i++)
        idx[keyName(redo[i].first, redo[i].second)] = i;
    const std::string out = args.str("out");
    pplus7::writeFamilyGrid(out + "-grid.txt", R);
    FILE *in = fopen(args.str("values").c_str(), "r");
    FILE *f = fopen((out + "-values.txt").c_str(), "w");
    if (!in || !f)
        throw std::runtime_error("pplus7-repair: cannot read the values or write the output");
    char line[512];
    long copied = 0, replacedLines = 0, missing = 0;
    while (fgets(line, sizeof line, in)) {
        const char *sp = strchr(line, ' ');
        auto it = sp ? idx.find(std::string(line, sp - line)) : idx.end();
        if (it == idx.end()) {
            fputs(line, f);
            copied++;
            continue;
        }
        if (!ok[it->second]) {
            missing++;
            continue;
        }
        fprintf(f, "%s", it->first.c_str());
        for (int d = 0; d < 8; d++)
            fprintf(f, " %llu", (unsigned long long)val[it->second][d]);
        fprintf(f, "\n");
        replacedLines++;
    }
    fclose(in);
    fclose(f);
    printf("pplus7-repair p = %u: %zu radii replaced, %zu keys evaluated again (%ld lines replaced, %ld "
           "copied, %ld "
           "degenerate) -> %s-grid.txt, %s-values.txt\n",
           p, replaced.size(), redo.size(), replacedLines, copied, missing, out.c_str(), out.c_str());
    return missing || replacedLines != (long)redo.size() ? 3 : 0;
}
