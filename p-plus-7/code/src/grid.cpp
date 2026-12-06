// Grid of the family run for several target primes at once (family.h): integer values of z and radii that are
// regular modulo every target prime. z runs from 1 upwards with beta = 1 + 36 z and h = 1 - 48 z units; per z
// the radii are a greedy random choice with every radius a unit, d_i = h^2 + 4 z lambda_i and every g_j of a
// key triple units (Lemma 3.7), the conditions required for all primes simultaneously. The random
// order comes from a fixed seed per z, so the grid is reproducible.
#include "family.h"

#include <algorithm>
#include <cstdio>
#include <random>
#include <stdexcept>

namespace pplus7 {

namespace {
const long long kRadiusRange = 1 << 20;
const unsigned long long kSeed = 1879000;  // seed of the radius order at z: kSeed + z
long long md(long long x, long long p) {
    x %= p;
    return x < 0 ? x + p : x;
}
bool dOk(long long z, long long lam, long long p) {  // d = h^2 + 4 z lambda
    const long long h = md(1 - 48 * z, p);
    return md(h * h + 4 * z % p * lam, p) != 0;
}
bool gOk(long long z, const long long *tri,
         long long p) {  // g = h^6 + 8 z s h^4 + 16 z^2 s^2 h^2 + 256 z^3 prod
    const long long h = md(1 - 48 * z, p), zz = md(z, p);
    const long long s = (tri[0] + tri[1] + tri[2]) % p, pr = tri[0] * tri[1] % p * tri[2] % p;
    const long long h2 = h * h % p, h4 = h2 * h2 % p, h6 = h4 * h2 % p;
    long long g = h6 + 8 * zz % p * s % p * h4 % p;
    g += 16 * zz % p * zz % p * s % p * s % p * h2 % p;
    g += 256 * zz % p * zz % p * zz % p * pr % p;
    return g % p != 0;
}
// radii for one z: a greedy choice in a deterministic random order of 1..kRadiusRange, every radius a unit
// with d regular, squares distinct and every key triple g regular, modulo every prime; fewer than `nodes` if
// it fails
std::vector<long long> chooseRadii(long long z, const std::vector<uint32_t> &primes, int nodes, int total,
                                   size_t &ncands) {
    std::vector<long long> cands;
    for (long long r = 1; r <= kRadiusRange; r++) {
        bool c = true;
        for (long long p : primes)
            c &= r % p != 0 && dOk(z, r * r % p, p);  // T = r_1 r_2 r_3 r_4 must be a unit (odd sectors)
        if (c)
            cands.push_back(r);
    }
    std::mt19937_64 rng(kSeed + z);
    std::vector<long long> chosen;
    for (int attempt = 0; attempt < 3 && (int)chosen.size() < nodes; attempt++) {
        std::vector<long long> order = cands;
        for (size_t a = order.size(); a > 1;
             a--)  // Fisher-Yates with rng() % a: the same grid on every platform
            std::swap(order[a - 1], order[rng() % a]);
        chosen.clear();
        for (long long r : order) {
            const int j = (int)chosen.size();
            std::vector<long long> rr = chosen;
            rr.push_back(r);
            bool good = true;
            for (long long q : chosen)
                for (long long p : primes)
                    if ((q - r) % p == 0 || (q + r) % p == 0)
                        good = false;
            for (int a = 0; a <= j && good; a++)
                for (int b = a; b <= j && good; b++) {
                    if (a + b + j > total)
                        break;
                    for (long long p : primes) {
                        const long long tri[3] = {rr[a] * rr[a] % p, rr[b] * rr[b] % p, r * r % p};
                        if (!gOk(z, tri, p)) {
                            good = false;
                            break;
                        }
                    }
                }
            if (good)
                chosen.push_back(r);
            if ((int)chosen.size() == nodes)
                break;
        }
    }
    ncands = cands.size();
    return chosen;
}
}  // namespace

FamilyGrid makeFamilyGrid(const std::vector<uint32_t> &primes, int nfit, int nhold, int nodes, int total) {
    const long long pmin = *std::min_element(primes.begin(), primes.end());
    if (pmin <= nfit + nhold + 1 || (pmin - 1) / 2 < nodes)
        throw std::runtime_error("pplus7-grid: the smallest prime is too small for this grid");
    FamilyGrid G;
    // z < pmin keeps the values distinct modulo every prime; radii are taken from 1..kRadiusRange with
    // squares distinct modulo every prime (with several primes the g_j conditions reject many radii below
    // pmin / 2)
    for (long long z = 1; z < pmin && (int)G.z.size() < nfit + nhold; z++) {
        bool ok = true;
        for (long long p : primes)
            ok &= md(1 + 36 * z, p) != 0 && md(1 - 48 * z, p) != 0;
        if (!ok)
            continue;
        size_t ncands = 0;
        const std::vector<long long> chosen = chooseRadii(z, primes, nodes, total, ncands);
        if ((int)chosen.size() < nodes) {
            fprintf(stderr, "pplus7-grid: z = %lld skipped (%zu of %d radii, %zu candidates)\n", z,
                    chosen.size(), nodes, ncands);
            continue;  // no admissible radii at this z: take the next z
        }
        G.z.push_back(z);
        G.fit.push_back((int)G.z.size() <= nfit ? 1 : 0);
        G.rad.push_back(chosen);
    }
    if ((int)G.z.size() < nfit + nhold)
        throw std::runtime_error("pplus7-grid: not enough admissible values of z");
    return G;
}

}  // namespace pplus7

namespace pplus7 {

FamilyGrid repairFamilyGrid(const FamilyGrid &G, uint32_t prime, int total,
                            std::vector<std::pair<int, int>> &replaced) {
    const long long p = prime;
    FamilyGrid R = G;
    replaced.clear();
    const int nn = G.nodes();
    for (size_t iz = 0; iz < G.z.size(); iz++) {
        const long long z = G.z[iz];
        for (int k = 0; k < nn; k++) {
            if (R.rad[iz][k] % p != 0)
                continue;
            // smallest admissible replacement modulo p: nonzero, distinct square, d and every key triple with
            // index sum <= total containing k regular
            long long found = 0;
            for (long long r = 1; r < p && !found; r++) {
                bool ok = dOk(z, r * r % p, p);
                for (int j = 0; j < nn && ok; j++)
                    if (j != k) {
                        const long long q = R.rad[iz][j] % p;
                        ok = (q - r) % p != 0 && (q + r) % p != 0;
                    }
                std::vector<long long> lam(nn);
                for (int j = 0; j < nn; j++)
                    lam[j] = j == k ? r * r % p : md(R.rad[iz][j], p) * md(R.rad[iz][j], p) % p;
                for (int a = 0; a < nn && ok; a++)
                    for (int b = a; b < nn && ok; b++)
                        for (int c = b; c < nn && ok; c++) {
                            if (a + b + c > total)
                                break;
                            if (a != k && b != k && c != k)
                                continue;
                            const long long tri[3] = {lam[a], lam[b], lam[c]};
                            ok = gOk(z, tri, p);
                        }
                if (ok)
                    found = r;
            }
            if (!found) {  // no single replacement: new radii for this z (modulo this prime), all keys again
                size_t ncands = 0;
                const std::vector<long long> chosen = chooseRadii(z, {prime}, nn, total, ncands);
                if ((int)chosen.size() < nn)
                    throw std::runtime_error("pplus7 repair: no admissible radii at z = " +
                                             std::to_string(z));
                R.rad[iz] = chosen;
                while (!replaced.empty() && replaced.back().first == (int)iz)
                    replaced.pop_back();
                for (int j = 0; j < nn; j++)
                    replaced.push_back({(int)iz, j});
                break;
            }
            R.rad[iz][k] = found;
            replaced.push_back({(int)iz, k});
        }
    }
    return R;
}

}  // namespace pplus7
