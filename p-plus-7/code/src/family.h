#pragma once
// The family run n = p + 7 (Appendix A.4): grid of the marked points, reconstruction of the symmetrized sector
// polynomials R_d^sym(z, lambda) modulo p from the point values (Section A.4.2), and the functional W_p of (3.11)
// (Theorem 3.13, Section A.3), all with the prime given at run time.
#include <array>
#include <cstdint>
#include <string>
#include <utility>
#include <vector>

namespace pplus7 {

// grid: per z one line "z fit r_0 ... r_(nodes-1)" (fit = 1: interpolation value, 0: withheld); the marked
// points at z are (z, r_x, r_a, r_b, r_c) for the keys x + a + b + c <= total bound, a <= b <= c (indices
// into the radii). The first radius belongs to the marked pair {0,1}; R_d is symmetric in the other three
// (Proposition 3.10(d)), so the keys give the values at all ordered 4-tuples of nodes.
struct FamilyGrid {
    std::vector<long long> z;
    std::vector<int> fit;
    std::vector<std::vector<long long>> rad;
    int nodes() const { return rad.empty() ? 0 : (int)rad[0].size(); }
};
FamilyGrid readFamilyGrid(const std::string &path);
void writeFamilyGrid(const std::string &path, const FamilyGrid &G);

// keys (x, a, b, c) of the marked points, x + a + b + c <= total, a <= b <= c < nodes
std::vector<std::array<int, 4>> familyKeys(int nodes, int total);

// grid for the given primes: nz values of z (the first nfit for interpolation) and per z `nodes` radii, all
// integers, such that every marked point with key sum <= total is regular modulo every prime (beta, h, d_i,
// g_j of Lemma 3.7 units, every radius a unit, the squares lambda = r^2 distinct); the search is deterministic
FamilyGrid makeFamilyGrid(const std::vector<uint32_t> &primes, int nfit, int nhold, int nodes, int total);

// repair of a grid for one prime: every radius divisible by the prime (then T = r_1 r_2 r_3 r_4 vanishes and
// the odd sectors cannot be divided by T) is replaced by the smallest admissible radius modulo that prime; if
// there is none, all radii of that z are chosen anew for this prime alone. replaced lists the (z index, node)
// pairs, whose keys must be evaluated again
FamilyGrid repairFamilyGrid(const FamilyGrid &G, uint32_t prime, int total,
                            std::vector<std::pair<int, int>> &replaced);

// one elementary block t^(d+q) u^q T^[d] e^gamma with its coefficient modulo p (Lemma A.9)
struct FamilyBlock {
    int d, q;
    std::array<int, 4> g;
    uint32_t coef;
};

struct SectorReconstruction {
    int d = 0;
    long missing = 0;
    bool symmetric = true, holdouts = true;
    long terms = 0;
    int zdeg = -1, zord = -1, ind = -1, tot = -1, minExp = -1;
    std::vector<FamilyBlock> blocks;
};

// marked values modulo p: lines "z<z>_<x>_<a>_<b>_<c> C_0 ... C_7"
class FamilyValues {
  public:
    FamilyValues(uint32_t p, const FamilyGrid &G, const std::string &path);
    long read = 0, bad = 0;
    // value of sector d at z index iz, key (x, a, b, c) with a <= b <= c; -1 if missing
    int32_t at(int iz, int d, int x, int a, int b, int c) const;

  private:
    int nn_, nz_;
    std::vector<int32_t> v_;
};

SectorReconstruction reconstructSector(uint32_t p, const FamilyGrid &G, const FamilyValues &V, int d,
                                       int total);

struct SectorContraction {
    long blocks = 0, tables = 0, groups = 0;
    int divisibilityFailures = 0;  // blocks where W(alpha, s+j, l) is not divisible by the p-power of j!(j+d)!l!
    uint32_t wPositive = 0;        // W_p of the sector (positive part), Theorem 3.13
    std::array<uint32_t, 9> S{};   // S_N modulo p, N = 0..8 (control (a) of Section A.4.4)
};
SectorContraction contractSector(uint32_t p, const std::vector<FamilyBlock> &blocks, int threads);

}  // namespace pplus7
