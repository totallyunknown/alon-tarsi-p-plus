#pragma once
// Sparse matrices with Grassmann polynomial entries for the fermion step of the evaluator: the powers K^k of
// the matrix K = C_SS Delta_SS (X = M_0^-1 Delta of Proposition A.3 restricted to the support S of Delta),
// whose entries have only two-element masks (singleton degree 2).
#include "grassmann.h"

#include <utility>
#include <vector>

namespace pplus7 {

// rows[i] = list of (j, entry), j ascending, entries nonzero
struct SM {
    int n;
    std::vector<std::vector<std::pair<int, Poly>>> rows;
    explicit SM(int n_ = 0) : n(n_), rows(n_) {}
};

// flat form of a two-form matrix: per row the entries grouped by pair id, with the bitset of nonempty pairs
struct FB {
    struct Entry {
        int32_t col;
        uint64_t c;
    };
    int n = 0;
    std::vector<uint64_t> nz;  // nz[2k], nz[2k + 1]: nonempty pair ids of row k (ids < 64, ids >= 64)
    // entries of row k with pair pc: ent[start[k * 92 + pc] .. start[k * 92 + pc + 1])
    std::vector<int32_t> start;
    std::vector<Entry> ent;
};
FB flatten(const SM &H);

// A B for a two-form matrix B (flat); the masks of A all have the same size
SM matmulH(const Montgomery &F, const SM &A, const FB &B);
// A v
std::vector<Poly> matvec(const Montgomery &F, const SM &A, const std::vector<Poly> &v);

}  // namespace pplus7
