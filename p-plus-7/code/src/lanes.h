#pragma once
// Several primes in one pass: Grassmann polynomials and sparse two-form matrices whose
// coefficients are vectors of L residues, one per prime (lane). The combinatorics of the kernel (masks,
// sparsity, index bookkeeping) is the same for all primes and dominates the cost (doubling the arithmetic of
// a point costs 11 %), so it is done once for all lanes. A term is kept while at least one lane is nonzero.
// Exactness as in grassmann.h, lane by lane.
#include "grassmann.h"
#include "weyl.h"

#include <array>
#include <utility>
#include <vector>

namespace pplus7 {

template <int L> struct Lanes {
    std::array<Montgomery, L> F;
};

template <int L> struct LTerm {
    Mask m;
    uint64_t c[L];
};
template <int L> using LPoly = std::vector<LTerm<L>>;

template <int L> inline bool allZero(const uint64_t *c) {
    for (int j = 0; j < L; j++)
        if (c[j])
            return false;
    return true;
}

// dense accumulator over all masks, L lanes
template <int L> struct LAcc {
    std::vector<u128> v;  // v[m * L + lane]
    std::vector<Mask> touched;
    std::vector<uint8_t> on;
    LAcc() : v((size_t)(1 << kLow) * L, 0), on(1 << kLow, 0) {}
    inline u128 *slot(const Lanes<L> &, Mask m) {
        if (!on[m]) {
            on[m] = 1;
            touched.push_back(m);
        }
        return &v[(size_t)m * L];
    }
    // acc[m] += a * b (lane-wise; neg: subtract)
    inline void addMul(const Lanes<L> &G, Mask m, const uint64_t *a, const uint64_t *b, bool neg) {
        u128 *s = slot(G, m);
        for (int j = 0; j < L; j++) {
            u128 t = (u128)a[j] * b[j];
            if (neg)
                t = lazyNeg(t, G.F[j].p);
            lazyAdd(s[j], t, G.F[j].p);
        }
    }
    // out := out + accumulator; clears
    void flush(const Lanes<L> &G, LPoly<L> &out) {
        for (auto &t : out) {
            u128 *s = slot(G, t.m);
            for (int j = 0; j < L; j++)
                lazyAdd(s[j], lazyLift(t.c[j]), G.F[j].p);
        }
        out.clear();
        for (Mask m : touched) {
            LTerm<L> t;
            t.m = m;
            u128 *s = &v[(size_t)m * L];
            for (int j = 0; j < L; j++) {
                t.c[j] = G.F[j].redc(s[j]);
                s[j] = 0;
            }
            on[m] = 0;
            if (!allZero<L>(t.c))
                out.push_back(t);
        }
        touched.clear();
    }
};
template <int L> LAcc<L> &laneAcc() {
    static thread_local LAcc<L> acc;
    return acc;
}

// out += f a b, f a residue per lane (nullptr: 1)
template <int L>
void laneAddProduct(const Lanes<L> &G, LPoly<L> &out, const LPoly<L> &a, const LPoly<L> &b,
                    const uint64_t *f) {
    if (a.empty() || b.empty())
        return;
    LAcc<L> &acc = laneAcc<L>();
    uint64_t xf[L];
    for (auto &x : a) {
        for (int j = 0; j < L; j++)
            xf[j] = f ? G.F[j].mul(x.c[j], f[j]) : x.c[j];
        for (auto &y : b) {
            if (x.m & y.m)
                continue;
            acc.addMul(G, x.m | y.m, xf, y.c, negSign(x.m, y.m));
        }
    }
    acc.flush(G, out);
}
// out += f a
template <int L> void laneAddScaled(const Lanes<L> &G, LPoly<L> &out, const LPoly<L> &a, const uint64_t *f) {
    if (a.empty())
        return;
    LAcc<L> &acc = laneAcc<L>();
    for (auto &x : a)
        acc.addMul(G, x.m, x.c, f, false);
    acc.flush(G, out);
}

// sparse matrices with lane polynomials
template <int L> struct LSM {
    int n;
    std::vector<std::vector<std::pair<int, LPoly<L>>>> rows;
    explicit LSM(int n_ = 0) : n(n_), rows(n_) {}
};
template <int L> struct LFB {
    struct Entry {
        int32_t col;
        uint64_t c[L];
    };
    int n = 0;
    std::vector<uint64_t> nz;
    std::vector<int32_t> start;
    std::vector<Entry> ent;
};

template <int L> LFB<L> laneFlatten(const LSM<L> &H);
template <int L> LSM<L> laneMatmulH(const Lanes<L> &G, const LSM<L> &A, const LFB<L> &B);
template <int L>
std::vector<LPoly<L>> laneMatvec(const Lanes<L> &G, const LSM<L> &A, const std::vector<LPoly<L>> &v);

// Weyl action on lane polynomials and matrices (see weyl.h)
template <int L> LPoly<L> laneWeylApply(const Lanes<L> &G, const LPoly<L> &f, int g, int s);
template <int L> LSM<L> laneWeylExpand(const Lanes<L> &G, const WeylAction &W, const LSM<L> &repRows);
template <int L>
void laneWeylOrbitSum(const Lanes<L> &G, const WeylAction &W, int repPos, const LPoly<L> &f, LPoly<L> &out);

}  // namespace pplus7
