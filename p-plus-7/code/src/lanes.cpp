// Several primes in one pass: flat two-form matrices, A K, A v and the Weyl action on lane polynomials
// (lanes.h).
#include "lanes.h"

#include <algorithm>

namespace pplus7 {

template <int L> LFB<L> laneFlatten(const LSM<L> &H) {
    const MaskTables &MT = maskTables();
    LFB<L> f;
    f.n = H.n;
    f.nz.assign(2 * H.n, 0);
    f.start.assign((size_t)H.n * 92 + 1, 0);
    std::vector<std::vector<typename LFB<L>::Entry>> tmp(92);
    for (int k = 0; k < H.n; k++) {
        for (auto &t : tmp)
            t.clear();
        for (auto &e : H.rows[k])
            for (auto &t : e.second) {
                typename LFB<L>::Entry x;
                x.col = e.first;
                std::copy(t.c, t.c + L, x.c);
                tmp[MT.pairId[t.m]].push_back(x);
            }
        for (int pc = 0; pc < kPairs; pc++) {
            f.start[(size_t)k * 92 + pc] = (int32_t)f.ent.size();
            if (!tmp[pc].empty()) {
                if (pc < 64)
                    f.nz[2 * k] |= 1ull << pc;
                else
                    f.nz[2 * k + 1] |= 1ull << (pc - 64);
            }
            for (auto &x : tmp[pc])
                f.ent.push_back(x);
        }
        f.start[(size_t)k * 92 + 91] = (int32_t)f.ent.size();
    }
    f.start[(size_t)H.n * 92] = (int32_t)f.ent.size();
    return f;
}

template <int L> LSM<L> laneMatmulH(const Lanes<L> &G, const LSM<L> &A, const LFB<L> &B) {
    const MaskTables &MT = maskTables();
    const int n = A.n;
    LSM<L> out(n);
    int sa = -1;
    for (auto &r : A.rows) {
        for (auto &e : r)
            if (!e.second.empty()) {
                sa = __builtin_popcount(e.second[0].m);
                break;
            }
        if (sa >= 0)
            break;
    }
    if (sa < 0)
        return out;
    const int so = sa + 2;
    const size_t W = MT.unrank[so].size();
    static thread_local std::vector<u128> acc;
    static thread_local std::vector<uint8_t> on;
    static thread_local std::vector<std::vector<uint32_t>> tj;
    if (acc.size() < (size_t)n * W * L) {
        acc.assign((size_t)n * W * L, 0);
        on.assign((size_t)n * W, 0);
    }
    if ((int)tj.size() < n)
        tj.resize(n);
    u128 *accp = acc.data();
    uint8_t *onp = on.data();
    for (int i = 0; i < n; i++) {
        if (A.rows[i].empty())
            continue;
        for (auto &ek : A.rows[i]) {
            const int k = ek.first;
            const uint64_t nz0 = B.nz[2 * k], nz1 = B.nz[2 * k + 1];
            const int32_t *st = &B.start[(size_t)k * 92];
            for (auto &x : ek.second) {
                uint64_t b0 = MT.disj0[x.m] & nz0, b1 = MT.disj1[x.m] & nz1;
                const uint32_t *tb = MT.tbl[sa].data() + (size_t)MT.rank[x.m] * kPairs;
                while (b0 | b1) {
                    int pc;
                    if (b0) {
                        pc = __builtin_ctzll(b0);
                        b0 &= b0 - 1;
                    } else {
                        pc = 64 + __builtin_ctzll(b1);
                        b1 &= b1 - 1;
                    }
                    const uint32_t tv = tb[pc];
                    const bool ng = tv >> 31;
                    const uint32_t rk = tv & 0x7FFFFFFFu;
                    for (int32_t t = st[pc]; t < st[pc + 1]; t++) {
                        const auto &jc = B.ent[t];
                        const size_t idx = (size_t)jc.col * W + rk;
                        if (!onp[idx]) {
                            onp[idx] = 1;
                            tj[jc.col].push_back(rk);
                        }
                        u128 *s = accp + idx * L;
                        for (int j = 0; j < L; j++) {
                            u128 c = (u128)x.c[j] * jc.c[j];
                            if (ng)
                                c = lazyNeg(c, G.F[j].p);
                            lazyAdd(s[j], c, G.F[j].p);
                        }
                    }
                }
            }
        }
        auto &row = out.rows[i];
        for (int j = 0; j < n; j++) {
            auto &lst = tj[j];
            if (lst.empty())
                continue;
            LPoly<L> cur;
            cur.reserve(lst.size());
            const size_t base = (size_t)j * W;
            for (uint32_t rk : lst) {
                LTerm<L> t;
                t.m = MT.unrank[so][rk];
                u128 *s = accp + (base + rk) * L;
                for (int l = 0; l < L; l++) {
                    t.c[l] = G.F[l].redc(s[l]);
                    s[l] = 0;
                }
                onp[base + rk] = 0;
                if (!allZero<L>(t.c))
                    cur.push_back(t);
            }
            lst.clear();
            if (!cur.empty())
                row.push_back({j, std::move(cur)});
        }
    }
    return out;
}

template <int L>
std::vector<LPoly<L>> laneMatvec(const Lanes<L> &G, const LSM<L> &A, const std::vector<LPoly<L>> &v) {
    std::vector<LPoly<L>> out(A.n);
    LAcc<L> &acc = laneAcc<L>();
    for (int i = 0; i < A.n; i++) {
        for (auto &e : A.rows[i]) {
            const LPoly<L> &a = e.second, &b = v[e.first];
            if (b.empty())
                continue;
            for (auto &x : a)
                for (auto &y : b) {
                    if (x.m & y.m)
                        continue;
                    acc.addMul(G, x.m | y.m, x.c, y.c, negSign(x.m, y.m));
                }
        }
        acc.flush(G, out[i]);
    }
    return out;
}

template <int L> LPoly<L> laneWeylApply(const Lanes<L> &G, const LPoly<L> &f, int g, int s) {
    const WeylMasks &WM = weylMasks();
    LPoly<L> o;
    o.reserve(f.size());
    for (auto &t : f) {
        LTerm<L> u;
        u.m = WM.img[g][t.m];
        const bool neg = s * WM.sgn[g][t.m] < 0;
        for (int j = 0; j < L; j++)
            u.c[j] = neg ? G.F[j].neg(t.c[j]) : t.c[j];
        o.push_back(u);
    }
    std::sort(o.begin(), o.end(), [](const LTerm<L> &x, const LTerm<L> &y) { return x.m < y.m; });
    return o;
}

template <int L> LSM<L> laneWeylExpand(const Lanes<L> &G, const WeylAction &W, const LSM<L> &repRows) {
    LSM<L> out(repRows.n);
    for (size_t rp = 0; rp < W.reps.size(); rp++) {
        const int r = W.reps[rp];
        for (int g : W.gs[rp]) {
            auto &row = out.rows[W.img[g][r]];
            row.clear();
            for (auto &e : repRows.rows[r])
                row.push_back(
                    {W.img[g][e.first], laneWeylApply<L>(G, e.second, g, W.sgn[g][r] * W.sgn[g][e.first])});
            std::sort(row.begin(), row.end(),
                      [](const std::pair<int, LPoly<L>> &x, const std::pair<int, LPoly<L>> &y) {
                          return x.first < y.first;
                      });
        }
    }
    return out;
}

template <int L>
void laneWeylOrbitSum(const Lanes<L> &G, const WeylAction &W, int repPos, const LPoly<L> &f, LPoly<L> &out) {
    LAcc<L> &acc = laneAcc<L>();
    for (int g : W.gs[repPos]) {
        const LPoly<L> h = laneWeylApply<L>(G, f, g, 1);
        for (auto &t : h) {
            u128 *s = acc.slot(G, t.m);
            for (int j = 0; j < L; j++)
                lazyAdd(s[j], lazyLift(t.c[j]), G.F[j].p);
        }
    }
    acc.flush(G, out);
}

#define PPLUS7_LANES(L)                                                                                      \
    template LFB<L> laneFlatten<L>(const LSM<L> &);                                                          \
    template LSM<L> laneMatmulH<L>(const Lanes<L> &, const LSM<L> &, const LFB<L> &);                        \
    template std::vector<LPoly<L>> laneMatvec<L>(const Lanes<L> &, const LSM<L> &,                           \
                                                 const std::vector<LPoly<L>> &);                             \
    template LPoly<L> laneWeylApply<L>(const Lanes<L> &, const LPoly<L> &, int, int);                        \
    template LSM<L> laneWeylExpand<L>(const Lanes<L> &, const WeylAction &, const LSM<L> &);                 \
    template void laneWeylOrbitSum<L>(const Lanes<L> &, const WeylAction &, int, const LPoly<L> &,           \
                                      LPoly<L> &);
PPLUS7_LANES(1)
PPLUS7_LANES(2)
PPLUS7_LANES(4)
PPLUS7_LANES(8)
PPLUS7_LANES(16)
#undef PPLUS7_LANES

}  // namespace pplus7
