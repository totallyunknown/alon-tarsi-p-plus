// The fermion step for L moduli at once (lanekernel.h): effectiveAction of kernel.cpp with lane coefficients
// and the Weyl-reduced traces.
#include "lanekernel.h"

#include <algorithm>
#include <map>

namespace pplus7 {

namespace {

template <int L> struct LRaw {
    Mask m;
    uint64_t c[L];
};
template <int L> void laneMerge(const Lanes<L> &G, const std::vector<LRaw<L>> &raw, LPoly<L> &out) {
    LAcc<L> &acc = laneAcc<L>();
    for (auto &x : raw) {
        u128 *s = acc.slot(G, x.m);
        for (int j = 0; j < L; j++)
            lazyAdd(s[j], lazyLift(x.c[j]), G.F[j].p);
    }
    acc.flush(G, out);
}

// tr(K^7) on the full mask, per lane, orbit sums over the representatives (traceSeventh of kernel.cpp)
template <int L>
void laneTraceSeventh(const Lanes<L> &G, const LSM<L> &A, const LFB<L> &hb, const WeylAction &W,
                      uint64_t *tot) {
    const MaskTables &MT = maskTables();
    const int n = A.n;
    const size_t W6 = MT.unrank[6].size();
    std::vector<std::vector<std::pair<int, const LPoly<L> *>>> col(n);
    for (int i = 0; i < n; i++)
        for (auto &e : A.rows[i])
            col[e.first].push_back({i, &e.second});
    static thread_local std::vector<uint64_t> Dn;
    if (Dn.size() < (size_t)n * W6 * L)
        Dn.assign((size_t)n * W6 * L, 0);
    for (int j = 0; j < L; j++)
        tot[j] = 0;
    for (size_t ii = 0; ii < W.reps.size(); ii++) {
        const int i = W.reps[ii];
        uint64_t rowTot[L] = {0};
        for (auto &cj : col[i])
            for (auto &t : *cj.second)
                std::copy(t.c, t.c + L, &Dn[((size_t)cj.first * W6 + MT.rank[t.m]) * L]);
        for (auto &ek : A.rows[i]) {
            const int kk = ek.first;
            const uint64_t nz0 = hb.nz[2 * kk], nz1 = hb.nz[2 * kk + 1];
            const int32_t *st = &hb.start[(size_t)kk * 92];
            for (auto &x : ek.second) {
                uint64_t b0 = MT.disj0[x.m] & nz0, b1 = MT.disj1[x.m] & nz1;
                const uint32_t *tb = MT.tb7.data() + (size_t)MT.rank[x.m] * kPairs;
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
                    const uint32_t rz = tv & 0x7FFFFFFFu;
                    u128 part[L] = {0};
                    for (int32_t t = st[pc]; t < st[pc + 1]; t++) {
                        const auto &jc = hb.ent[t];
                        const uint64_t *d = &Dn[((size_t)jc.col * W6 + rz) * L];
                        for (int j = 0; j < L; j++)
                            lazyAdd(part[j], (u128)jc.c[j] * d[j], G.F[j].p);
                    }
                    for (int j = 0; j < L; j++) {
                        uint64_t v = G.F[j].mul(G.F[j].redc(part[j]), x.c[j]);
                        if (ng)
                            v = G.F[j].neg(v);
                        rowTot[j] = G.F[j].add(rowTot[j], v);
                    }
                }
            }
        }
        for (auto &cj : col[i])
            for (auto &t : *cj.second)
                std::fill_n(&Dn[((size_t)cj.first * W6 + MT.rank[t.m]) * L], L, 0);
        for (int g : W.gs[ii])
            for (int j = 0; j < L; j++)
                tot[j] =
                    G.F[j].add(tot[j], weylMasks().sgn[g][kFull] > 0 ? rowTot[j] : G.F[j].neg(rowTot[j]));
    }
}

// out += fct * orbit sums of sum_j A_rj B_jr over the representatives r
template <int L>
void laneInnerTrace(const Lanes<L> &G, const WeylAction &W, const LSM<L> &A, const LSM<L> &B, LPoly<L> &out,
                    const uint64_t *fct) {
    LAcc<L> &acc = laneAcc<L>();
    uint64_t xf[L];
    for (size_t rp = 0; rp < W.reps.size(); rp++) {
        const int i = W.reps[rp];
        for (auto &e : A.rows[i]) {
            const auto &rowj = B.rows[e.first];
            auto it =
                std::lower_bound(rowj.begin(), rowj.end(), i,
                                 [](const std::pair<int, LPoly<L>> &x, int vv) { return x.first < vv; });
            if (it == rowj.end() || it->first != i)
                continue;
            for (auto &x : e.second) {
                for (int j = 0; j < L; j++)
                    xf[j] = G.F[j].mul(x.c[j], fct[j]);
                for (auto &y : it->second) {
                    if (x.m & y.m)
                        continue;
                    acc.addMul(G, x.m | y.m, xf, y.c, negSign(x.m, y.m));
                }
            }
        }
        LPoly<L> t;
        acc.flush(G, t);
        laneWeylOrbitSum<L>(G, W, (int)rp, t, out);
    }
}

}  // namespace

template <int L>
KernelStatus laneEffectiveAction(const Lanes<L> &G, const std::array<const Mat *, L> &C,
                                 const std::array<const std::vector<ATerm> *, L> &terms,
                                 std::vector<LPoly<L>> &E) {
    E.assign(kMaxQ + 1, LPoly<L>());
    // merge the action terms of the lanes by (q, action variables)
    std::map<std::pair<int, std::vector<uint8_t>>, int> keyId;
    std::vector<const std::vector<uint8_t> *> keyIdx;
    std::vector<int> keyQ;
    std::vector<std::array<uint64_t, L>> keyC;
    for (int j = 0; j < L; j++)
        for (const auto &T : *terms[j]) {
            auto ins = keyId.insert({{T.q, T.idx}, (int)keyQ.size()});
            if (ins.second) {
                keyQ.push_back(T.q);
                keyIdx.push_back(&ins.first->first.second);
                keyC.push_back({});
                keyC.back().fill(0);
            }
            keyC[ins.first->second][j] = T.c;
        }
    std::vector<std::vector<LRaw<L>>> Eraw(kMaxQ + 1);
    std::vector<std::vector<std::vector<LRaw<L>>>> sraw(4, std::vector<std::vector<LRaw<L>>>(kNH));
    std::map<std::pair<int, int>, std::vector<LRaw<L>>> draw;
    for (size_t t = 0; t < keyQ.size(); t++) {
        const int q = keyQ[t];
        std::vector<int> lo, hi;
        int leftHigh = 0, rightLow = 0;
        for (int i : *keyIdx[t]) {
            const int side = i / kActionVars, jj = i % kActionVars;
            if (jj < kSingletons) {
                lo.push_back(jj + side * kSingletons);
                rightLow += side;
            } else {
                hi.push_back(jj - kSingletons + side * kOdd);
                leftHigh += 1 - side;
            }
        }
        LRaw<L> r;
        r.m = 0;
        for (int jj : lo)
            r.m |= (Mask)(1 << jj);
        const bool neg = (leftHigh * rightLow) & 1;
        for (int j = 0; j < L; j++)
            r.c[j] = neg ? G.F[j].neg(keyC[t][j]) : keyC[t][j];
        if (hi.empty()) {
            if (q <= kMaxQ)
                Eraw[q].push_back(r);
        } else if (hi.size() == 1) {
            if (q > 3)
                return KernelStatus::Shape;
            sraw[q][hi[0]].push_back(r);
        } else {
            if (!(q == 1 && lo.size() == 2 && hi.size() == 2))
                return KernelStatus::Shape;
            draw[{hi[0], hi[1]}].push_back(r);
            LRaw<L> rn = r;
            for (int j = 0; j < L; j++)
                rn.c[j] = G.F[j].neg(r.c[j]);
            draw[{hi[1], hi[0]}].push_back(rn);
        }
    }
    for (int q = 0; q <= kMaxQ; q++)
        laneMerge<L>(G, Eraw[q], E[q]);
    std::vector<std::vector<LPoly<L>>> src(4, std::vector<LPoly<L>>(kNH));
    for (int q = 0; q < 4; q++)
        for (int i = 0; i < kNH; i++)
            laneMerge<L>(G, sraw[q][i], src[q][i]);
    // sparse lane form of C (union of the nonzero patterns)
    std::vector<std::vector<std::pair<int, std::array<uint64_t, L>>>> Crow(kNH);
    std::vector<std::vector<std::pair<int, std::array<uint64_t, L>>>> Ccol(kNH);
    for (int i = 0; i < kNH; i++)
        for (int j = 0; j < kNH; j++) {
            std::array<uint64_t, L> v;
            bool any = false;
            for (int l = 0; l < L; l++) {
                v[l] = (*C[l])[i][j];
                any |= v[l] != 0;
            }
            if (any) {
                Crow[i].push_back({j, v});
                Ccol[j].push_back({i, v});
            }
        }
    // support S of Delta, K = C_SS Delta_SS
    std::vector<int> Sidx, pos(kNH, -1);
    {
        std::vector<uint8_t> inS(kNH, 0);
        for (auto &kv : draw)
            inS[kv.first.first] = inS[kv.first.second] = 1;
        for (int k = 0; k < kNH; k++)
            if (inS[k]) {
                pos[k] = (int)Sidx.size();
                Sidx.push_back(k);
            }
    }
    const int s = (int)Sidx.size();
    LSM<L> Dl(s), K(s);
    LAcc<L> &acc = laneAcc<L>();
    {
        std::vector<std::vector<LPoly<L>>> dpoly(s);
        for (int a = 0; a < s; a++)
            dpoly[a].resize(s);
        for (auto &kv : draw)
            laneMerge<L>(G, kv.second, dpoly[pos[kv.first.first]][pos[kv.first.second]]);
        for (int a = 0; a < s; a++)
            for (int b = 0; b < s; b++)
                if (!dpoly[a][b].empty())
                    Dl.rows[a].push_back({b, dpoly[a][b]});
        for (int i = 0; i < s; i++) {
            std::vector<std::vector<std::pair<int, const std::array<uint64_t, L> *>>> byCol(s);
            for (auto &ck : Crow[Sidx[i]])
                if (pos[ck.first] >= 0)
                    for (auto &e : Dl.rows[pos[ck.first]])
                        byCol[e.first].push_back({pos[ck.first], &ck.second});
            for (int j = 0; j < s; j++) {
                if (byCol[j].empty())
                    continue;
                for (auto &kc : byCol[j])
                    for (auto &x : dpoly[kc.first][j])
                        acc.addMul(G, x.m, x.c, kc.second->data(), false);
                LPoly<L> pl;
                acc.flush(G, pl);
                if (!pl.empty())
                    K.rows[i].push_back({j, pl});
            }
        }
    }
    uint64_t inv2[L], minv2[L];
    for (int j = 0; j < L; j++) {
        inv2[j] = inverse(G.F[j], fromSigned(G.F[j], 2));
        minv2[j] = G.F[j].neg(inv2[j]);
    }
    {
        // X_a[m] = sum_i src_a[i] C[i][S_m]
        std::vector<std::vector<LPoly<L>>> X(4, std::vector<LPoly<L>>(s));
        for (int a2 = 0; a2 < 4; a2++)
            for (int m = 0; m < s; m++) {
                for (auto &ci : Ccol[Sidx[m]])
                    for (auto &x : src[a2][ci.first])
                        acc.addMul(G, x.m, x.c, ci.second.data(), false);
                acc.flush(G, X[a2][m]);
            }
        for (int b = 0; b < 4; b++) {
            std::vector<LPoly<L>> v(kNH);
            for (int i = 0; i < kNH; i++) {
                for (auto &cj : Crow[i])
                    for (auto &x : src[b][cj.first])
                        acc.addMul(G, x.m, x.c, cj.second.data(), false);
                acc.flush(G, v[i]);
            }
            for (int a2 = 0; a2 < 4 && a2 + b <= kMaxQ; a2++)
                for (int i = 0; i < kNH; i++)
                    if (!src[a2][i].empty() && !v[i].empty())
                        laneAddProduct<L>(G, E[a2 + b], src[a2][i], v[i], inv2);
            const int kmax = std::min(6, kMaxQ - b);
            std::vector<LPoly<L>> w(s);
            for (int m = 0; m < s; m++)
                w[m] = v[Sidx[m]];
            for (int k = 1; k <= kmax; k++) {
                const std::vector<LPoly<L>> zz = laneMatvec<L>(G, Dl, w);
                const uint64_t *fct = (k & 1) ? minv2 : inv2;
                for (int a2 = 0; a2 < 4 && a2 + b + k <= kMaxQ; a2++)
                    for (int m = 0; m < s; m++)
                        if (!X[a2][m].empty() && !zz[m].empty())
                            laneAddProduct<L>(G, E[a2 + b + k], X[a2][m], zz[m], fct);
                if (k < kmax)
                    w = laneMatvec<L>(G, K, w);
            }
        }
    }
    {
        const WeylAction W = weylOnSupport(Sidx);
        const LFB<L> hb = laneFlatten<L>(K);
        LSM<L> Krep(s);
        for (int r : W.reps)
            Krep.rows[r] = K.rows[r];
        LSM<L> p2rep, p3rep, p2, p3;
        {
            p2rep = laneMatmulH<L>(G, Krep, hb);
            p3rep = laneMatmulH<L>(G, p2rep, hb);
            p2 = laneWeylExpand<L>(G, W, p2rep);
            p3 = laneWeylExpand<L>(G, W, p3rep);
        }
        const LSM<L> *pw[4] = {nullptr, &K, &p2, &p3};
        for (int k = 1; k <= 7; k++) {
            uint64_t fct[L];
            for (int j = 0; j < L; j++) {
                fct[j] = inverse(G.F[j], fromSigned(G.F[j], 2 * k));
                if (!(k & 1))
                    fct[j] = G.F[j].neg(fct[j]);
            }
            if (k == 1) {
                for (int i = 0; i < s; i++)
                    for (auto &e : K.rows[i])
                        if (e.first == i)
                            laneAddScaled<L>(G, E[1], e.second, fct);
                continue;
            }
            if (k == 7) {
                uint64_t tot[L];
                {
                    laneTraceSeventh<L>(G, p3, hb, W, tot);
                }
                LPoly<L> one(1);
                one[0].m = kFull;
                for (int j = 0; j < L; j++)
                    one[0].c[j] = G.F[j].mul(tot[j], fct[j]);
                if (!allZero<L>(one[0].c)) {
                    uint64_t ones[L];
                    for (int j = 0; j < L; j++)
                        ones[j] = G.F[j].one;
                    laneAddScaled<L>(G, E[7], one, ones);
                }
                continue;
            }
            laneInnerTrace<L>(G, W, *pw[(k + 1) / 2], *pw[k / 2], E[k], fct);
        }
    }
    return KernelStatus::Ok;
}

template <int L> LanePointEvaluator<L>::LanePointEvaluator(const std::array<uint64_t, L> &primes) {
    for (int j = 0; j < L; j++) {
        PointEvaluator check(primes[j]);  // validates the modulus
        G_.F[j] = Montgomery(primes[j]);
        PT_.emplace_back(G_.F[j], pplus7Template());
    }
    maskTables();
    weylMasks();
}

template <int L>
void LanePointEvaluator<L>::eval(long long z, const long long *rad, std::array<PointStatus, L> &status,
                                 std::array<std::array<uint64_t, 8>, L> &Cout) const {
    std::array<Mat, L> C;
    std::array<std::vector<ATerm>, L> terms;
    std::array<uint64_t, L> pf{}, zm{};
    bool allOk = true;
    {
        for (int j = 0; j < L; j++) {
            const Montgomery &F = G_.F[j];
            zm[j] = fromSigned(F, z);
            uint64_t radm[kRadii];
            for (int k = 0; k < kRadii; k++)
                radm[k] = fromSigned(F, rad[k]);
            Mat GP, GQ;
            const BuildStatus bs = buildPoint(F, PT_[j], zm[j], radm, GP, GQ, terms[j]);
            status[j] = bs == BuildStatus::Ok
                            ? PointStatus::Ok
                            : (bs == BuildStatus::ZeroDenominator ? PointStatus::ZeroDenominator
                                                                  : PointStatus::HighOrder);
            if (status[j] != PointStatus::Ok) {
                allOk = false;
                continue;
            }
            const int h = kNH / 2;
            Mat M(kNH, std::vector<uint64_t>(kNH, 0));
            for (int a = 0; a < h; a++)
                for (int b = 0; b < h; b++) {
                    M[a][b] = GP[a][b];
                    M[h + a][h + b] = F.neg(F.mul(zm[j], GQ[a][b]));
                }
            for (int a = 0; a < h; a++) {
                M[a][h + a] = F.one;
                M[h + a][a] = F.neg(F.one);
            }
            if (!invertMatrix(F, M, C[j])) {
                status[j] = PointStatus::Singular;
                allOk = false;
                continue;
            }
            pf[j] = pfaffian(F, M);
            if (!isUnit(F, pf[j])) {
                status[j] = PointStatus::Singular;
                allOk = false;
            }
        }
    }
    if (!allOk) {  // a degenerate lane (rare for word primes): the other lanes one by one
        for (int j = 0; j < L; j++) {
            if (status[j] != PointStatus::Ok)
                continue;
            std::vector<Poly> Ej;
            if (effectiveAction(G_.F[j], C[j], terms[j], Ej) != KernelStatus::Ok) {
                status[j] = PointStatus::Shape;
                continue;
            }
            markedShiftSum(G_.F[j], zm[j], pf[j], Ej, Cout[j].data());
        }
        return;
    }
    std::array<const Mat *, L> Cp;
    std::array<const std::vector<ATerm> *, L> Tp;
    for (int j = 0; j < L; j++) {
        Cp[j] = &C[j];
        Tp[j] = &terms[j];
    }
    std::vector<LPoly<L>> E;
    if (laneEffectiveAction<L>(G_, Cp, Tp, E) != KernelStatus::Ok) {
        for (int j = 0; j < L; j++)
            status[j] = PointStatus::Shape;
        return;
    }
    for (int j = 0; j < L; j++) {
        std::vector<Poly> Ej(kMaxQ + 1);
        for (int q = 0; q <= kMaxQ; q++)
            for (auto &t : E[q])
                if (t.c[j])
                    Ej[q].push_back({t.m, t.c[j]});
        markedShiftSum(G_.F[j], zm[j], pf[j], Ej, Cout[j].data());
    }
}

#define PPLUS7_LANE_KERNEL(L)                                                                                \
    template KernelStatus laneEffectiveAction<L>(const Lanes<L> &, const std::array<const Mat *, L> &,       \
                                                 const std::array<const std::vector<ATerm> *, L> &,          \
                                                 std::vector<LPoly<L>> &);                                   \
    template class LanePointEvaluator<L>;
PPLUS7_LANE_KERNEL(1)
PPLUS7_LANE_KERNEL(2)
PPLUS7_LANE_KERNEL(4)
PPLUS7_LANE_KERNEL(8)
PPLUS7_LANE_KERNEL(16)
#undef PPLUS7_LANE_KERNEL

}  // namespace pplus7
