// Effective action (A.2) of the fermion step: sources, source chains through Delta C, and the traces
// tr(K^k) (kernel.h).
#include "kernel.h"
#include "sparse.h"
#include "weyl.h"

#include <algorithm>

namespace pplus7 {

bool gWeyl = true;

namespace {

typedef std::vector<std::pair<Mask, uint64_t>> RawPoly;

void mergeRaw(const Montgomery &F, const RawPoly &raw, Poly &out) {
    Acc &acc = scratchAcc();
    for (auto &x : raw)
        acc.addValue(x.first, x.second, F.p);
    acc.flush(F, out);
}

// out += fct sum_i sum_j A_ij B_ji
void innerTrace(const Montgomery &F, const SM &A, const SM &B, Poly &out, uint64_t fct) {
    Acc &acc = scratchAcc();
    for (int i = 0; i < A.n; i++)
        for (auto &e : A.rows[i]) {
            const auto &rowj = B.rows[e.first];
            auto it = std::lower_bound(rowj.begin(), rowj.end(), i,
                                       [](const std::pair<int, Poly> &x, int vv) { return x.first < vv; });
            if (it == rowj.end() || it->first != i)
                continue;
            for (auto &x : e.second) {
                const uint64_t xf = F.mul(x.c, fct);
                for (auto &y : it->second) {
                    if (x.m & y.m)
                        continue;
                    u128 c = (u128)xf * y.c;
                    if (negSign(x.m, y.m))
                        c = lazyNeg(c, F.p);
                    acc.addProduct(x.m | y.m, c, F.p);
                }
            }
        }
    acc.flush(F, out);
}

// out += fct sum over the orbits: the contribution sum_j A_rj B_jr of every representative r, summed over its
// orbit (A needs only the representatives' rows, B all rows)
void innerTraceWeyl(const Montgomery &F, const WeylAction &W, const SM &A, const SM &B, Poly &out,
                    uint64_t fct) {
    Acc &acc = scratchAcc();
    for (size_t rp = 0; rp < W.reps.size(); rp++) {
        const int i = W.reps[rp];
        for (auto &e : A.rows[i]) {
            const auto &rowj = B.rows[e.first];
            auto it = std::lower_bound(rowj.begin(), rowj.end(), i,
                                       [](const std::pair<int, Poly> &x, int vv) { return x.first < vv; });
            if (it == rowj.end() || it->first != i)
                continue;
            for (auto &x : e.second) {
                const uint64_t xf = F.mul(x.c, fct);
                for (auto &y : it->second) {
                    if (x.m & y.m)
                        continue;
                    u128 c = (u128)xf * y.c;
                    if (negSign(x.m, y.m))
                        c = lazyNeg(c, F.p);
                    acc.addProduct(x.m | y.m, c, F.p);
                }
            }
        }
        Poly t;
        acc.flush(F, t);
        weylOrbitSum(F, W, (int)rp, t, out);
    }
}

// tr(K^7) = sum_i sum_j (K^3 K)_ij (K^3)_ji has only the full mask: its coefficient, with a dense column
// table of K^3 (pw3 = K^3, hb = K flat)
uint64_t traceSeventh(const Montgomery &F, const SM &A, const FB &hb, const WeylAction *W = nullptr) {
    const MaskTables &MT = maskTables();
    const int n = A.n;
    const size_t W6 = MT.unrank[6].size();
    std::vector<std::vector<std::pair<int, const Poly *>>> col(n);
    for (int i = 0; i < n; i++)
        for (auto &e : A.rows[i])
            col[e.first].push_back({i, &e.second});
    static thread_local std::vector<uint64_t> Dn;
    if (Dn.size() < (size_t)n * W6)
        Dn.assign((size_t)n * W6, 0);
    uint64_t tot = 0;
    const int nrows = W ? (int)W->reps.size() : n;
    for (int ii = 0; ii < nrows; ii++) {
        const int i = W ? W->reps[ii] : ii;
        uint64_t rowTot = 0;
        for (auto &cj : col[i])
            for (auto &t : *cj.second)
                Dn[(size_t)cj.first * W6 + MT.rank[t.m]] = t.c;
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
                    u128 part = 0;
                    for (int32_t t = st[pc]; t < st[pc + 1]; t++) {
                        const FB::Entry &jc = hb.ent[t];
                        lazyAdd(part, (u128)jc.c * Dn[(size_t)jc.col * W6 + rz], F.p);
                    }
                    uint64_t v = F.mul(F.redc(part), x.c);
                    if (ng)
                        v = F.neg(v);
                    rowTot = F.add(rowTot, v);
                }
            }
        }
        for (auto &cj : col[i])
            for (auto &t : *cj.second)
                Dn[(size_t)cj.first * W6 + MT.rank[t.m]] = 0;
        if (!W)
            tot = F.add(tot, rowTot);
        else  // orbit sum: the full mask is fixed by every w, with the sign of w on it
            for (int g : W->gs[ii])
                tot = F.add(tot, weylMasks().sgn[g][kFull] > 0 ? rowTot : F.neg(rowTot));
    }
    return tot;
}

}  // namespace

KernelStatus effectiveAction(const Montgomery &F, const Mat &C, const std::vector<ATerm> &terms,
                             std::vector<Poly> &E) {
    const uint64_t p = F.p;
    E.assign(kMaxQ + 1, Poly());
    std::vector<std::vector<Poly>> src(4, std::vector<Poly>(kNH));
    std::vector<RawPoly> Eraw(kMaxQ + 1);
    std::vector<std::vector<RawPoly>> sraw(4, std::vector<RawPoly>(kNH));
    std::vector<std::vector<RawPoly>> draw(kNH, std::vector<RawPoly>(kNH));
    for (const auto &T : terms) {
        const int q = T.q;
        uint64_t c = T.c;
        std::vector<int> lo, hi;
        int leftHigh = 0, rightLow = 0;
        for (int i : T.idx) {
            const int side = i / kActionVars, j = i % kActionVars;
            if (j < kSingletons) {
                lo.push_back(j + side * kSingletons);
                rightLow += side;
            } else {
                hi.push_back(j - kSingletons + side * kOdd);
                leftHigh += 1 - side;
            }
        }
        if ((leftHigh * rightLow) & 1)
            c = F.neg(c);
        Mask key = 0;
        for (int j : lo)
            key |= (Mask)(1 << j);
        if (hi.empty()) {
            if (q <= kMaxQ)
                Eraw[q].push_back({key, c});
        } else if (hi.size() == 1) {
            if (q > 3)
                return KernelStatus::Shape;
            sraw[q][hi[0]].push_back({key, c});
        } else {
            if (!(q == 1 && lo.size() == 2 && hi.size() == 2))
                return KernelStatus::Shape;
            const int i = hi[0], j = hi[1];
            draw[i][j].push_back({key, c});
            draw[j][i].push_back({key, F.neg(c)});
        }
    }
    for (int q = 0; q <= kMaxQ; q++)
        mergeRaw(F, Eraw[q], E[q]);
    for (int q = 0; q < 4; q++)
        for (int i = 0; i < kNH; i++)
            mergeRaw(F, sraw[q][i], src[q][i]);
    // support S of Delta (high fermions in two-high terms); K = C_SS Delta_SS, tr(H^k) = tr(K^k)
    std::vector<int> Sidx;
    for (int k = 0; k < kNH; k++) {
        bool any = false;
        for (int j = 0; j < kNH && !any; j++)
            any = !draw[k][j].empty();
        if (any)
            Sidx.push_back(k);
    }
    const int s = (int)Sidx.size();
    SM Dl(s), K(s);
    Acc &acc = scratchAcc();
    {
        std::vector<std::vector<Poly>> dpoly(s, std::vector<Poly>(s));
        for (int a2 = 0; a2 < s; a2++)
            for (int b2 = 0; b2 < s; b2++)
                if (!draw[Sidx[a2]][Sidx[b2]].empty())
                    mergeRaw(F, draw[Sidx[a2]][Sidx[b2]], dpoly[a2][b2]);
        for (int a2 = 0; a2 < s; a2++)
            for (int b2 = 0; b2 < s; b2++)
                if (!dpoly[a2][b2].empty())
                    Dl.rows[a2].push_back({b2, dpoly[a2][b2]});
        for (int i = 0; i < s; i++)
            for (int j = 0; j < s; j++) {
                bool any = false;
                for (int k = 0; k < s; k++) {
                    const uint64_t ck = C[Sidx[i]][Sidx[k]];
                    if (ck && !dpoly[k][j].empty()) {
                        for (auto &x : dpoly[k][j])
                            acc.addProduct(x.m, (u128)x.c * ck, p);
                        any = true;
                    }
                }
                if (any) {
                    Poly pl;
                    acc.flush(F, pl);
                    if (!pl.empty())
                        K.rows[i].push_back({j, pl});
                }
            }
    }
    const uint64_t inv2 = inverse(F, fromSigned(F, 2));
    // x_a = C_(., S)^T s_a, v_b = C s_b, w = (v_b)_S
    std::vector<std::vector<Poly>> X(4, std::vector<Poly>(s));
    for (int a2 = 0; a2 < 4; a2++)
        for (int m = 0; m < s; m++) {
            const int col = Sidx[m];
            for (int i = 0; i < kNH; i++)
                if (C[i][col] && !src[a2][i].empty())
                    for (auto &x : src[a2][i])
                        acc.addProduct(x.m, (u128)x.c * C[i][col], p);
            acc.flush(F, X[a2][m]);
        }
    for (int b = 0; b < 4; b++) {
        if (b > kMaxQ)
            continue;
        std::vector<Poly> v(kNH);
        for (int i = 0; i < kNH; i++) {
            for (int j = 0; j < kNH; j++)
                if (C[i][j] && !src[b][j].empty())
                    for (auto &x : src[b][j])
                        acc.addProduct(x.m, (u128)x.c * C[i][j], p);
            acc.flush(F, v[i]);
        }
        for (int a2 = 0; a2 < 4; a2++) {
            if (a2 + b > kMaxQ)
                continue;
            for (int i = 0; i < kNH; i++)
                if (!src[a2][i].empty() && !v[i].empty())
                    addProduct(F, E[a2 + b], src[a2][i], v[i], inv2);
        }
        const int kmax = std::min(6, kMaxQ - b);
        std::vector<Poly> w(s);
        for (int m = 0; m < s; m++)
            w[m] = v[Sidx[m]];
        for (int k = 1; k <= kmax; k++) {
            const std::vector<Poly> zz = matvec(F, Dl, w);
            const uint64_t fct = (k & 1) ? F.neg(inv2) : inv2;
            for (int a2 = 0; a2 < 4; a2++) {
                if (a2 + b + k > kMaxQ)
                    continue;
                for (int m = 0; m < s; m++)
                    if (!X[a2][m].empty() && !zz[m].empty())
                        addProduct(F, E[a2 + b + k], X[a2][m], zz[m], fct);
            }
            if (k < kmax)
                w = matvec(F, K, w);
        }
    }
    // traces: sum_k (-1)^(k+1) tr(K^k) / (2k)
    {
        const int kmax = std::min(7, kMaxQ);
        if (gWeyl) {
            // rows of K^2, K^3 only for the orbit representatives, the other rows by the signed permutation
            const WeylAction W = weylOnSupport(Sidx);
            const FB hb = flatten(K);
            SM Krep(s);
            for (int r : W.reps)
                Krep.rows[r] = K.rows[r];
            SM p2rep(s), p3rep(s);
            {
                p2rep = matmulH(F, Krep, hb);
                p3rep = matmulH(F, p2rep, hb);
            }
            const SM p2 = weylExpand(F, W, p2rep), p3 = weylExpand(F, W, p3rep);
            const SM *pw[4] = {nullptr, &K, &p2, &p3};
            for (int k = 1; k <= kmax; k++) {
                uint64_t fct = inverse(F, fromSigned(F, 2 * k));
                if ((k + 1) & 1)  // k even
                    fct = F.neg(fct);
                if (k == 1) {
                    for (int i = 0; i < s; i++)
                        for (auto &e : K.rows[i])
                            if (e.first == i)
                                addScaled(F, E[1], e.second, fct);
                    continue;
                }
                if (k == 7) {
                    const uint64_t tot = traceSeventh(F, p3, hb, &W);
                    const Poly one = {{kFull, F.mul(tot, fct)}};
                    if (one[0].c)
                        addScaled(F, E[7], one, F.one);
                    continue;
                }
                innerTraceWeyl(F, W, *pw[(k + 1) / 2], *pw[k / 2], E[k], fct);
            }
            return KernelStatus::Ok;
        }
        std::vector<SM> pw(5, SM(s));
        pw[1] = K;
        const int need = kmax <= 2 ? 1 : (kmax <= 4 ? 2 : 3);  // K^4 never materialized: tr(K^7) direct
        const FB hb = flatten(K);
        {
            for (int k = 2; k <= need; k++)
                pw[k] = matmulH(F, pw[k - 1], hb);
        }
        for (int k = 1; k <= kmax; k++) {
            uint64_t fct = inverse(F, fromSigned(F, 2 * k));
            if ((k + 1) & 1)  // k even
                fct = F.neg(fct);
            if (k == 1) {
                for (int i = 0; i < s; i++)
                    for (auto &e : K.rows[i])
                        if (e.first == i)
                            addScaled(F, E[1], e.second, fct);
                continue;
            }
            if (k == 7) {
                const uint64_t tot = traceSeventh(F, pw[3], hb);
                const Poly one = {{kFull, F.mul(tot, fct)}};
                if (one[0].c)
                    addScaled(F, E[7], one, F.one);
                continue;
            }
            innerTrace(F, pw[(k + 1) / 2], pw[k / 2], E[k], fct);
        }
    }
    return KernelStatus::Ok;
}

}  // namespace pplus7
