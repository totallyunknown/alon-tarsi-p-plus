// Sparse Grassmann matrices of the fermion step: flat two-form matrices, A K and A v (sparse.h).
#include "sparse.h"

namespace pplus7 {

FB flatten(const SM &H) {
    const MaskTables &MT = maskTables();
    FB f;
    f.n = H.n;
    f.nz.assign(2 * H.n, 0);
    f.start.assign((size_t)H.n * 92 + 1, 0);
    std::vector<std::vector<FB::Entry>> tmp(92);
    for (int k = 0; k < H.n; k++) {
        for (auto &t : tmp)
            t.clear();
        for (auto &e : H.rows[k])
            for (auto &t : e.second)
                tmp[MT.pairId[t.m]].push_back({e.first, t.c});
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

SM matmulH(const Montgomery &F, const SM &A, const FB &B) {
    const MaskTables &MT = maskTables();
    const uint64_t p = F.p;
    const int n = A.n;
    SM out(n);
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
    if (acc.size() < (size_t)n * W) {
        acc.assign((size_t)n * W, 0);
        on.assign((size_t)n * W, 0);
    }
    if ((int)tj.size() < n)
        tj.resize(n);
    u128 *accp = acc.data();
    uint8_t *onp = on.data();
    for (int i = 0; i < n; i++) {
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
                        const FB::Entry &jc = B.ent[t];
                        u128 c = (u128)x.c * jc.c;
                        if (ng)
                            c = lazyNeg(c, p);
                        const size_t idx = (size_t)jc.col * W + rk;
                        if (!onp[idx]) {
                            onp[idx] = 1;
                            tj[jc.col].push_back(rk);
                        }
                        lazyAdd(accp[idx], c, p);
                    }
                }
            }
        }
        auto &row = out.rows[i];
        for (int j = 0; j < n; j++) {
            auto &lst = tj[j];
            if (lst.empty())
                continue;
            Poly cur;
            cur.reserve(lst.size());
            const size_t base = (size_t)j * W;
            for (uint32_t rk : lst) {
                const uint64_t c = F.redc(accp[base + rk]);
                accp[base + rk] = 0;
                onp[base + rk] = 0;
                if (c)
                    cur.push_back({MT.unrank[so][rk], c});
            }
            lst.clear();
            if (!cur.empty())
                row.push_back({j, std::move(cur)});
        }
    }
    return out;
}

std::vector<Poly> matvec(const Montgomery &F, const SM &A, const std::vector<Poly> &v) {
    std::vector<Poly> out(A.n);
    Acc &acc = scratchAcc();
    for (int i = 0; i < A.n; i++) {
        for (auto &e : A.rows[i]) {
            const Poly &a = e.second, &b = v[e.first];
            if (b.empty())
                continue;
            for (auto &x : a)
                for (auto &y : b) {
                    if (x.m & y.m)
                        continue;
                    u128 c = (u128)x.c * y.c;
                    if (negSign(x.m, y.m))
                        c = lazyNeg(c, F.p);
                    acc.addProduct(x.m | y.m, c, F.p);
                }
        }
        acc.flush(F, out[i]);
    }
    return out;
}

}  // namespace pplus7
