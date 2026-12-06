// Grassmann algebra of the singletons: mask tables, dense accumulator, products of polynomials (grassmann.h).
#include "grassmann.h"

namespace pplus7 {

namespace {
MaskTables buildTables() {
    MaskTables T;
    T.rank.assign(1 << kLow, 0);
    for (int m = 0; m < (1 << kLow); m++) {
        const int s = __builtin_popcount(m);
        T.rank[m] = (int)T.unrank[s].size();
        T.unrank[s].push_back((Mask)m);
    }
    T.pairId.assign(1 << kLow, 0);
    int c = 0;
    for (int a = 0; a < kLow; a++)
        for (int b = a + 1; b < kLow; b++) {
            T.pairMask[c] = (Mask)((1 << a) | (1 << b));
            T.pairId[T.pairMask[c]] = c;
            c++;
        }
    T.disj0.assign(1 << kLow, 0);
    T.disj1.assign(1 << kLow, 0);
    for (int m = 0; m < (1 << kLow); m++)
        for (int pc = 0; pc < kPairs; pc++)
            if (!(T.pairMask[pc] & m)) {
                if (pc < 64)
                    T.disj0[m] |= 1ull << pc;
                else
                    T.disj1[m] |= 1ull << (pc - 64);
            }
    for (int s = 0; s <= 12; s += 2) {
        const size_t W = T.unrank[s].size();
        T.tbl[s].assign(W * kPairs, 0);
        for (size_t r = 0; r < W; r++) {
            const Mask m = T.unrank[s][r];
            for (int pc = 0; pc < kPairs; pc++) {
                const Mask y = T.pairMask[pc];
                T.tbl[s][r * kPairs + pc] =
                    (m & y) ? 0xFFFFFFFFu : (uint32_t)T.rank[m | y] | ((uint32_t)negSign(m, y) << 31);
            }
        }
    }
    const size_t W6 = T.unrank[6].size();
    T.tb7.assign(W6 * kPairs, 0);
    for (size_t r = 0; r < W6; r++) {
        const Mask m = T.unrank[6][r];
        for (int pc = 0; pc < kPairs; pc++) {
            const Mask y = T.pairMask[pc];
            if (m & y) {
                T.tb7[r * kPairs + pc] = 0xFFFFFFFFu;
                continue;
            }
            const Mask xy = m | y, zc = kFull ^ xy;
            T.tb7[r * kPairs + pc] =
                (uint32_t)T.rank[zc] | ((uint32_t)(negSign(m, y) ^ negSign(xy, zc)) << 31);
        }
    }
    return T;
}
}  // namespace

const MaskTables &maskTables() {
    static const MaskTables tables = buildTables();
    return tables;
}

void Acc::flush(const Montgomery &F, Poly &out) {
    for (auto &t : out)
        addValue(t.m, t.c, F.p);
    out.clear();
    for (Mask m : touched) {
        const uint64_t c = F.redc(v[m]);
        if (c)
            out.push_back({m, c});
        v[m] = 0;
        on[m] = 0;
    }
    touched.clear();
}

Acc &scratchAcc() {
    static thread_local Acc acc;
    return acc;
}

void addProduct(const Montgomery &F, Poly &out, const Poly &a, const Poly &b, uint64_t f) {
    if (a.empty() || b.empty() || f == 0)
        return;
    Acc &acc = scratchAcc();
    for (auto &x : a) {
        const uint64_t xf = f == F.one ? x.c : F.mul(x.c, f);
        for (auto &y : b) {
            if (x.m & y.m)
                continue;
            u128 t = (u128)xf * y.c;
            if (negSign(x.m, y.m))
                t = lazyNeg(t, F.p);
            acc.addProduct(x.m | y.m, t, F.p);
        }
    }
    acc.flush(F, out);
}

void addScaled(const Montgomery &F, Poly &out, const Poly &a, uint64_t f) {
    if (a.empty() || f == 0)
        return;
    Acc &acc = scratchAcc();
    for (auto &x : a)
        acc.addProduct(x.m, (u128)x.c * f, F.p);
    acc.flush(F, out);
}

}  // namespace pplus7
