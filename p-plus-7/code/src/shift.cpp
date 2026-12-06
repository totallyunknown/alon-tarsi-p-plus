// Exponential of the effective action and the point formula (A.3) (kernel.h).
#include "kernel.h"

namespace pplus7 {

void markedShiftSum(const Montgomery &F, uint64_t z, uint64_t pf, const std::vector<Poly> &E,
                    uint64_t *Cout) {
    // exponential: sum_(j <= 7) E^j / j!, graded by the order in z
    std::vector<Poly> out(kMaxQ + 1), pw(kMaxQ + 1);
    out[0] = {{0, F.one}};
    pw[0] = {{0, F.one}};
    uint64_t fact = F.one;
    for (int j = 1; j <= kSingletons; j++) {
        std::vector<Poly> nw(kMaxQ + 1);
        for (int a = 0; a <= kMaxQ; a++)
            for (int b = 0; b + a <= kMaxQ; b++)
                if (!pw[a].empty() && !E[b].empty())
                    addProduct(F, nw[a + b], pw[a], E[b], F.one);
        pw = nw;
        fact = F.mul(fact, fromSigned(F, j));
        const uint64_t ifact = inverse(F, fact);
        for (int q = 0; q <= kMaxQ; q++)
            addScaled(F, out[q], pw[q], ifact);
    }
    // marked shifts
    const uint64_t omega = F.sub(F.one, F.mul(fromSigned(F, 720), z));
    const uint64_t b14 = power(F, F.add(F.one, F.mul(fromSigned(F, 36), z)), 14);
    for (int d = 0; d <= kSingletons; d++) {
        uint64_t value = 0;
        for (int sel = 0; sel < (1 << kSingletons); sel++) {
            const int size = __builtin_popcount(sel);
            if (size < d)
                continue;
            Mask mask = 0;
            for (int i = 0; i < kSingletons; i++)
                if (sel >> i & 1)
                    mask |= (Mask)((1 << i) | (1 << (kSingletons + i)));
            const int q = size - d;
            uint64_t c = 0;
            for (auto &x : out[q])
                if (x.m == mask) {
                    c = x.c;
                    break;
                }
            if ((size * (size - 1) / 2) & 1)
                c = F.neg(c);
            value = F.add(value, F.mul(power(F, omega, kSingletons - size), c));
        }
        Cout[d] = F.from(F.mul(F.mul(value, b14), pf));
    }
}

KernelStatus kernel(const Montgomery &F, uint64_t z, const Mat &GP, const Mat &GQ,
                    const std::vector<ATerm> &terms, uint64_t *Cout) {
    // overlap M = [[GP, I], [-I, -z GQ]]
    const int h = kNH / 2;
    Mat M(kNH, std::vector<uint64_t>(kNH, 0));
    for (int i = 0; i < h; i++)
        for (int j = 0; j < h; j++) {
            M[i][j] = GP[i][j];
            M[h + i][h + j] = F.neg(F.mul(z, GQ[i][j]));
        }
    for (int i = 0; i < h; i++) {
        M[i][h + i] = F.one;
        M[h + i][i] = F.neg(F.one);
    }
    Mat C;
    if (!invertMatrix(F, M, C))
        return KernelStatus::Singular;
    const uint64_t pf = pfaffian(F, M);
    if (!isUnit(F, pf))
        return KernelStatus::Singular;
    std::vector<Poly> E;
    const KernelStatus st = effectiveAction(F, C, terms, E);
    if (st != KernelStatus::Ok)
        return st;
    markedShiftSum(F, z, pf, E, Cout);
    return KernelStatus::Ok;
}

}  // namespace pplus7
