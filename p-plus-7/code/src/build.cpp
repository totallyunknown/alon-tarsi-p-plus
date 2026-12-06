// Point build of the evaluator: GP, GQ and the action terms at (z, radii) modulo p (build.h).
#include "build.h"

#include <unordered_map>

namespace pplus7 {

namespace {

typedef std::unordered_map<M256, uint64_t, M256Hash> P256;  // polynomial in the action variables

inline bool disjoint(const M256 &a, const M256 &b) {
    return !((a.w[0] & b.w[0]) | (a.w[1] & b.w[1]) | (a.w[2] & b.w[2]) | (a.w[3] & b.w[3]));
}
inline M256 unite(const M256 &a, const M256 &b) {
    M256 r;
    for (int k = 0; k < 4; k++)
        r.w[k] = a.w[k] | b.w[k];
    return r;
}
// parity of #{(x in I, y in J): y < x}
inline bool oddSign(const M256 &I, const M256 &J) {
    int cw[4];
    cw[0] = 0;
    for (int k = 1; k < 4; k++)
        cw[k] = cw[k - 1] + __builtin_popcountll(J.w[k - 1]);
    int inv = 0;
    for (int k = 0; k < 4; k++) {
        uint64_t x = I.w[k];
        while (x) {
            const int b = __builtin_ctzll(x);
            x &= x - 1;
            inv += cw[k] + __builtin_popcountll(J.w[k] & ((1ull << b) - 1));
        }
    }
    return inv & 1;
}
inline void addTo(const Montgomery &F, P256 &out, const M256 &m, uint64_t c) {
    auto it = out.find(m);
    if (it == out.end()) {
        if (c)
            out.emplace(m, c);
        return;
    }
    const uint64_t v = F.add(it->second, c);
    if (v)
        it->second = v;
    else
        out.erase(it);
}
// out += f a b
void addProduct256(const Montgomery &F, P256 &out, const P256 &a, const P256 &b, uint64_t f) {
    for (auto &x : a) {
        const uint64_t xf = F.mul(x.second, f);
        for (auto &y : b) {
            if (!disjoint(x.first, y.first))
                continue;
            uint64_t c = F.mul(xf, y.second);
            if (oddSign(x.first, y.first))
                c = F.neg(c);
            addTo(F, out, unite(x.first, y.first), c);
        }
    }
}
// prod_j r_j^e_j from the power table rp[j * 64 + k] = r_j^k
inline uint64_t radiusPower(const Montgomery &F, const uint64_t *rp, const int *e) {
    uint64_t v = F.one;
    for (int j = 0; j < kRadii; j++)
        v = F.mul(v, rp[j * kMaxExponent + e[j]]);
    return v;
}

}  // namespace

PrimeTemplate::PrimeTemplate(const Montgomery &F, const Template &T_) : T(&T_) {
    for (int side = 0; side < 2; side++) {
        for (auto &b : T->xb[side])
            xb[side].push_back(fromSigned(F, b.c));
        for (auto &x : T->xf[side])
            xf[side].push_back(fromSigned(F, x.c));
    }
    for (auto &r : T->rows)
        rows.push_back(fromSigned(F, r.c));
}

BuildStatus buildPoint(const Montgomery &F, const PrimeTemplate &PT, uint64_t z, const uint64_t *rad, Mat &GP,
                       Mat &GQ, std::vector<ATerm> &terms) {
    const Template &T = *PT.T;
    const uint64_t p = F.p;
    uint64_t rp[kRadii * kMaxExponent];
    for (int j = 0; j < kRadii; j++) {
        rp[j * kMaxExponent] = F.one;
        for (int k = 1; k < kMaxExponent; k++)
            rp[j * kMaxExponent + k] = F.mul(rp[j * kMaxExponent + k - 1], rad[j]);
    }
    std::vector<std::vector<uint64_t>> K[2];
    std::vector<uint64_t> l[2];
    Mat *G[2] = {&GP, &GQ};
    for (int side = 0; side < 2; side++) {
        K[side].assign(kHighEven, std::vector<uint64_t>(kHighEven, 0));
        l[side].assign(kHighEven, 0);
        G[side]->assign(kOdd, std::vector<uint64_t>(kOdd, 0));
        for (size_t t = 0; t < T.xb[side].size(); t++) {
            const ExtB &b = T.xb[side][t];
            const uint64_t c = F.mul(PT.xb[side][t], radiusPower(F, rp, b.e));
            if (!c)
                continue;
            if (b.kind == 1)
                l[side][b.i] = F.add(l[side][b.i], c);
            else if (b.kind == 2) {
                K[side][b.i][b.j] = F.add(K[side][b.i][b.j], c);
                K[side][b.j][b.i] = K[side][b.i][b.j];
            }
        }
        Mat &M = *G[side];
        for (size_t t = 0; t < T.xf[side].size(); t++) {
            const ExtF &x = T.xf[side][t];
            const uint64_t c = F.mul(PT.xf[side][t], radiusPower(F, rp, x.e));
            M[x.i][x.j] = F.add(M[x.i][x.j], c);
            M[x.j][x.i] = F.neg(M[x.i][x.j]);
        }
    }
    const uint64_t b = F.add(F.one, F.mul(fromSigned(F, 36), z));
    if (!isUnit(F, b))
        return BuildStatus::ZeroDenominator;
    const uint64_t ib = inverse(F, b);
    // Sigma
    const int NS = 2 * kHighEven;
    std::vector<std::vector<uint64_t>> Sg(NS, std::vector<uint64_t>(NS, 0));
    for (int i = 0; i < kHighEven; i++)
        for (int j = 0; j < kHighEven; j++) {
            Sg[i][j] = F.mul(F.mul(z, K[1][i][j]), ib);
            Sg[kHighEven + i][kHighEven + j] = F.mul(K[0][i][j], ib);
        }
    for (int i = 0; i < kHighEven; i++) {
        const uint64_t v = T.highPop[i] == 4 ? ib : F.one;
        Sg[i][kHighEven + i] = v;
        Sg[kHighEven + i][i] = v;
    }
    std::vector<uint64_t> zl1(kHighEven), nu(NS), eta(NS);
    for (int j = 0; j < kHighEven; j++)
        zl1[j] = F.mul(z, l[1][j]);
    for (int i = 0; i < NS; i++) {
        u128 s = 0, t = 0;
        for (int j = 0; j < kHighEven; j++) {
            lazyAdd(s, (u128)Sg[i][j] * l[0][j], p);
            lazyAdd(t, (u128)Sg[i][kHighEven + j] * zl1[j], p);
        }
        nu[i] = F.redc(s);
        eta[i] = F.redc(t);
    }
    std::vector<P256> action(10);
    std::vector<std::vector<P256>> grads(5, std::vector<P256>(NS));
    const uint64_t minusOne = F.neg(F.one);
    for (size_t t = 0; t < T.rows.size(); t++) {
        const RowT &r = T.rows[t];
        uint64_t val = F.mul(PT.rows[t], radiusPower(F, rp, r.e));
        if (r.side)
            val = F.mul(F.mul(val, z), r.zsgn < 0 ? minusOne : F.one);
        if (!val)
            continue;
        addTo(F, action[r.power], r.key, r.big >= 0 ? F.mul(val, nu[r.big]) : val);
        if (r.big >= 0)
            addTo(F, grads[r.power][r.big], r.key, val);
    }
    const uint64_t half = inverse(F, fromSigned(F, 2));
    for (int a = 0; a < 5; a++) {
        for (int i = 0; i < NS; i++)
            for (auto &x : grads[a][i])
                addTo(F, action[a + 1], x.first, F.mul(eta[i], x.second));
        for (int b0 = 0; b0 < 5; b0++)
            for (int i = 0; i < NS; i++) {
                if (grads[a][i].empty())
                    continue;
                for (int j = 0; j < NS; j++)
                    if (Sg[i][j] && !grads[b0][j].empty())
                        addProduct256(F, action[a + b0 + 1], grads[a][i], grads[b0][j],
                                      F.mul(half, Sg[i][j]));
            }
    }
    for (int q = 5; q < 10; q++)
        if (!action[q].empty())
            return BuildStatus::HighOrder;
    terms.clear();
    for (int q = 0; q < 5; q++)
        for (auto &x : action[q]) {
            ATerm A;
            A.q = q;
            A.c = x.second;
            for (int k = 0; k < 4; k++) {
                uint64_t w = x.first.w[k];
                while (w) {
                    const int bt = __builtin_ctzll(w);
                    w &= w - 1;
                    A.idx.push_back((uint8_t)(k * 64 + bt));
                }
            }
            terms.push_back(A);
        }
    return BuildStatus::Ok;
}

}  // namespace pplus7
