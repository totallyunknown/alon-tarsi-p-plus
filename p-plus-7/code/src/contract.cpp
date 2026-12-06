// The functional W_p of Theorem 3.13 on elementary blocks t^(d+q) u^q T^[d] e^gamma (Section A.3):
//   W_p(mu) = sum_{j=0}^{p-1} (-1)^j j! 5040^(p-1-j) [z^(8+j)] H_mu - (5040^7/7) [z^0] H_mu  (mod p),
// with the integral series H_mu of Lemma 3.12 in the block form of Section A.3 (blocks with a = d + q >= b = q, so the
// sign (-1)^max(b-a,0) is 1; s = ceil(d/2), and deg = g_1 + 2 g_2 + 3 g_3 + 4 g_4 replaces |alpha| + 4 floor(d/2)):
//   H_mu = sum_{j,l,q} (-1)^j 6^l G_q(d+2j, 49+d+2j+l, 28+deg+4(s+j)+2l) M(gamma,s+j,l)/(j!(j+d)!l!) z^(M+j+l+q),
// M(gamma, k, l) = Z_4 R_4(e_1^g1 e_2^(g2+l) e_3^g3 e_4^(g4+k)), which is (3.10) with M(alpha, d+j, l).
// The radial weights W are computed modulo p^3 (Proposition A.7), the factorials are split as p^e times a unit
// (Lemma A.8), and W / p^e is checked to be integral for every block. Also S_N mod p for N = 0..8 (control (a) of
// Section A.4.4). The prime is given at run time (p^3 < 2^63, so p < 2^21).
#include "family.h"

#include <atomic>
#include <map>
#include <stdexcept>
#include <thread>
#include <tuple>
#include <unordered_map>

namespace pplus7 {

namespace {
typedef long long i64;
typedef __int128 i128;
const i64 kZ4 = 3009871872000LL;  // Z_4 (Part I, Lemma 4.3)

struct Ring {  // Z / p^3
    i64 p, P3;
    explicit Ring(i64 p_) : p(p_), P3(p_ * p_ * p_) {}
    i64 mm(i64 a, i64 b) const { return (i64)((i128)a * b % P3); }
    i64 md(i64 x) const {
        x %= P3;
        return x < 0 ? x + P3 : x;
    }
    i64 inv(i64 a) const {
        i64 r0 = P3, r1 = md(a), s0 = 0, s1 = 1;
        while (r1) {
            const i64 q = r0 / r1;
            i64 t = r0 - q * r1;
            r0 = r1, r1 = t;
            t = s0 - q * s1;
            s0 = s1, s1 = t;
        }
        if (r0 != 1)
            throw std::runtime_error("pplus7 contract: not invertible modulo p^3");
        return md(s0);
    }
};

struct Factorials {  // n! = FU[n] p^FV[n] with FU a unit, n <= nmax
    std::vector<i64> FU, FUI;
    std::vector<int> FV;
    Factorials(const Ring &Rg, int nmax) : FU(nmax + 1), FUI(nmax + 1), FV(nmax + 1) {
        FU[0] = 1, FV[0] = 0;
        for (int n = 1; n <= nmax; n++) {
            int t = n, v = 0;
            while (t % Rg.p == 0)
                t /= (int)Rg.p, v++;
            FU[n] = Rg.mm(FU[n - 1], t);
            FV[n] = FV[n - 1] + v;
        }
        for (int n = 0; n <= nmax; n++)
            FUI[n] = Rg.inv(FU[n]);
    }
};

// radial moments R_4(e1^a e2^b e3^c e4^s) = C_s (4s + 28 + 2b + 3c) ... (4s + 27 + 2b + 3c + a) H_s(b, c) mod
// p^3 by the recursion of Proposition A.7, memoized per thread
struct Moment {
    const Ring &Rg;
    std::unordered_map<unsigned long long, i64> memoH;
    std::unordered_map<int, i64> memoC;
    i64 i2, i6;
    explicit Moment(const Ring &R) : Rg(R), i2(R.inv(2)), i6(R.inv(6)) {}
    i64 C(int s) {
        auto it = memoC.find(s);
        if (it != memoC.end())
            return it->second;
        i64 v = 1;
        for (int i = 0; i < 4; i++)
            for (int k = 2 * i + 1; k <= s + 2 * i; k++)
                v = Rg.mm(v, k);
        return memoC[s] = v;
    }
    i64 H(int s, int b, int c) {
        if (b == 0 && c == 0)
            return 1;
        const unsigned long long key =
            ((unsigned long long)s << 40) | ((unsigned long long)b << 20) | (unsigned)c;
        auto it = memoH.find(key);
        if (it != memoH.end())
            return it->second;
        i64 B = 1;
        for (int i = 0; i < 4; i++)
            B = Rg.mm(B, s + 2 * i + 1);
        i64 value;
        if (b) {
            value = Rg.mm(Rg.mm(3 * s + 14 + b + 2 * c, 4 * s + 26 + 2 * b + 3 * c), H(s, b - 1, c));
            if (b >= 2)
                value = Rg.md(value + Rg.mm(3 * (b - 1), H(s, b - 2, c + 1)));
            if (c && B)
                value = Rg.md(value + Rg.mm(Rg.mm(4 * c, B), H(s + 1, b - 1, c - 1)));
            value = Rg.mm(value, i2);
        } else {
            value =
                Rg.mm(Rg.mm(Rg.mm(2 * s + c + 5, 3 * s + 2 * c + 13), 4 * s + 3 * c + 25), H(s, 0, c - 1));
            if (c >= 2 && B)
                value = Rg.md(value +
                              Rg.mm(Rg.mm(Rg.mm(2 * (c - 1), B), 16 * s + 11 * c + 88), H(s + 1, 0, c - 2)));
            value = Rg.mm(value, i6);
        }
        return memoH[key] = value;
    }
    i64 moment(int a, int b, int c, int s) {
        const i64 f = C(s);
        if (!f)
            return 0;
        i64 v = f;
        for (int i = 0; i < a; i++)
            v = Rg.mm(v, 4 * s + 28 + 2 * b + 3 * c + i);
        return Rg.mm(v, H(s, b, c));
    }
};

// g-table for (N, d, M, deg): g[j][l] = (-1)^j 6^l sum_v 5040^v W_N(j, d, l, v) G_(R-v)(D, B, H), the factors
// of S_N (control (a) of Section A.4.4) by (3.10) that do not depend on alpha (G_q as in Section 3.7, W_N(j, d, l, v) = (N!)^2 /
// (j! (j + d)! l! v!))
struct GTab {
    int top = -1;
    std::vector<std::vector<i64>> g;
};
void seriesMulLin(const Ring &Rg, std::vector<i64> &g, i64 c) {  // *(1 + cz)
    for (int n = (int)g.size() - 1; n >= 1; n--)
        g[n] = Rg.md(g[n] + Rg.mm(c, g[n - 1]));
}
void seriesDivLin(const Ring &Rg, std::vector<i64> &g, i64 c) {  // /(1 + cz)
    for (size_t n = 1; n < g.size(); n++)
        g[n] = Rg.md(g[n] - Rg.mm(c, g[n - 1]));
}
GTab makeGTab(const Ring &Rg, const Factorials &Fc, int N, int d, int M, int deg) {
    GTab T;
    T.top = N - M;
    if (T.top < 0)
        return T;
    const int top = T.top, s = (d + 1) / 2;
    T.g.assign(top + 1, std::vector<i64>());
    std::vector<i64> G0(top + 1, 0);
    G0[0] = 1;
    for (int k = 0; k < d; k++)
        seriesMulLin(Rg, G0, -72);
    for (int k = 0; k < 49 + d; k++)
        seriesDivLin(Rg, G0, 36);
    for (int k = 0; k < 28 + deg + 4 * s; k++)
        seriesDivLin(Rg, G0, 120);
    std::vector<i64> p5040(top + 1), p6(top + 1);
    p5040[0] = p6[0] = 1;
    for (int i = 1; i <= top; i++) {
        p5040[i] = Rg.mm(p5040[i - 1], 5040);
        p6[i] = Rg.mm(p6[i - 1], 6);
    }
    // W_N(j, d, l, v) = U(j, l) p^(base(j, l) - FV[v]) FUI[v] with U = FU[N]^2 / (FU[j] FU[j+d] FU[l]) and
    // FV[v] in {0, 1} (v <= N < 2p): the v-sum splits into v < p and v >= p, each with one product per term
    std::vector<i64> av(top + 1);
    for (int v = 0; v <= top; v++)
        av[v] = Rg.mm(p5040[v], Fc.FUI[v]);
    const i64 FN2 = Rg.mm(Fc.FU[N], Fc.FU[N]);
    for (int j = 0; j <= top; j++) {
        if (j) {
            seriesMulLin(Rg, G0, -72);
            seriesMulLin(Rg, G0, -72);
            for (int k = 0; k < 2; k++)
                seriesDivLin(Rg, G0, 36);
            for (int k = 0; k < 4; k++)
                seriesDivLin(Rg, G0, 120);
        }
        std::vector<i64> G = G0;
        T.g[j].assign(top - j + 1, 0);
        for (int l = 0; l <= top - j; l++) {
            if (l) {
                seriesDivLin(Rg, G, 36);
                seriesDivLin(Rg, G, 120);
                seriesDivLin(Rg, G, 120);
            }
            const int R = top - j - l;
            const int base = 2 * Fc.FV[N] - Fc.FV[j] - Fc.FV[j + d] - Fc.FV[l];
            i64 acc = 0;
            for (int part = 0; part < 2; part++) {  // v < p (valuation base), v >= p (base - 1)
                const int e = base - part, lo = part ? (int)Rg.p : 0,
                          hi = part ? R : std::min(R, (int)Rg.p - 1);
                if (lo > hi || e >= 3)
                    continue;
                if (e < 0)
                    throw std::runtime_error("pplus7 contract: negative valuation");
                i64 s = 0;
                for (int v = lo; v <= hi; v++)
                    s = Rg.md(s + Rg.mm(av[v], G[R - v]));
                for (int k = 0; k < e; k++)
                    s = Rg.mm(s, Rg.p);
                acc = Rg.md(acc + s);
            }
            acc = Rg.mm(acc, Rg.mm(FN2, Rg.mm(Rg.mm(Fc.FUI[j], Fc.FUI[j + d]), Fc.FUI[l])));
            acc = Rg.mm(acc, p6[l]);
            if (j & 1)
                acc = Rg.md(-acc);
            T.g[j][l] = acc;
        }
    }
    return T;
}
// The tables of W_p for one (d, deg) and all M at once. For fixed (j, l) the q-sum is the pairing of the
// coefficient vector Ws(n) = (-1)^(n-8) (n-8)! 5040^(p-1-(n-8)) (8 <= n <= N = p + 7) with z^(M+j+l) G_(j,l):
// F(t) = sum_n Ws(n) [z^(n-t)] G_(j,l). Multiplying G by (1 + cz) maps F(t) to F(t) + c F(t+1), dividing maps it
// to F'(t) = F(t) - c F'(t+1); so F follows G through the same updates as in makeGTabsShared. Entry w[j][l] =
// (-1)^j 6^l F(M+j+l) / (unit parts of j! (j+d)! l!) modulo p; the p-power of j! (j+d)! l! is applied per block.
struct WTab {
    int top = -1;
    std::vector<std::vector<i64>> w;
};
i64 powModP(i64 b, i64 e, i64 p) {
    i64 r = 1;
    b %= p;
    if (b < 0)
        b += p;
    while (e) {
        if (e & 1)
            r = r * b % p;
        b = b * b % p;
        e >>= 1;
    }
    return r;
}
std::vector<WTab> makeWTabsShared(const Ring &Rg, const Factorials &Fc, int N, int d, int deg,
                                  const std::vector<int> &Ms) {
    const i64 p = Rg.p;
    auto mp = [p](i64 x) {
        x %= p;
        return x < 0 ? x + p : x;
    };
    std::vector<WTab> out(Ms.size());
    int topmax = -1;
    for (size_t t = 0; t < Ms.size(); t++) {
        out[t].top = N - Ms[t];
        if (out[t].top >= 0) {
            out[t].w.assign(out[t].top + 1, std::vector<i64>());
            for (int j = 0; j <= out[t].top; j++)
                out[t].w[j].assign(out[t].top - j + 1, 0);
        }
        topmax = std::max(topmax, out[t].top);
    }
    if (topmax < 0)
        return out;
    const int s = (d + 1) / 2;
    std::vector<i64> G0(N + 1, 0);
    G0[0] = 1;
    auto mulLin = [&](std::vector<i64> &g, i64 c) {
        for (int n = (int)g.size() - 1; n >= 1; n--)
            g[n] = mp(g[n] + c * g[n - 1]);
    };
    auto divLin = [&](std::vector<i64> &g, i64 c) {
        for (size_t n = 1; n < g.size(); n++)
            g[n] = mp(g[n] - c * g[n - 1]);
    };
    for (int k = 0; k < d; k++)
        mulLin(G0, -72);
    for (int k = 0; k < 49 + d; k++)
        divLin(G0, 36);
    for (int k = 0; k < 28 + deg + 4 * s; k++)
        divLin(G0, 120);
    std::vector<i64> Ws(N + 2, 0);
    {
        i64 f = 1;
        for (int jj = 0; jj <= N - 8; jj++) {
            if (jj)
                f = f * jj % p;
            const i64 w = f * powModP(5040, p - 1 - jj, p) % p;
            Ws[8 + jj] = (jj & 1) ? mp(-w) : w;
        }
    }
    std::vector<i64> F0(N + 2, 0), F;
    for (int t = 0; t <= N; t++) {
        i64 a = 0;
        for (int n = std::max(t, 8); n <= N; n++)
            a = (a + Ws[n] * G0[n - t]) % p;
        F0[t] = a;
    }
    auto dmul = [&](std::vector<i64> &G, int lo, i64 c) {  // G -> G (1 + cz), dual
        for (int t = lo; t <= N; t++)
            G[t] = mp(G[t] + c * G[t + 1]);
    };
    auto ddiv = [&](std::vector<i64> &G, int lo, i64 c) {  // G -> G / (1 + cz), dual
        for (int t = N; t >= lo; t--)
            G[t] = mp(G[t] - c * G[t + 1]);
    };
    for (int j = 0; j <= topmax; j++) {
        if (j) {
            dmul(F0, j, -72);
            dmul(F0, j, -72);
            for (int k = 0; k < 2; k++)
                ddiv(F0, j, 36);
            for (int k = 0; k < 4; k++)
                ddiv(F0, j, 120);
        }
        F = F0;
        i64 p6 = 1;
        for (int l = 0; l <= topmax - j; l++) {
            if (l) {
                ddiv(F, j + l, 36);
                ddiv(F, j + l, 120);
                ddiv(F, j + l, 120);
                p6 = p6 * 6 % p;
            }
            i64 U = (Fc.FUI[j] % p) * (Fc.FUI[j + d] % p) % p * (Fc.FUI[l] % p) % p * p6 % p;
            if (j & 1)
                U = mp(-U);
            for (auto &T : out) {
                if (T.top - j - l < 0)
                    continue;
                const int M = N - T.top;
                T.w[j][l] = U * F[M + j + l] % p;
            }
        }
    }
    return out;
}
i64 dotg(const Ring &Rg, const GTab &T, const std::vector<std::vector<i64>> &Wt) {
    if (T.top < 0)
        return 0;
    i64 acc = 0;
    for (int j = 0; j <= T.top; j++)
        for (int l = 0; l <= T.top - j; l++)
            acc = Rg.md(acc + Rg.mm(T.g[j][l], Wt[j][l]));
    return acc;
}
}  // namespace

SectorContraction contractSector(uint32_t pp, const std::vector<FamilyBlock> &bl, int nth) {
    const i64 p = pp;
    if (p <= 7 || p >= (1 << 21))
        throw std::runtime_error("pplus7 contract: need 7 < p < 2^21");
    const Ring Rg(p);
    const int NTARGET = (int)p + 7;
    const Factorials Fc(Rg, 2 * (int)p + 40);
    SectorContraction out;
    out.blocks = (long)bl.size();
    // phase 1: W_p tables per (d, M, deg), and g-tables for S_N, N = 0..8
    std::map<std::tuple<int, int, int>, int> tkey;
    std::vector<std::tuple<int, int, int>> tkeys;
    for (auto &x : bl) {
        const int deg = x.g[0] + 2 * x.g[1] + 3 * x.g[2] + 4 * x.g[3];
        const auto k = std::make_tuple(x.d, x.d + x.q, deg);
        if (!tkey.count(k)) {
            tkey[k] = (int)tkeys.size();
            tkeys.push_back(k);
        }
    }
    out.tables = (long)tkeys.size();
    std::vector<WTab> wtabs(tkeys.size());
    std::vector<std::array<GTab, 9>> tabs(tkeys.size());  // N = 0..8
    {
        std::atomic<size_t> nxt(0);
        std::vector<std::thread> th;
        std::map<std::pair<int, int>, std::vector<int>> byDeg;
        for (size_t k = 0; k < tkeys.size(); k++)
            byDeg[{std::get<0>(tkeys[k]), std::get<2>(tkeys[k])}].push_back((int)k);
        std::vector<std::pair<std::pair<int, int>, std::vector<int>>> groupsDeg(byDeg.begin(), byDeg.end());
        std::atomic<size_t> nxtg(0);
        for (int t = 0; t < nth; t++)
            th.emplace_back([&]() {
                for (;;) {
                    const size_t gi = nxtg.fetch_add(1);
                    if (gi >= groupsDeg.size())
                        break;
                    const auto &gd = groupsDeg[gi];
                    std::vector<int> Ms;
                    for (int k : gd.second)
                        Ms.push_back(std::get<1>(tkeys[k]));
                    std::vector<WTab> T = makeWTabsShared(Rg, Fc, NTARGET, gd.first.first, gd.first.second, Ms);
                    for (size_t t2 = 0; t2 < gd.second.size(); t2++)
                        wtabs[gd.second[t2]] = std::move(T[t2]);
                }
            });
        for (int t = 0; t < nth; t++)
            th.emplace_back([&]() {
                for (;;) {
                    const size_t k = nxt.fetch_add(1);
                    if (k >= tkeys.size())
                        break;
                    int d, M, deg;
                    std::tie(d, M, deg) = tkeys[k];
                    for (int N = 0; N <= 8; N++)
                        tabs[k][N] = makeGTab(Rg, Fc, N, d, M, deg);
                }
            });
        for (auto &x : th)
            x.join();
    }
    // phase 2: blocks grouped by (d, gamma), moment table once per group
    std::map<std::array<int, 5>, std::vector<int>> grp;
    for (size_t i = 0; i < bl.size(); i++) {
        const auto &x = bl[i];
        grp[{x.d, x.g[0], x.g[1], x.g[2], x.g[3]}].push_back((int)i);
    }
    std::vector<std::array<int, 5>> gk;
    for (auto &kv : grp)
        gk.push_back(kv.first);
    out.groups = (long)gk.size();
    const i64 c7m = powModP(5040, 6, p) * 720 % p;  // 5040^7 / 7
    std::vector<i64> Wval(bl.size(), 0);
    std::vector<std::array<i64, 9>> SN(bl.size());
    std::atomic<int> bad(0);
    std::atomic<size_t> nxt(0);
    std::vector<std::thread> th;
    {
        for (int t = 0; t < nth; t++)
            th.emplace_back([&]() {
                Moment Mo(Rg);
                for (;;) {
                    const size_t k = nxt.fetch_add(1);
                    if (k >= gk.size())
                        break;
                    const auto key = gk[k];
                    const int d = key[0], s = (d + 1) / 2;
                    const int deg = key[1] + 2 * key[2] + 3 * key[3] + 4 * key[4];
                    int maxtop = 8;
                    for (int i : grp[key])
                        maxtop = std::max(maxtop, wtabs[tkey[std::make_tuple(d, d + bl[i].q, deg)]].top);
                    std::vector<std::vector<i64>> Wt(maxtop + 1);
                    for (int j = 0; j <= maxtop; j++) {
                        Wt[j].resize(maxtop - j + 1);
                        for (int l = 0; l <= maxtop - j; l++)
                            Wt[j][l] =
                                Rg.mm(kZ4 % Rg.P3, Mo.moment(key[1], key[2] + l, key[3], key[4] + s + j));
                    }
                    for (int i : grp[key]) {
                        const int ti = tkey[std::make_tuple(d, d + bl[i].q, deg)];
                        const WTab &T = wtabs[ti];
                        i64 acc = 0;
                        for (int j = 0; j <= T.top; j++)
                            for (int l = 0; l <= T.top - j; l++) {
                                const int e = Fc.FV[j] + Fc.FV[j + d] + Fc.FV[l];
                                i64 w = Wt[j][l];
                                if (e) {
                                    i64 pe = 1;
                                    for (int r = 0; r < e; r++)
                                        pe *= p;
                                    if (e >= 3 || w % pe) {
                                        bad++;
                                        continue;
                                    }
                                    w /= pe;
                                }
                                acc = (acc + T.w[j][l] * (w % p)) % p;
                            }
                        if (d + bl[i].q == 0)
                            acc = ((acc - c7m * (Wt[0][0] % p)) % p + p) % p;
                        Wval[i] = acc;
                        for (int N = 0; N <= 8; N++)
                            SN[i][N] = dotg(Rg, tabs[ti][N], Wt) % p;
                    }
                }
            });
        for (auto &x : th)
            x.join();
    }
    out.divisibilityFailures = bad.load();
    i64 W = 0, S[9] = {0};
    for (size_t i = 0; i < bl.size(); i++) {
        const i64 c = bl[i].coef % p;
        W = (W + c * Wval[i]) % p;
        for (int N = 0; N <= 8; N++)
            S[N] = (S[N] + c * SN[i][N]) % p;
    }
    out.wPositive = (uint32_t)W;
    for (int N = 0; N <= 8; N++)
        out.S[N] = (uint32_t)S[N];
    return out;
}

}  // namespace pplus7
