// The group (Z/2)^3 of the canonical pairs: action on the support of Delta and on monomials (see weyl.h).
#include "weyl.h"
#include "template.h"

#include <algorithm>
#include <map>
#include <stdexcept>

namespace pplus7 {

namespace {

int sortSign(const std::vector<int> &w) {
    int inv = 0;
    for (size_t i = 0; i < w.size(); i++)
        for (size_t j = i + 1; j < w.size(); j++)
            inv += w[i] > w[j];
    return inv & 1 ? -1 : 1;
}

// w_q on an odd block: image block, sign
int blockAction(int B, int q, int &image) {
    const int a = 2 * q, b = 2 * q + 1;
    std::vector<int> w;
    int sg = 1;
    for (int x = 0; x < 8; x++)
        if (B >> x & 1) {
            if (x == a)
                w.push_back(b);
            else if (x == b) {
                w.push_back(a);
                sg = -sg;
            } else
                w.push_back(x);
        }
    sg *= sortSign(w);
    image = 0;
    for (int x : w)
        image |= 1 << x;
    return sg;
}

// w_q on a monomial of the 14 low variables (bit j < 7: theta of kind j + 1, bit j >= 7: phi of kind j - 6)
int maskAction(Mask m, int q, Mask &image) {
    const int a = 2 * q, b = 2 * q + 1;
    std::vector<int> bits;
    int sg = 1;
    for (int j = 0; j < kLow; j++)
        if (m >> j & 1) {
            const int kind = j < 7 ? j + 1 : j - 6, off = j < 7 ? 0 : 7;
            int nk = kind;
            if (kind == a)
                nk = b;
            else if (kind == b) {
                nk = a;
                sg = -sg;
            }
            bits.push_back(nk - 1 + off);
        }
    sg *= sortSign(bits);
    image = 0;
    for (int x : bits)
        image |= (Mask)(1 << x);
    return sg;
}

}  // namespace

const WeylMasks &weylMasks() {
    static const WeylMasks W = [] {
        WeylMasks T;
        for (int g = 0; g < kWeyl; g++) {
            T.img[g].resize(1 << kLow);
            T.sgn[g].resize(1 << kLow);
            for (int m = 0; m < (1 << kLow); m++) {
                Mask cur = (Mask)m;
                int sg = 1;
                for (int q = 1; q <= 3; q++)
                    if (g >> (q - 1) & 1) {
                        Mask nx;
                        sg *= maskAction(cur, q, nx);
                        cur = nx;
                    }
                T.img[g][m] = cur;
                T.sgn[g][m] = (int8_t)sg;
            }
        }
        return T;
    }();
    return W;
}

WeylAction weylOnSupport(const std::vector<int> &Sidx) {
    const Template &T = pplus7Template();
    std::vector<int> hb;
    for (int B : T.od)
        if (__builtin_popcount(B) == 3 || __builtin_popcount(B) == 5)
            hb.push_back(B);
    std::map<int, int> blockPos;
    for (int k = 0; k < (int)hb.size(); k++)
        blockPos[hb[k]] = k;
    WeylAction W;
    W.s = (int)Sidx.size();
    std::vector<int> pos(2 * kOdd, -1);
    for (int m = 0; m < W.s; m++)
        pos[Sidx[m]] = m;
    for (int g = 0; g < kWeyl; g++) {
        W.img[g].assign(W.s, -1);
        W.sgn[g].assign(W.s, 1);
        for (int m = 0; m < W.s; m++) {
            const int k = Sidx[m], side = k / kOdd;
            int B = hb[k % kOdd], sg = 1;
            for (int q = 1; q <= 3; q++)
                if (g >> (q - 1) & 1) {
                    int B2;
                    sg *= blockAction(B, q, B2);
                    B = B2;
                }
            const int target = pos[side * kOdd + blockPos.at(B)];
            if (target < 0)
                throw std::runtime_error("pplus7 weyl: the support of Delta is not invariant");
            W.img[g][m] = target;
            W.sgn[g][m] = (int8_t)sg;
        }
    }
    W.isRep.assign(W.s, 0);
    std::vector<uint8_t> done(W.s, 0);
    for (int m = 0; m < W.s; m++) {
        if (done[m])
            continue;
        W.reps.push_back(m);
        W.isRep[m] = 1;
        std::vector<int> gl;
        for (int g = 0; g < kWeyl; g++) {
            const int t = W.img[g][m];
            if (!done[t]) {
                done[t] = 1;
                gl.push_back(g);
            }
        }
        W.gs.push_back(gl);
    }
    return W;
}

Poly weylApply(const Montgomery &F, const Poly &f, int g, int s) {
    const WeylMasks &WM = weylMasks();
    Poly o;
    o.reserve(f.size());
    for (auto &t : f) {
        const int sg = s * WM.sgn[g][t.m];
        o.push_back({WM.img[g][t.m], sg > 0 ? t.c : F.neg(t.c)});
    }
    std::sort(o.begin(), o.end(), [](const Term &x, const Term &y) { return x.m < y.m; });
    return o;
}

SM weylExpand(const Montgomery &F, const WeylAction &W, const SM &repRows) {
    SM out(repRows.n);
    for (size_t rp = 0; rp < W.reps.size(); rp++) {
        const int r = W.reps[rp];
        for (int g : W.gs[rp]) {
            const int target = W.img[g][r];
            auto &row = out.rows[target];
            row.clear();
            for (auto &e : repRows.rows[r]) {
                const int c = e.first;
                row.push_back({W.img[g][c], weylApply(F, e.second, g, W.sgn[g][r] * W.sgn[g][c])});
            }
            std::sort(row.begin(), row.end(),
                      [](const std::pair<int, Poly> &x, const std::pair<int, Poly> &y) {
                          return x.first < y.first;
                      });
        }
    }
    return out;
}

void weylOrbitSum(const Montgomery &F, const WeylAction &W, int repPos, const Poly &f, Poly &out) {
    for (int g : W.gs[repPos])
        addScaled(F, out, weylApply(F, f, g, 1), F.one);
}

}  // namespace pplus7
