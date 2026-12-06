// Reconstruction of the symmetrized marked sector polynomials R_d^sym(z, lambda) = C_d^sym / T^[d] modulo p
// from marked values on per-z lower-set grids (Section A.4.2, family.h): S_4 symmetrization of the marked
// values, Newton tensor interpolation along the four radial axes (Lemma A.9), z-interpolation with withheld
// values, conversion to the elementary basis e^gamma. The degree bounds are those of Proposition A.5 and Remark A.6.
#include "family.h"

#include <algorithm>
#include <cstdio>
#include <fstream>
#include <map>
#include <sstream>
#include <stdexcept>

namespace pplus7 {

namespace {
inline long long md(long long x, long long p) {
    x %= p;
    return x < 0 ? x + p : x;
}
std::vector<long long> inverses(long long p) {
    std::vector<long long> inv(p, 0);
    inv[1] = 1;
    for (long long i = 2; i < p; i++)
        inv[i] = (p - (p / i) * inv[p % i] % p) % p;
    return inv;
}
}  // namespace

FamilyGrid readFamilyGrid(const std::string &path) {
    std::ifstream in(path);
    if (!in)
        throw std::runtime_error("pplus7: cannot read grid " + path);
    FamilyGrid G;
    std::string line;
    while (std::getline(in, line)) {
        if (line.empty() || line[0] == '#')
            continue;
        std::istringstream s(line);
        long long z;
        int fit;
        if (!(s >> z >> fit))
            throw std::runtime_error("pplus7: bad grid line: " + line);
        std::vector<long long> r;
        long long x;
        while (s >> x)
            r.push_back(x);
        if (!G.rad.empty() && r.size() != G.rad[0].size())
            throw std::runtime_error("pplus7: grid lines of different length");
        G.z.push_back(z);
        G.fit.push_back(fit);
        G.rad.push_back(r);
    }
    return G;
}

void writeFamilyGrid(const std::string &path, const FamilyGrid &G) {
    std::ofstream out(path);
    if (!out)
        throw std::runtime_error("pplus7: cannot write " + path);
    for (size_t i = 0; i < G.z.size(); i++) {
        out << G.z[i] << ' ' << G.fit[i];
        for (long long r : G.rad[i])
            out << ' ' << r;
        out << '\n';
    }
}

std::vector<std::array<int, 4>> familyKeys(int nodes, int total) {
    std::vector<std::array<int, 4>> k;
    for (int x = 0; x < nodes; x++)
        for (int a = 0; a < nodes; a++)
            for (int b = a; b < nodes; b++)
                for (int c = b; c < nodes; c++)
                    if (x + a + b + c <= total)
                        k.push_back({x, a, b, c});
    return k;
}

FamilyValues::FamilyValues(uint32_t p, const FamilyGrid &G, const std::string &path)
    : nn_(G.nodes()), nz_((int)G.z.size()) {
    const size_t n4 = (size_t)nn_ * nn_ * nn_ * nn_;
    v_.assign((size_t)nz_ * 8 * n4, -1);
    std::map<long long, int> zi;
    for (int i = 0; i < nz_; i++)
        zi[G.z[i]] = i;
    FILE *f = fopen(path.c_str(), "r");
    if (!f)
        throw std::runtime_error("pplus7: cannot read values " + path);
    char line[512];
    while (fgets(line, sizeof line, f)) {
        long long z, C[8];
        int x, a, b, c;
        if (sscanf(line, "z%lld_%d_%d_%d_%d %lld %lld %lld %lld %lld %lld %lld %lld", &z, &x, &a, &b, &c,
                   &C[0], &C[1], &C[2], &C[3], &C[4], &C[5], &C[6], &C[7]) != 13) {
            bad++;
            continue;
        }
        auto it = zi.find(z);
        if (it == zi.end() || x >= nn_ || a >= nn_ || b >= nn_ || c >= nn_) {
            bad++;
            continue;
        }
        for (int d = 0; d < 8; d++)
            v_[((size_t)it->second * 8 + d) * n4 + (((size_t)x * nn_ + a) * nn_ + b) * nn_ + c] =
                (int32_t)md(C[d], p);
        read++;
    }
    fclose(f);
}

int32_t FamilyValues::at(int iz, int d, int x, int a, int b, int c) const {
    const size_t n4 = (size_t)nn_ * nn_ * nn_ * nn_;
    return v_[((size_t)iz * 8 + d) * n4 + (((size_t)x * nn_ + a) * nn_ + b) * nn_ + c];
}

SectorReconstruction reconstructSector(uint32_t pp, const FamilyGrid &G, const FamilyValues &V, int d,
                                       int SB) {
    const long long p = pp;
    const std::vector<long long> INV = inverses(p);
    const int NN = G.nodes(), nz = (int)G.z.size(), eps = d & 1;
    auto idx4 = [NN](int a, int b, int c, int e) { return ((a * NN + b) * NN + c) * NN + e; };
    SectorReconstruction out;
    out.d = d;
    // sorted partitions (descending) with sum <= SB, parts <= NN - 1
    std::vector<std::array<int, 4>> parts;
    std::map<std::array<int, 4>, int> pidx;
    for (int a = 0; a < NN; a++)
        for (int b = 0; b <= a; b++)
            for (int c = 0; c <= b; c++)
                for (int e = 0; e <= c; e++)
                    if (a + b + c + e <= SB) {
                        pidx[{a, b, c, e}] = (int)parts.size();
                        parts.push_back({a, b, c, e});
                    }
    const int np = (int)parts.size();
    std::vector<std::vector<long long>> coefz(nz, std::vector<long long>(np, 0));
    for (int iz = 0; iz < nz; iz++) {
        std::vector<long long> R(NN), lam(NN);
        for (int k = 0; k < NN; k++) {
            R[k] = md(G.rad[iz][k], p);
            lam[k] = R[k] * R[k] % p;
        }
        auto mv = [&](int x, int y1, int y2, int y3) -> long long {
            int ys[3] = {y1, y2, y3};
            std::sort(ys, ys + 3);
            const int32_t v = V.at(iz, d, x, ys[0], ys[1], ys[2]);
            if (v < 0) {
                out.missing++;
                return 0;
            }
            long long w = v;
            if (eps) {
                const long long T = R[x] * R[ys[0]] % p * R[ys[1]] % p * R[ys[2]] % p;
                w = w * INV[T] % p;
            }
            return w;
        };
        std::vector<long long> F((size_t)NN * NN * NN * NN, 0);
        const long long inv4 = INV[4];
        for (int a = 0; a < NN; a++)
            for (int b = 0; b < NN; b++)
                for (int c = 0; c < NN; c++)
                    for (int e = 0; e < NN; e++) {
                        if (a + b + c + e > SB)
                            continue;
                        const long long s = mv(a, b, c, e) + mv(b, a, c, e) + mv(c, a, b, e) + mv(e, a, b, c);
                        F[idx4(a, b, c, e)] = s % p * inv4 % p;
                    }
        const int stride[4] = {NN * NN * NN, NN * NN, NN, 1};
        // Newton divided differences along each axis, then Newton -> monomial
        for (int pass = 0; pass < 2; pass++)
            for (int ax = 0; ax < 4; ax++)
                for (int a = 0; a < NN; a++)
                    for (int b = 0; b < NN; b++)
                        for (int c = 0; c < NN; c++) {
                            const int o[3] = {a, b, c}, rest = a + b + c;
                            if (rest > SB)
                                continue;
                            const int L = std::min(NN - 1, SB - rest);
                            int base = 0, oi = 0;
                            for (int t = 0; t < 4; t++)
                                if (t != ax)
                                    base += o[oi++] * stride[t];
                            const int st = stride[ax];
                            if (pass == 0) {
                                for (int j = 1; j <= L; j++)
                                    for (int i = L; i >= j; i--) {
                                        const long long num =
                                            md(F[base + i * st] - F[base + (i - 1) * st], p);
                                        const long long den = md(lam[i] - lam[i - j], p);
                                        F[base + i * st] = num * INV[den] % p;
                                    }
                            } else {
                                std::vector<long long> poly(L + 1, 0), nw(L + 1);
                                poly[0] = F[base + L * st];
                                int deg = 0;
                                for (int k = L - 1; k >= 0; k--) {
                                    std::fill(nw.begin(), nw.end(), 0);
                                    for (int q = 0; q <= deg; q++) {
                                        nw[q + 1] = (nw[q + 1] + poly[q]) % p;
                                        nw[q] = md(nw[q] - lam[k] * poly[q], p);
                                    }
                                    nw[0] = (nw[0] + F[base + k * st]) % p;
                                    poly = nw;
                                    deg++;
                                }
                                for (int q = 0; q <= L; q++)
                                    F[base + q * st] = poly[q];
                            }
                        }
        for (int i = 0; i < np; i++) {
            const auto &P = parts[i];
            const long long v = F[idx4(P[0], P[1], P[2], P[3])];
            int perm[4] = {0, 1, 2, 3};
            do {
                if (F[idx4(P[perm[0]], P[perm[1]], P[perm[2]], P[perm[3]])] != v)
                    out.symmetric = false;
            } while (std::next_permutation(perm, perm + 4));
            coefz[iz][i] = v;
        }
    }
    // z-interpolation over the fit values, check at the withheld values
    std::vector<int> fitz, holdz;
    for (int i = 0; i < nz; i++)
        (G.fit[i] ? fitz : holdz).push_back(i);
    const int nf = (int)fitz.size();
    std::vector<long long> xs(nf);
    for (int i = 0; i < nf; i++)
        xs[i] = md(G.z[fitz[i]], p);
    std::vector<std::vector<long long>> zc(np, std::vector<long long>(nf, 0));
    for (int pi = 0; pi < np; pi++) {
        std::vector<long long> c(nf);
        for (int i = 0; i < nf; i++)
            c[i] = coefz[fitz[i]][pi];
        for (int j = 1; j < nf; j++)
            for (int i = nf - 1; i >= j; i--)
                c[i] = md(c[i] - c[i - 1], p) * INV[md(xs[i] - xs[i - j], p)] % p;
        std::vector<long long> poly(nf, 0), nw(nf);
        poly[0] = c[nf - 1];
        int deg = 0;
        for (int k = nf - 2; k >= 0; k--) {
            std::fill(nw.begin(), nw.end(), 0);
            for (int q = 0; q <= deg; q++) {
                nw[q + 1] = (nw[q + 1] + poly[q]) % p;
                nw[q] = md(nw[q] - xs[k] * poly[q], p);
            }
            nw[0] = (nw[0] + c[k]) % p;
            poly = nw;
            deg++;
        }
        zc[pi] = poly;
        for (int h : holdz) {
            long long s = 0, zp = 1;
            const long long zh = md(G.z[h], p);
            for (int q = 0; q < nf; q++) {
                s = (s + zp * poly[q]) % p;
                zp = zp * zh % p;
            }
            if (s != coefz[h][pi])
                out.holdouts = false;
        }
    }
    int minz = 1000, mine = 1000;
    for (int pi = 0; pi < np; pi++)
        for (int q = 0; q < nf; q++)
            if (zc[pi][q]) {
                out.terms++;
                out.zdeg = std::max(out.zdeg, q);
                minz = std::min(minz, q);
                out.ind = std::max(out.ind, parts[pi][0]);
                out.tot = std::max(out.tot, parts[pi][0] + parts[pi][1] + parts[pi][2] + parts[pi][3]);
                mine = std::min(mine, parts[pi][3]);
            }
    out.zord = minz == 1000 ? -1 : minz;
    out.minExp = mine == 1000 ? -1 : mine;
    // elementary basis: e^gamma(a), gamma(a) = (a1 - a2, a2 - a3, a3 - a4, a4), is m_a plus lex-smaller terms
    auto mulE = [&](const std::vector<long long> &f, int k) {
        std::vector<long long> o(np, 0);
        for (int ci = 0; ci < np; ci++) {
            const auto &c = parts[ci];
            long long s = 0;
            for (int S = 0; S < 16; S++) {
                if (__builtin_popcount(S) != k)
                    continue;
                int b[4];
                bool ok = true;
                for (int t = 0; t < 4; t++) {
                    b[t] = c[t] - ((S >> t) & 1);
                    if (b[t] < 0)
                        ok = false;
                }
                if (!ok)
                    continue;
                std::sort(b, b + 4, std::greater<int>());
                auto it = pidx.find({b[0], b[1], b[2], b[3]});
                if (it != pidx.end())
                    s += f[it->second];
            }
            o[ci] = s % p;
        }
        return o;
    };
    std::vector<std::vector<long long>> col(np);
    std::vector<int> order(np);
    for (int i = 0; i < np; i++)
        order[i] = i;
    std::sort(order.begin(), order.end(), [&](int x, int y) {
        const auto &A = parts[x], &B = parts[y];
        const int sa = A[0] + A[1] + A[2] + A[3], sb = B[0] + B[1] + B[2] + B[3];
        if (sa != sb)
            return sa < sb;
        return A < B;
    });
    for (int ii : order) {
        const auto a = parts[ii];
        if (a[0] == 0) {
            col[ii].assign(np, 0);
            col[ii][ii] = 1;
            continue;
        }
        const int k = a[3] > 0 ? 4 : a[2] > 0 ? 3 : a[1] > 0 ? 2 : 1;
        std::array<int, 4> b = a;
        for (int t = 0; t < k; t++)
            b[t]--;
        col[ii] = mulE(col[pidx[b]], k);
        if (col[ii][ii] != 1)
            throw std::runtime_error("pplus7 reconstruct: leading coefficient not 1");
    }
    std::vector<std::vector<long long>> work = zc, gco(np, std::vector<long long>(nf, 0));
    for (auto it = order.rbegin(); it != order.rend(); ++it) {
        const int ii = *it;
        bool any = false;
        for (int q = 0; q < nf; q++)
            any |= work[ii][q] != 0;
        if (!any)
            continue;
        gco[ii] = work[ii];
        for (int jj = 0; jj < np; jj++) {
            const long long u = col[ii][jj];
            if (!u)
                continue;
            for (int q = 0; q < nf; q++)
                if (gco[ii][q])
                    work[jj][q] = md(work[jj][q] - u * gco[ii][q], p);
        }
    }
    for (int pi = 0; pi < np; pi++)
        for (int q = 0; q < nf; q++)
            if (work[pi][q])
                throw std::runtime_error("pplus7 reconstruct: conversion residual");
    for (int ii = 0; ii < np; ii++) {
        const auto a = parts[ii];
        for (int q = 0; q < nf; q++)
            if (gco[ii][q])
                out.blocks.push_back(
                    {d, q, {a[0] - a[1], a[1] - a[2], a[2] - a[3], a[3]}, (uint32_t)gco[ii][q]});
    }
    return out;
}

}  // namespace pplus7
