// Template of the point evaluator: generation from the set partitions (rowPolynomials, cores) and preparation
// of the bosonic data, the fermion bilinears and the singleton rows (template.h).
#include "template.h"

#include <algorithm>
#include <cstring>
#include <map>
#include <stdexcept>
#include <string>

namespace pplus7 {

namespace {

struct Entry {
    std::vector<int> alpha;  // counts over the even blocks
    std::vector<int> odd;    // indices of the odd blocks (ascending)
    long long c;
};

void partitions(int n, int i, std::vector<int> &blocks, std::vector<std::vector<int>> &out) {
    if (i == n) {
        std::vector<int> b = blocks;
        std::sort(b.begin(), b.end());
        out.push_back(b);
        return;
    }
    blocks.push_back(1 << i);
    partitions(n, i + 1, blocks, out);
    blocks.pop_back();
    for (size_t j = 0; j < blocks.size(); j++) {
        blocks[j] |= 1 << i;
        partitions(n, i + 1, blocks, out);
        blocks[j] &= ~(1 << i);
    }
}

// parity of the inversions of a word
int inversionParity(const std::vector<int> &w) {
    int inv = 0;
    for (size_t i = 0; i < w.size(); i++)
        for (size_t j = i + 1; j < w.size(); j++)
            inv += w[i] > w[j];
    return inv & 1;
}

// rowPolynomials(q): P~ (without the partitions containing {0}) and Q of (2.1) for q indices, in generation
// order, and the lists of even and odd blocks
void rowPolynomials(int q, std::vector<Entry> &P, std::vector<Entry> &Q, std::vector<int> &even,
                    std::vector<int> &odd) {
    even.clear(), odd.clear();
    for (int b = 1; b < (1 << q); b++)
        (__builtin_popcount(b) % 2 ? odd : even).push_back(b);
    std::map<int, int> ei, oi;
    for (size_t i = 0; i < even.size(); i++)
        ei[even[i]] = (int)i;
    for (size_t i = 0; i < odd.size(); i++)
        oi[odd[i]] = (int)i;
    std::vector<std::vector<int>> parts;
    std::vector<int> blocks;
    partitions(q, 0, blocks, parts);
    P.clear(), Q.clear();
    for (auto &part : parts) {
        Entry k;
        k.alpha.assign(even.size(), 0);
        std::vector<int> word;
        long long mu = 1;
        bool singletonZero = false;
        for (int b : part) {
            for (int j = 0; j < q; j++)
                if (b >> j & 1)
                    word.push_back(j);
            const int s = __builtin_popcount(b);
            long long f = 1;
            for (int t = 2; t <= s - 1; t++)
                f *= t;
            mu *= ((s - 1) % 2 ? -1 : 1) * f;
            if (s % 2)
                k.odd.push_back(oi[b]);
            else
                k.alpha[ei[b]] += 1;
            if (b == 1)
                singletonZero = true;
        }
        std::sort(k.odd.begin(), k.odd.end());
        const int eps = inversionParity(word) ? -1 : 1;
        k.c = eps;
        Q.push_back(k);
        if (!singletonZero) {
            k.c = -mu * eps;
            P.push_back(k);
        }
    }
}

// cores(m, s): P~ and Q for m + 1 indices without the whole block and without the forbidden odd blocks (the
// blocks of size m and the singletons {a}, a <= s)
void cores(int m, int s, std::vector<Entry> &P0, std::vector<Entry> &Q0) {
    std::vector<Entry> P, Q;
    std::vector<int> even, odd;
    rowPolynomials(m + 1, P, Q, even, odd);
    const int top = (int)(std::find(even.begin(), even.end(), (1 << (m + 1)) - 1) - even.begin());
    std::vector<char> forbidden(odd.size(), 0);
    for (size_t i = 0; i < odd.size(); i++) {
        const int b = odd[i];
        if (__builtin_popcount(b) == m)
            forbidden[i] = 1;
        for (int a = 0; a <= s; a++)
            if (b == (1 << a))
                forbidden[i] = 1;
    }
    for (int side = 0; side < 2; side++) {
        const std::vector<Entry> &R = side ? Q : P;
        std::vector<Entry> &out = side ? Q0 : P0;
        out.clear();
        for (auto &e : R) {
            if (e.alpha[top])
                continue;
            bool bad = false;
            for (int i : e.odd)
                bad = bad || forbidden[i];
            if (bad)
                continue;
            Entry x = e;
            x.alpha.erase(x.alpha.begin() + top);
            out.push_back(x);
        }
    }
}

void shapeError(const std::string &what) {
    throw std::runtime_error("pplus7 template: unexpected shape (" + what + ")");
}

// preparation of the template from the generated polynomials: the cores give XB and XF, the full polynomials
// the singleton rows
void prepare(Template &T, const std::vector<Entry> &TP, const std::vector<Entry> &TQ,
             const std::vector<Entry> &TP0, const std::vector<Entry> &TQ0) {
    const std::vector<int> &EV0 = T.ev0, &OD = T.od;
    int top = -1;
    for (int i = 0; i < (int)EV0.size(); i++)
        if (EV0[i] == 255)
            top = i;
    // high indices over the even blocks without the top block
    std::vector<int> highpos(EV0.size(), -1), canon(EV0.size(), -1);
    int nh = 0;
    for (int i = 0; i < (int)EV0.size(); i++) {
        if (i == top)
            continue;
        if (__builtin_popcount(EV0[i]) >= 4) {
            highpos[i] = nh++;
            T.highPop.push_back(__builtin_popcount(EV0[i]));
        }
        for (int j = 0; j < kRadii; j++)
            if (EV0[i] == (3 << (2 * j)))
                canon[i] = j;
    }
    if (nh != kHighEven || top != (int)EV0.size() - 1)
        shapeError("even blocks");
    // odd blocks of size 3 and 5 -> 0..111
    std::vector<int> map0(OD.size(), -1);
    int c0 = 0;
    for (int i = 0; i < (int)OD.size(); i++)
        if (__builtin_popcount(OD[i]) == 3 || __builtin_popcount(OD[i]) == 5)
            map0[i] = c0++;
    if (c0 != kOdd)
        shapeError("odd blocks");
    auto checkExponents = [](const int *e) {
        for (int j = 0; j < kRadii; j++)
            if (e[j] >= kMaxExponent)
                shapeError("radius exponent");
    };
    for (int side = 0; side < 2; side++) {
        const auto &core = side ? TQ0 : TP0;
        for (auto &t : core) {
            int e[kRadii] = {0, 0, 0, 0};
            bool zero = false;
            std::vector<int> inds;
            for (int i = 0; i < (int)t.alpha.size(); i++) {
                const int a = t.alpha[i];
                if (!a)
                    continue;
                if (highpos[i] >= 0) {
                    for (int k = 0; k < a; k++)
                        inds.push_back(highpos[i]);
                } else if (canon[i] >= 0)
                    e[canon[i]] += a;
                else
                    zero = true;
            }
            if (t.odd.empty()) {
                if (zero)
                    continue;
                ExtB b;
                b.c = t.c;
                memcpy(b.e, e, sizeof e);
                checkExponents(b.e);
                if (inds.empty()) {
                    b.kind = 0;
                    b.i = b.j = -1;
                } else if (inds.size() == 1) {
                    b.kind = 1;
                    b.i = inds[0];
                    b.j = -1;
                } else {
                    if (inds.size() != 2 || inds[0] == inds[1])
                        shapeError("external bilinear");
                    b.kind = 2;
                    b.i = inds[0];
                    b.j = inds[1];
                }
                T.xb[side].push_back(b);
            } else {
                // values over the even blocks are pair values; high blocks -> 0
                if (zero || !inds.empty())
                    continue;
                std::vector<int> ind;
                for (int i : t.odd) {
                    if (map0[i] < 0)
                        shapeError("core odd block");
                    ind.push_back(map0[i]);
                }
                const int sg = inversionParity(ind);
                std::sort(ind.begin(), ind.end());
                if (ind.size() != 2)
                    shapeError("core mask size");
                ExtF x;
                x.i = ind[0];
                x.j = ind[1];
                x.c = sg ? -t.c : t.c;
                memcpy(x.e, e, sizeof e);
                checkExponents(x.e);
                T.xf[side].push_back(x);
            }
        }
    }
    // action rows
    std::vector<int> order;
    for (int a = 1; a <= 7; a++)
        for (int i = 0; i < (int)OD.size(); i++)
            if (OD[i] == (1 << a))
                order.push_back(i);
    for (int i = 0; i < (int)OD.size(); i++) {
        const int pc = __builtin_popcount(OD[i]);
        if (pc == 3 || pc == 5)
            order.push_back(i);
    }
    std::vector<int> mapping(OD.size(), -1);
    for (int k = 0; k < (int)order.size(); k++)
        mapping[order[k]] = k;
    std::vector<char> forbidden(OD.size(), 0);
    for (int i = 0; i < (int)OD.size(); i++) {
        const int pc = __builtin_popcount(OD[i]);
        if (pc == 7 || (pc == 1 && OD[i] == 1))
            forbidden[i] = 1;
    }
    for (int side = 0; side < 2; side++) {
        const auto &poly = side ? TQ : TP;
        for (auto &t : poly) {
            bool skip = top >= 0 && top < (int)t.alpha.size() && t.alpha[top] != 0;
            for (int i : t.odd)
                if (forbidden[i])
                    skip = true;
            if (skip)
                continue;
            std::vector<int> inds;
            for (int i : t.odd)
                inds.push_back(mapping[i]);
            int s0 = 0;
            for (int i : inds)
                if (i < 7)
                    s0++;
            const int f = (int)inds.size() - s0;
            if (!s0)
                continue;
            RowT r;
            r.side = side;
            r.c = inversionParity(inds) ? -t.c : t.c;
            r.big = -1;
            memset(r.e, 0, sizeof r.e);
            bool zero = false;
            int nbig = 0;
            for (int i = 0; i < (int)t.alpha.size(); i++) {
                const int a = t.alpha[i];
                if (!a)
                    continue;
                if (highpos[i] >= 0) {
                    r.big = highpos[i] + kHighEven * side;
                    nbig += a;
                } else if (canon[i] >= 0)
                    r.e[canon[i]] += a;
                else
                    zero = true;
            }
            if (nbig > 1 || f > 2)
                shapeError("action row");
            if (zero)
                continue;
            checkExponents(r.e);
            r.power = side == 0 ? (s0 + f) / 2 - 1 : (s0 - f) / 2 + 1 - nbig;
            if (r.power < 0 || r.power > 4)
                shapeError("action power");
            r.zsgn = side ? (((s0 + f) / 2) & 1 ? -1 : 1) : 0;
            memset(r.key.w, 0, sizeof r.key.w);
            std::vector<int> bits;
            for (int i : inds)
                bits.push_back(i + side * kActionVars);
            std::sort(bits.begin(), bits.end());
            for (int b : bits) {
                r.key.w[b >> 6] |= 1ull << (b & 63);
                r.idx.push_back((uint8_t)b);
            }
            T.rows.push_back(r);
        }
    }
}

Template generate() {
    Template T;
    std::vector<Entry> P, Q, P0, Q0;
    rowPolynomials(8, P, Q, T.ev0, T.od);
    cores(7, 7, P0, Q0);
    T.sizeP = P.size(), T.sizeQ = Q.size(), T.sizeP0 = P0.size(), T.sizeQ0 = Q0.size();
    prepare(T, P, Q, P0, Q0);
    return T;
}

}  // namespace

const Template &pplus7Template() {
    static const Template T = generate();
    return T;
}

}  // namespace pplus7
