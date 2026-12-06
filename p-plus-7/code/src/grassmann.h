#pragma once
// Grassmann algebra of the singletons for the point evaluator (Theorem A.4): the 14 low variables
// theta_0..theta_6 (bits 0..6, the left singletons theta_{1}..theta_{7}) and phi_0..phi_6 (bits 7..13, the
// right singletons theta'_{1}..theta'_{7}), monomials as bit masks, coefficients as residues modulo a word
// modulus p (Montgomery form, montgomery.h).
//
// Exactness. Products of two residues are summed lazily in a u128 accumulator that is kept below p 2^64:
// every summand is below p 2^64 (a product a b < p^2, a residue lifted as v 2^64, or the negative p 2^64 - a
// b), and after each addition p 2^64 is subtracted once if the sum reached it. For p < 2^62 the sum never
// exceeds 2 p 2^64 < 2^127, and Montgomery reduction of a value below p 2^64 is exact (montgomery.h). So
// no sum can overflow, for any number of summands.
#include "montgomery.h"

#include <cstdint>
#include <vector>

namespace pplus7 {

typedef uint16_t Mask;
const int kLow = 14;        // low variables
const Mask kFull = 0x3FFF;  // the top monomial
const int kPairs = 91;      // two-element masks
const int kSingletons = 7;  // singletons {1}, ..., {7}

struct Term {
    Mask m;
    uint64_t c;  // nonzero residue, Montgomery form
};
typedef std::vector<Term> Poly;

// bit i set iff popcount(J & ((1 << i) - 1)) is odd
inline int prefixParity(Mask J) {
    uint32_t x = (uint32_t)J << 1;
    x ^= x << 1;
    x ^= x << 2;
    x ^= x << 4;
    x ^= x << 8;
    return (int)(x & 0xFFFF);
}
// theta_I theta_J = -theta_(I | J) for disjoint I, J
inline bool negSign(Mask I, Mask J) {
    return __builtin_popcount(I & prefixParity(J)) & 1;
}

// ---- residues
// the residue of a signed integer, Montgomery form
inline uint64_t fromSigned(const Montgomery &F, long long c) {
    long long r = c % (long long)F.p;
    if (r < 0)
        r += (long long)F.p;
    return F.to((uint64_t)r);
}
// a unit of Z/m (m = F.p may be composite: the lanes of the family run use products of target primes)
inline bool isUnit(const Montgomery &F, uint64_t a) {
    uint64_t x = F.from(a), y = F.p;
    while (y) {
        const uint64_t t = x % y;
        x = y, y = t;
    }
    return x == 1;
}
// a^-1 for a unit a (Montgomery form in and out), by the extended Euclidean algorithm
inline uint64_t inverse(const Montgomery &F, uint64_t a) {
    __int128 t = 0, nt = 1;
    uint64_t r = F.p, nr = F.from(a);
    while (nr) {
        const uint64_t q = r / nr;
        const __int128 tt = t - (__int128)q * nt;
        t = nt, nt = tt;
        const uint64_t rr = r - q * nr;
        r = nr, nr = rr;
    }
    if (t < 0)
        t += F.p;
    return F.to((uint64_t)t);
}
inline uint64_t power(const Montgomery &F, uint64_t a, int e) {
    uint64_t v = F.one;
    for (int i = 0; i < e; i++)
        v = F.mul(v, a);
    return v;
}

// ---- lazy sums of Montgomery products (see the exactness note above)
inline void lazyAdd(u128 &acc, u128 t, uint64_t p) {
    acc += t;
    if ((uint64_t)(acc >> 64) >= p)
        acc -= (u128)p << 64;
}
inline u128 lazyNeg(u128 t, uint64_t p) {
    return ((u128)p << 64) - t;
}
inline u128 lazyLift(uint64_t v) {
    return (u128)v << 64;
}

// ---- mask tables (independent of p, built once)
struct MaskTables {
    std::vector<int> rank;               // rank of a mask among the masks of its size
    std::vector<Mask> unrank[kLow + 1];  // masks of each size in increasing order
    std::vector<int> pairId;             // id of a two-element mask
    Mask pairMask[kPairs];
    std::vector<uint64_t> disj0, disj1;  // bitset of the pair ids disjoint from a mask (ids < 64, ids >= 64)
    // tbl[s][rank(m) * 91 + pc] = rank(m | y) | negSign(m, y) << 31 for |m| = s even and the pair y = pc;
    // all ones if m and y meet
    std::vector<uint32_t> tbl[kLow + 1];
    // tb7, for |m| = 6: rank(zc) | sign << 31 with zc = full ^ (m | y), sign = negSign(m, y) ^ negSign(m | y,
    // zc)
    std::vector<uint32_t> tb7;
};
const MaskTables &maskTables();

// ---- dense accumulator over all masks
struct Acc {
    std::vector<u128> v;
    std::vector<Mask> touched;
    std::vector<uint8_t> on;
    Acc() : v(1 << kLow, 0), on(1 << kLow, 0) {}
    inline void mark(Mask m) {
        if (!on[m]) {
            on[m] = 1;
            touched.push_back(m);
        }
    }
    inline void addValue(Mask m, uint64_t c, uint64_t p) {
        mark(m);
        lazyAdd(v[m], lazyLift(c), p);
    }
    inline void addProduct(Mask m, u128 t, uint64_t p) {
        mark(m);
        lazyAdd(v[m], t, p);
    }
    // out := out + accumulator (out is merged, i.e. has distinct masks); clears the accumulator
    void flush(const Montgomery &F, Poly &out);
};
// the accumulator of the calling thread
Acc &scratchAcc();

// out += f a b
void addProduct(const Montgomery &F, Poly &out, const Poly &a, const Poly &b, uint64_t f);
// out += f a
void addScaled(const Montgomery &F, Poly &out, const Poly &a, uint64_t f);

}  // namespace pplus7
