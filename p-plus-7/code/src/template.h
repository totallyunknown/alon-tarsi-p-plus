#pragma once
// Template of the point evaluator, generated in memory from the set partitions of I = {0, ..., 7}.
//
// rowPolynomials(8) gives the polynomials P~ and Q of Part I, (2.1): one term per set partition, with the coefficient
// -mu(tau) s(tau) resp. s(tau) (Part I, Section 2.2), P~ restricted to the partitions without the block {0}. cores(7,
// 7) gives their singleton-free parts without the whole block and the seven-element blocks (P_c, Q_c of
// Section 3.1 with every singleton set to zero). On the canonical layer (pair variable y_(2q, 2q+1) = r_q for
// the pair blocks {0,1}, {2,3}, {4,5}, {6,7}; the paper numbers these radii r_1..r_4) every other pair
// variable is zero, so a term survives only if its pair blocks are canonical, and these contribute powers of
// the radii. From this the template keeps (the data of (3.4)):
//   XB  the bosonic part: scalar, linear (l, l') and bilinear (K, K') in the 2 x 98 high even blocks (the
//       four- and six-element sets, Lemma 3.6);
//   XF  the fermion bilinears, the 112 x 112 blocks G, G' (called GP, GQ here) over the three- and
//       five-element sets (Lemma 3.7);
//   ROWS the singleton rows (Lemma 3.5) over the 2 x 119 action variables (per side the seven singletons
//       {1}, ..., {7} and the 112 odd blocks of size 3 and 5), each with at most one high even block.
// All coefficients are integers; build.cpp reduces them modulo p.
#include <cstdint>
#include <vector>

namespace pplus7 {

const int kActionVars = 119;  // per side: 7 singletons, then the 112 odd blocks of size 3 and 5
const int kOdd = 112;         // odd blocks of size 3 and 5
const int kHighEven = 98;     // even blocks of size 4 and 6
const int kRadii = 4;         // the pair blocks {0,1}, {2,3}, {4,5}, {6,7}
const int kMaxExponent = 64;  // radius exponents are below this

// set of action variables (bits 0..237: side * 119 + index)
struct M256 {
    uint64_t w[4];
    bool operator==(const M256 &o) const {
        return w[0] == o.w[0] && w[1] == o.w[1] && w[2] == o.w[2] && w[3] == o.w[3];
    }
};
struct M256Hash {
    size_t operator()(const M256 &m) const {
        const uint64_t h = m.w[0] * 0x9e3779b97f4a7c15ull ^ m.w[1] * 0xc2b2ae3d27d4eb4full ^
                           m.w[2] * 0x165667b19e3779f9ull ^ m.w[3] * 0x27d4eb2f165667c5ull;
        return (size_t)(h ^ (h >> 29));
    }
};

struct ExtB {  // kind 0 scalar, 1 linear (i), 2 bilinear (i, j) in the high even blocks
    int kind, i, j;
    long long c;
    int e[kRadii];  // exponents of the radii
};
struct ExtF {  // fermion bilinear: entry (i, j) of GP or GQ
    int i, j;
    long long c;
    int e[kRadii];
};
struct RowT {  // one action row
    int side;
    long long c;
    int e[kRadii];
    int big;    // high even block (side * 98 + index) or -1
    int power;  // order of z in the action, 0..4
    int zsgn;   // side 1: sign of the z factor
    M256 key;
    std::vector<uint8_t> idx;  // the action variables of key, ascending
};

struct Template {
    std::vector<int> ev0, od;  // even and odd blocks of {0..7} as masks
    std::vector<ExtB> xb[2];
    std::vector<ExtF> xf[2];
    std::vector<RowT> rows;
    std::vector<int> highPop;  // popcount of the high even blocks
    size_t sizeP = 0, sizeQ = 0, sizeP0 = 0, sizeQ0 = 0;
};
// generated once; throws std::runtime_error if the generated polynomials do not have the expected shape
const Template &pplus7Template();

}  // namespace pplus7
