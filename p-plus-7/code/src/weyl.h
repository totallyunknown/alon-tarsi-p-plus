#pragma once
// The group (Z/2)^3 of the canonical pairs {2,3}, {4,5}, {6,7} for the fermion step of the evaluator.
//
// w_q (q = 1, 2, 3) acts on the kinds 2q, 2q+1 of pair q by e_2q -> e_2q+1, e_2q+1 -> -e_2q (an element of
// SL(2) of the pair, which fixes the canonical layer), on an odd block B by the image word with these signs
// and the sign of sorting it, and on the low variables by theta_(2q) -> theta_(2q+1), theta_(2q+1) ->
// -theta_(2q) and the same for phi, again with the sorting sign of the mask. The kernel is equivariant: for
// the two-form matrix K = C_SS Delta_SS and all its powers,
//     K_(w i, w j)[w m] = s_i s_j s_m K_(i, j)[m],
// with s_i, s_j the signs on the blocks and s_m the sign on the mask. It reflects the equivariance of the
// pairing under linear substitutions (Lemma 3.3) for the element w_q of SL(2) on pair q, which fixes the
// canonical layer and the marked index 0; here it is an identity that was checked entry by entry, and it is
// only used to save work (called the Weyl reduction below): the rows of K^a are computed for orbit
// representatives, the other rows follow by the signed permutation, and every trace is the orbit sum of the
// representatives' contributions. Disabling it (pplus7-point --no-weyl) gives the same values; the support of
// Delta is checked to be invariant.
#include "sparse.h"

#include <vector>

namespace pplus7 {

const int kWeyl = 8;  // group elements g = bit set of the pairs 1, 2, 3

struct WeylAction {
    int s = 0;
    std::vector<int> img[kWeyl];       // img[g][i]: w_g(i) as an index of S
    std::vector<int8_t> sgn[kWeyl];    // sign of w_g on the basis vector i
    std::vector<int> reps;             // orbit representatives (ascending)
    std::vector<uint8_t> isRep;        // per index of S
    std::vector<std::vector<int>> gs;  // per representative: one g for each distinct image
};

// the action on the support S (high indices 0..223, side * 112 + odd block); throws if S is not invariant
WeylAction weylOnSupport(const std::vector<int> &Sidx);

// action on monomials: image mask and sign, tables over all 2^14 masks
struct WeylMasks {
    std::vector<Mask> img[kWeyl];
    std::vector<int8_t> sgn[kWeyl];
};
const WeylMasks &weylMasks();

// w_g applied to a polynomial (masks and their signs), times the sign s (+1 or -1)
Poly weylApply(const Montgomery &F, const Poly &f, int g, int s);

// the full matrix from the rows of the representatives (all other rows of repRows are ignored)
SM weylExpand(const Montgomery &F, const WeylAction &W, const SM &repRows);

// out += sum over the distinct images w_g(r) of w_g f (f the contribution of the representative r)
void weylOrbitSum(const Montgomery &F, const WeylAction &W, int repPos, const Poly &f, Poly &out);

}  // namespace pplus7
