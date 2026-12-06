#pragma once
// The fermion step of the evaluator for L moduli at once: the effective action (A.2) of kernel.cpp
// (sources, source chains, Weyl-reduced traces) with lane coefficients (lanes.h), then the marked shift sum
// lane by lane. Build, the 224 x 224 inverse and the Pfaffian stay per prime (about 1 % of a point).
#include "evaluator.h"
#include "lanes.h"

#include <array>
#include <vector>

namespace pplus7 {

// effective action E_0..E_7 for L primes; C[j], terms[j] of prime j
template <int L>
KernelStatus laneEffectiveAction(const Lanes<L> &G, const std::array<const Mat *, L> &C,
                                 const std::array<const std::vector<ATerm> *, L> &terms,
                                 std::vector<LPoly<L>> &E);

// one point for L primes at once; status per lane, C[j][0..7] residues in [0, p_j)
template <int L> class LanePointEvaluator {
  public:
    explicit LanePointEvaluator(const std::array<uint64_t, L> &primes);
    const Lanes<L> &lanes() const { return G_; }
    // z, rad in Z (as residues: values reduced mod each prime by the caller's convention: given as signed
    // 64-bit)
    void eval(long long z, const long long *rad, std::array<PointStatus, L> &status,
              std::array<std::array<uint64_t, 8>, L> &C) const;

  private:
    Lanes<L> G_;
    std::vector<PrimeTemplate> PT_;
};

}  // namespace pplus7
