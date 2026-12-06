#pragma once
// The point evaluator of Theorem A.4: at a point (z, r_0, r_1, r_2, r_3) of F_p it returns the eight shift
// coefficients C_0..C_7 of P* (Proposition 3.10(c)) by the point formula (A.3), for a modulus p given at run
// time (7 < p < 2^62). The radii r_0..r_3 belong to the pair blocks {0,1}, {2,3}, {4,5}, {6,7} (r_1..r_4 in
// the paper). Steps: template (template.h, generated once), point build (build.h, Proposition A.2), fermion
// step and point formula (kernel.h, Proposition A.3 and (A.3)). Every step is exact arithmetic modulo p.
#include "build.h"
#include "kernel.h"

namespace pplus7 {

enum class PointStatus {
    Ok,
    ZeroDenominator,  // beta = 1 + 36 z = 0 mod p (build)
    HighOrder,        // action terms of order >= 5 in z (build)
    Singular,         // base fermion matrix M_0 singular, i.e. F = 0 (kernel)
    Shape,            // action term of unexpected shape (kernel)
};
const char *statusText(PointStatus s);
// exit code of pplus7-point for this status (10 build, 2 singular, 3 shape)
int statusCode(PointStatus s);

class PointEvaluator {
  public:
    // modulus p < 2^62 without prime factors <= 7 (throws std::invalid_argument otherwise): a prime, or a
    // product of primes (then the values reduce to those modulo each factor; non-unit pivots count as
    // degenerate)
    explicit PointEvaluator(uint64_t p);
    uint64_t prime() const { return F_.p; }
    // z, rad[0..3] residues in [0, p); C[0..7] residues in [0, p) (valid only for Ok)
    PointStatus eval(uint64_t z, const uint64_t *rad, uint64_t *C) const;

  private:
    Montgomery F_;
    PrimeTemplate PT_;
};

}  // namespace pplus7
