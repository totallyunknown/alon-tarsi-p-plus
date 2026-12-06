#pragma once
// Point build of the evaluator, "bosons first" (Section A.1.2): at a point (z, r_0..r_3) of F_p the fermion
// blocks G, G' (here GP, GQ; 112 x 112, antisymmetric) and the terms of the effective action S(epsilon) of
// (A.1) after the high bosons (the 2 x 98 high even blocks) are integrated out: the normalised rows V(eps,
// nu) (Lemma A.1(i)), the drift eps eta^T J and the covariance term (eps/2) J^T Sigma' J (Lemma A.1(iii),
// Proposition A.2). The order in z of a term is its order in epsilon.
#include "grassmann.h"
#include "template.h"

#include <vector>

namespace pplus7 {

typedef std::vector<std::vector<uint64_t>> Mat;  // dense matrix of residues (Montgomery form)

struct ATerm {  // one action term: order q in z, coefficient, action variables
    int q;
    uint64_t c;
    std::vector<uint8_t> idx;
};

enum class BuildStatus { Ok, ZeroDenominator, HighOrder };

// the template coefficients reduced modulo p
struct PrimeTemplate {
    const Template *T = nullptr;
    std::vector<uint64_t> xb[2], xf[2], rows;
    PrimeTemplate(const Montgomery &F, const Template &T);
};

// z and rad in Montgomery form. ZeroDenominator: beta = 1 + 36 z is not a unit; HighOrder: action terms of
// order >= 5 in z (excluded by Proposition A.2).
BuildStatus buildPoint(const Montgomery &F, const PrimeTemplate &PT, uint64_t z, const uint64_t *rad, Mat &GP,
                       Mat &GQ, std::vector<ATerm> &terms);

}  // namespace pplus7
