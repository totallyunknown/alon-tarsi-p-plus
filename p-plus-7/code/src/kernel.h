#pragma once
// Fermion step and point formula of the evaluator ("fermions second", Sections A.1.3 and A.1.4): with the
// base fermion matrix M_0 = [[GP, I], [-I, -z GQ]] (224 x 224, Lemma A.1(ii)) and C = M_0^-1, the high
// fermions are integrated out of the action by (A.2):
//   E_q = scalar terms + 1/2 s_a C s_b (source pairs) + chains s_a C (Delta C)^k s_b (k <= 6)
//         + sum_k (-1)^(k+1) tr(K^k) / (2k), K = C_SS Delta_SS (k <= 7; tr(K^7) only on the full mask),
// with Delta the two-high part of the action and S its support; q is the order in epsilon (= the order in z).
// Then exp(E) up to order 7 and the point formula (A.3)
//   C_d = Pf(M_0) beta^14 sum_M omega^(7 - |M|) (-1)^(|M|(|M|-1)/2) [eps^(|M| - d)] [theta_M theta'_M]
//   exp(E),
// beta = 1 + 36 z, omega = 1 - 720 z, Pf(M_0) = F (Lemma 3.7).
#include "build.h"

#include <vector>

namespace pplus7 {

const int kMaxQ = 7;  // largest order in z
const int kNH = 224;  // high fermions: 2 x 112

// B = A^-1 (Gauss-Jordan); false if A is singular
bool invertMatrix(const Montgomery &F, Mat A, Mat &B);
// Pfaffian of an antisymmetric matrix of even size
uint64_t pfaffian(const Montgomery &F, Mat A);

// Weyl reduction of the traces (weyl.h), on by default; off only for checks
extern bool gWeyl;

enum class KernelStatus { Ok, Singular, Shape };

// the effective action E_0..E_7 from C = M^-1 and the action terms; Shape if a term has an unexpected form
KernelStatus effectiveAction(const Montgomery &F, const Mat &C, const std::vector<ATerm> &terms,
                             std::vector<Poly> &E);
// exponential and marked shift sum: C_0..C_7 as residues in [0, p)
void markedShiftSum(const Montgomery &F, uint64_t z, uint64_t pf, const std::vector<Poly> &E, uint64_t *Cout);

// the whole kernel: M, C, Pf(M), E, C_0..C_7
KernelStatus kernel(const Montgomery &F, uint64_t z, const Mat &GP, const Mat &GQ,
                    const std::vector<ATerm> &terms, uint64_t *Cout);

}  // namespace pplus7
