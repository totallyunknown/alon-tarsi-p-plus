# A modular criterion for the Alon-Tarsi conjecture at orders p + m

Nils Juenemann. Preprint hexagon:2612.00574, https://hexagonmath.org/pdf/2612.00574v1 (the version of tag `p-plus-m-v1`).

Let D_n be the coefficient of the product of all x_ij in det(X)^n; the Alon-Tarsi conjecture states that D_n ≠ 0 for even
n. For every odd m ≥ 3 the paper constructs a power series Φ_m with integer coefficients, independent of the prime p, from a
pairing associated with m + 1 indices, and shows that for every prime p > m the residue of D_(p+m)/p^3 modulo p is an
explicit sum of factorials times the coefficients of Φ_m up to z^(p+m). The integrality follows from an elementary
divisibility argument for pairings of exponentials. Moreover, Φ_m is D-finite for every odd m. A radial reduction by invariant theory expresses Φ_m through a source
C_m whose required coefficients are p-integral, so the criterion can be evaluated from C_m modulo p with explicit integer
weights. In addition, every coefficient of the underlying kernel is a weighted Gaussian moment of a product of
characteristic polynomials. For m = 3 the series is Φ_3 = (1 - 2z)(1 + 4z^3)/(1 + z)^4, and the criterion reproduces the
residues of D_8, D_10 and D_14.

| File | Content |
|---|---|
| `paper/` | LaTeX sources; `make p-plus-m` in the repository root builds the PDF |
| `A-modular-criterion-for-the-Alon-Tarsi-conjecture-at-orders-p-m.pdf` | the current draft |

Formalisation: the statements named in Section 8 of the paper are formalised in `../lean/`; `lake env lean Verify.lean`
there prints them with their axioms.
