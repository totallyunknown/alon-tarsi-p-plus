# The Alon-Tarsi conjecture at the orders p + 7 up to 344

Nils Juenemann. Preprint in preparation. It uses the criterion of *A modular criterion for the Alon-Tarsi conjecture
at orders p + m* (`../p-plus-m/`).

The paper proves the Alon-Tarsi conjecture at the ten orders n = p + 7 with 113 ≤ p ≤ 337 that were not covered before:
120, 146, 188, 206, 218, 248, 290, 300, 324 and 344. For eight indices the non-pair variables of the underlying pairing
can be integrated out in closed form; this replaces the source of the criterion by a fixed polynomial P* with integer
coefficients and gives D_(p+7)/p^3 ≡ 720^2 W_p(P*)/Z_4 (mod p) for every prime p > 7, with an explicit functional W_p with
integer weights. Evaluating P* modulo p by a closed point formula, reconstructing its radial symmetrisation by interpolation under proved degree
bounds and applying W_p shows that D_n/p^3 is a
p-adic unit for the ten orders; for instance D_120/113^3 ≡ 100 (mod 113).

| File | Content |
|---|---|
| `paper/` | LaTeX sources; `make p-plus-7` in the repository root builds the PDF |
| `The-Alon-Tarsi-conjecture-at-the-orders-p-7-up-to-344.pdf` | the current draft |

Reproduction: `code/` (programs, `README.md` there), `data/` (the reconstructed block files of the ten primes with
SHA-256 checksums; `pplus7 contract` on them reproduces the table of Section A.4.3), `../lean/` (the formalised
statements; Theorem 1.1 is derived there from the ten computed residues).
