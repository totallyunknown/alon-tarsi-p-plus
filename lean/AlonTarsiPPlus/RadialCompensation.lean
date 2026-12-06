/-
Copyright (c) 2026 Nils Juenemann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Nils Juenemann
-/
import AlonTarsiPPlus.NormalisingConstant
import AlonTarsiPPlus.Compensation

/-!
# The shape `(S_m)` with the radial weights (not in the paper)

Part of the `p`-adic compensation of `AlonTarsiPPlus.Compensation`, which the paper does not use.

* `MomentShape.ofRadialShift`: `(S_m)` with the radial weights `W_g(α, k, l) = Z_r R_r(λ^α e_r^k g^l)` and any offsets
  `s(μ) ≥ d(μ) - 2(r - 1)`, in particular `s(μ) = d(μ)` with no bound on `d(μ)`;
  `boundary_compensation_radialShift` is the compensation in general form for it.
* `MomentShape.ofRadial`: the special case `d(μ) ≤ m`, `s(μ) = ⌈d(μ)/2⌉` (an earlier normalisation of the moment sum of `P*`); with it,
  `boundary_compensation_radial` is the compensation in general form for these weights.
* `MomentShape.second_digit_seven_Z4`: the case `m = 7` with `Z = Z_4`.
-/

namespace AlonTarsiPPlus

open Finset MvPolynomial
open scoped Nat

/-! ### Hypothesis `(S_m)` with the radial weights -/

namespace MomentShape

/-- **`(S_m)`** (not in the paper): the structure `MomentShape` for `m = 2r - 1 ≥ 3`, a constant `c ∈ ℤ`, a polynomial `g ∈ ℤ[λ_1, ..., λ_r]` without
constant term and a basis of monomials `μ ∈ ι` carrying `d(μ)`, offsets `s(μ)` with `d(μ) ≤ s(μ) + 2(r - 1)`,
`M(μ) ≥ d(μ)`, `α(μ) ∈ ℕ^r`, signs `ε_μ(j)` and integers `Γ_μ(j, l, q)`, with the radial weights
`W_g(α(μ), k, l) = Z_r R_r(λ^α e_r^k g^l)`. With `s = d` there is no bound on `d`. -/
noncomputable def ofRadialShift {ι : Type*} (r : ℕ) (hr : 2 ≤ r) (c : ℤ) (g : MvPolynomial (Fin r) ℤ)
    (hg : g.coeff 0 = 0) (α : ι → (Fin r →₀ ℕ)) (d s M : ι → ℕ) (hds : ∀ μ, d μ ≤ s μ + 2 * (r - 1))
    (hdM : ∀ μ, d μ ≤ M μ) (sign : ι → ℕ → ℤ) (Γ : ι → ℕ → ℕ → ℕ → ℤ) : MomentShape (2 * r - 1) ι where
  r := r
  two_le_r := hr
  m_eq := rfl
  c := c
  d := d
  s := s
  d_le_s := hds
  M := M
  d_le_M := hdM
  sign := sign
  weight μ k l := radialMoment r (monomial (α μ) 1 * eTop r ^ k * g ^ l)
  factorial_dvd_weight μ k l := by
    rw [show monomial (α μ) 1 * eTop r ^ k * g ^ l = eTop r ^ k * (monomial (α μ) 1 * g ^ l) by ring]
    exact factorial_dvd_radialMoment k _
  prime_dvd_weight μ k l p hp hl := by
    have := Fact.mk hp
    exact prime_dvd_radialMoment_monomial (α μ) k g hg hl
  Γ := Γ

/-- The compensation (not in the paper), without a shift band: for the radial weights with offsets `s(μ) ≥ d(μ) - 2(r - 1)` (for
instance `s = d`, `d` unbounded), a prime `p > m = 2r - 1`, every commutative ring `R` and every `P ∈ V ⊗ R`,
`S_{p+m}(P) ≡ -m! p S_m(P) (mod p ^ 2)`. -/
theorem boundary_compensation_radialShift {ι : Type*} (r : ℕ) (hr : 2 ≤ r) (c : ℤ) (g : MvPolynomial (Fin r) ℤ)
    (hg : g.coeff 0 = 0) (α : ι → (Fin r →₀ ℕ)) (d s M : ι → ℕ) (hds : ∀ μ, d μ ≤ s μ + 2 * (r - 1))
    (hdM : ∀ μ, d μ ≤ M μ) (sign : ι → ℕ → ℤ) (Γ : ι → ℕ → ℕ → ℕ → ℤ) {p : ℕ} [Fact p.Prime]
    (hp : 2 * r - 1 < p) (R : Type*) [CommRing R] (P : ι →₀ R) :
    let S := ofRadialShift r hr c g hg α d s M hds hdM sign Γ
    (p : R) ^ 2 ∣ S.momentLin R (p + (2 * r - 1)) P + (2 * r - 1)! * p * S.momentLin R (2 * r - 1) P :=
  (ofRadialShift r hr c g hg α d s M hds hdM sign Γ).boundary_compensation hp R P

/-- The special case of **`(S_m)`** (not in the paper): `d(μ) ∈ [0, m]` and the offset
`s(μ) = ⌈d(μ)/2⌉`, with the radial weights `W_g(α(μ), k, l) = Z_r R_r(λ^α e_r^k g^l)`. -/
noncomputable def ofRadial {ι : Type*} (r : ℕ) (hr : 2 ≤ r) (c : ℤ) (g : MvPolynomial (Fin r) ℤ)
    (hg : g.coeff 0 = 0) (α : ι → (Fin r →₀ ℕ)) (d M : ι → ℕ) (hd : ∀ μ, d μ ≤ 2 * r - 1)
    (hdM : ∀ μ, d μ ≤ M μ) (sign : ι → ℕ → ℤ) (Γ : ι → ℕ → ℕ → ℕ → ℤ) : MomentShape (2 * r - 1) ι :=
  ofRadialShift r hr c g hg α d (fun μ => (d μ + 1) / 2) M (fun μ => by have := hd μ; omega) hdM sign Γ

/-- The compensation (not in the paper) for `(S_m)` with the radial weights: for a prime `p > m = 2r - 1`, every
commutative ring `R` and every `P ∈ V ⊗ R`, `S_{p+m}(P) ≡ -m! p S_m(P) (mod p ^ 2)`. -/
theorem boundary_compensation_radial {ι : Type*} (r : ℕ) (hr : 2 ≤ r) (c : ℤ) (g : MvPolynomial (Fin r) ℤ)
    (hg : g.coeff 0 = 0) (α : ι → (Fin r →₀ ℕ)) (d M : ι → ℕ) (hd : ∀ μ, d μ ≤ 2 * r - 1)
    (hdM : ∀ μ, d μ ≤ M μ) (sign : ι → ℕ → ℤ) (Γ : ι → ℕ → ℕ → ℕ → ℤ) {p : ℕ} [Fact p.Prime]
    (hp : 2 * r - 1 < p) (R : Type*) [CommRing R] (P : ι →₀ R) :
    let S := ofRadial r hr c g hg α d M hd hdM sign Γ
    (p : R) ^ 2 ∣ S.momentLin R (p + (2 * r - 1)) P + (2 * r - 1)! * p * S.momentLin R (2 * r - 1) P :=
  (ofRadial r hr c g hg α d M hd hdM sign Γ).boundary_compensation hp R P

end MomentShape

open AlonTarsiOrders DeterminantFormula in
/-- The second digit from the compensation (not in the paper) with `Z = Z_4`: the hypothesis `p ∤ Z` of
`MomentShape.second_digit_seven` holds for every prime `p > 7`. Given `(S_7)` and `P` with
`S_N(P) = Z_4 N! A_6(N, 1)` for `N ≤ p + 7`, `A_6(p + 7, 1) / p ≡ -L_p(P) / (5040 Z_4)` and
`D_{p+7} / p ^ 3 ≡ -L_p(P) / (49 Z_4) (mod p)`. -/
theorem MomentShape.second_digit_seven_Z4 {ι : Type*} (S : MomentShape 7 ι) {p : ℕ} [hp : Fact p.Prime]
    (hp7 : 7 < p) (P : ι →₀ ℤ_[p])
    (hP : ∀ N ≤ p + 7,
      S.momentLin ℤ_[p] N P = normalisingConstant 4 * (N ! : ℤ) * (fullLayerPoly 6 N).eval 1) :
    ((((fullLayerPoly 6 (p + 7)).eval 1 / p : ℤ)) : ZMod p) =
        -S.compensated P / (5040 * (normalisingConstant 4 : ZMod p)) ∧
      ((signedLatinCount (p + 7) / (p : ℤ) ^ 3 : ℤ) : ZMod p) =
        -S.compensated P / (49 * (normalisingConstant 4 : ZMod p)) ∧
      (S.compensated P ≠ 0 → padicValInt p (signedLatinCount (p + 7)) = 3 ∧ signedLatinCount (p + 7) ≠ 0 ∧
        alonTarsiNumber (p + 7) ≠ 0) :=
  S.second_digit_seven hp7 (prime_not_dvd_normalisingConstant_four hp.out hp7) P hP

end AlonTarsiPPlus
