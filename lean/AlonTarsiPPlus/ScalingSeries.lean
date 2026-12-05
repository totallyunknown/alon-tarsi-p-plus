/-
Copyright (c) 2026 Nils Juenemann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Nils Juenemann
-/
import Mathlib
import AlonTarsiPPlus.Scaling

/-!
# The scaling lemma in series form (Part I, Lemma 4.2, second formula, `r = 4`)

Formal power series are those of Mathlib. `geo c = Σ c^n z^n` is `(1 - c z)^{-1}` (`one_sub_mul_geo`), `expS c =
Σ c^n z^n / n!` is `e^{c z}`, and `substX φ G = Σ_k φ_k (z G)^k` is the substitution `φ(z G)`. `radialMomentQ` is
`𝓜_4 = Z_4 R_4` on `ℚ[λ_1, ..., λ_4]`.

* `radialMomentQ_coeff_scaling` (**Part I, Lemma 4.2**, second formula): `R_4(f e^{-c z e_1}) = R_4(f) (1 + c z)^{-28-D}`
  for `f` homogeneous of degree `D`, here with `c = 120` and an extra scalar series.
-/

namespace AlonTarsiPPlus

open Finset
open scoped Nat

/-! ### Tools for formal power series -/

section Tools

variable {R : Type*} [CommRing R]

/-- The geometric series `Σ_n c^n z^n`. -/
noncomputable def geo (c : R) : PowerSeries R := PowerSeries.mk fun n => c ^ n

/-- `geo c = (1 - c z)^{-1}`. -/
theorem one_sub_mul_geo (c : R) : (1 - PowerSeries.C c * PowerSeries.X) * geo c = 1 := by
  ext n
  rw [sub_mul, one_mul, map_sub, mul_assoc]
  rcases n with _ | n
  · simp [geo]
  · rw [PowerSeries.coeff_C_mul, PowerSeries.coeff_succ_X_mul]
    simp [geo, pow_succ]
    ring

/-- `[z^k] (1 - c z)^{-H} = c^k H (H + 1) ⋯ (H + k - 1) / k!`. -/
theorem coeff_geo_pow (c : R) (H k : ℕ) :
    PowerSeries.coeff k (geo c ^ H) * (k ! : R) = c ^ k * (H.ascFactorial k : R) := by
  have hg : geo c = PowerSeries.rescale c (PowerSeries.mk 1) := by
    ext n
    simp [geo]
  have h1 : (PowerSeries.mk 1 : PowerSeries R) ^ H = (PowerSeries.invOneSubPow R H).val := by
    rw [PowerSeries.invOneSubPow_eq_inv_one_sub_pow, Units.val_pow_eq_pow_val]
    rfl
  rw [hg, ← map_pow, PowerSeries.coeff_rescale, h1, mul_assoc]
  congr 1
  rcases H with _ | H
  · rw [PowerSeries.invOneSubPow_zero, Units.val_one, PowerSeries.coeff_one]
    rcases k with _ | k
    · simp
    · simp [Nat.zero_ascFactorial]
  · rw [PowerSeries.invOneSubPow_val_succ_eq_mk_add_choose, PowerSeries.coeff_mk,
      Nat.ascFactorial_eq_factorial_mul_choose, Nat.choose_symm_add]
    push_cast
    ring

/-- Coefficients up to `n` of `F` determine `[z^n] F H`. -/
theorem coeff_mul_congr {F F' H : PowerSeries R} {n : ℕ}
    (h : ∀ m ≤ n, PowerSeries.coeff m F = PowerSeries.coeff m F') :
    PowerSeries.coeff n (F * H) = PowerSeries.coeff n (F' * H) := by
  rw [PowerSeries.coeff_mul, PowerSeries.coeff_mul]
  exact sum_congr rfl fun x hx => by rw [h x.1 (by have := mem_antidiagonal.1 hx; omega)]

theorem coeff_X_mul_pow_eq_zero (G : PowerSeries R) {m k : ℕ} (h : m < k) :
    PowerSeries.coeff m ((PowerSeries.X * G) ^ k) = 0 := by
  rw [mul_pow, PowerSeries.coeff_X_pow_mul', if_neg (by omega)]

theorem map_geo {S : Type*} [CommRing S] (f : R →+* S) (c : R) : PowerSeries.map f (geo c) = geo (f c) := by
  ext n
  simp [geo]

variable [Algebra ℚ R]

/-- `e^{c z} = Σ_n c^n z^n / n!`. -/
noncomputable def expS (c : R) : PowerSeries R := PowerSeries.mk fun n => ((n ! : ℚ))⁻¹ • c ^ n

/-- The formal substitution `φ(z G) = Σ_k φ_k (z G)^k` for `φ ∈ ℚ⟦z⟧`. -/
noncomputable def substX (phi : PowerSeries ℚ) (G : PowerSeries R) : PowerSeries R :=
  PowerSeries.mk fun n => ∑ k ∈ range (n + 1), PowerSeries.coeff k phi • PowerSeries.coeff n ((PowerSeries.X * G) ^ k)

theorem coeff_substX_mul (phi : PowerSeries ℚ) (G H : PowerSeries R) (n : ℕ) :
    PowerSeries.coeff n (substX phi G * H) =
      ∑ k ∈ range (n + 1), PowerSeries.coeff k phi • PowerSeries.coeff (n - k) (G ^ k * H) := by
  have htr : ∀ m ≤ n, PowerSeries.coeff m (substX phi G) =
      PowerSeries.coeff m (∑ k ∈ range (n + 1), PowerSeries.coeff k phi • (PowerSeries.X * G) ^ k) := by
    intro m hm
    rw [substX, PowerSeries.coeff_mk, map_sum]
    simp only [PowerSeries.coeff_smul]
    rw [← sum_range_add_sum_Ico _ (show m + 1 ≤ n + 1 by omega),
      sum_eq_zero (s := Ico (m + 1) (n + 1)) fun k hk => by
        rw [coeff_X_mul_pow_eq_zero G (by simp at hk; omega), smul_zero], add_zero]
  rw [coeff_mul_congr htr, sum_mul, map_sum]
  refine sum_congr rfl fun k hk => ?_
  rw [smul_mul_assoc, PowerSeries.coeff_smul, mul_pow, mul_assoc, PowerSeries.coeff_X_pow_mul',
    if_pos (by simp at hk; omega)]

theorem coeff_expS_mul (c : R) (H : PowerSeries R) (n : ℕ) :
    PowerSeries.coeff n (expS c * H) =
      ∑ i ∈ range (n + 1), ((i ! : ℚ))⁻¹ • (c ^ i * PowerSeries.coeff (n - i) H) := by
  rw [PowerSeries.coeff_mul, Nat.sum_antidiagonal_eq_sum_range_succ_mk]
  refine sum_congr rfl fun i _ => ?_
  rw [expS, PowerSeries.coeff_mk, smul_mul_assoc]

end Tools

/-! ### The moment functional for `r = 4` -/

/-- `ℚ[λ_1, ..., λ_4]`. -/
abbrev Lam := MvPolynomial (Fin 4) ℚ

/-- Polynomials with integer coefficients, read in `ℚ[λ]`. -/
noncomputable abbrev toQ : MvPolynomial (Fin 4) ℤ →+* Lam := MvPolynomial.map (Int.castRingHom ℚ)

/-- Power series with rational coefficients, read in `ℚ[λ]⟦z⟧`. -/
noncomputable abbrev toLam : PowerSeries ℚ →+* PowerSeries Lam := PowerSeries.map (algebraMap ℚ Lam)

/-- `𝓜_4 = Z_4 R_4` on `ℚ[λ]`. -/
noncomputable def radialMomentQ (f : Lam) : ℚ := ∑ a ∈ f.support, f.coeff a * (monomialMoment 4 a : ℚ)

theorem radialMomentQ_eq_of_subset {f : Lam} {S : Finset (Fin 4 →₀ ℕ)} (h : f.support ⊆ S) :
    radialMomentQ f = ∑ a ∈ S, f.coeff a * (monomialMoment 4 a : ℚ) :=
  sum_subset h fun c _ hc => by rw [MvPolynomial.notMem_support_iff.1 hc, zero_mul]

theorem radialMomentQ_add (f g : Lam) : radialMomentQ (f + g) = radialMomentQ f + radialMomentQ g := by
  classical
  rw [radialMomentQ_eq_of_subset (MvPolynomial.support_add (p := f) (q := g)),
    radialMomentQ_eq_of_subset (subset_union_left (s₂ := g.support)),
    radialMomentQ_eq_of_subset (subset_union_right (s₁ := f.support))]
  simp only [MvPolynomial.coeff_add, add_mul, sum_add_distrib]

theorem radialMomentQ_zero : radialMomentQ 0 = 0 := by simp [radialMomentQ]

theorem radialMomentQ_sum {κ : Type*} (s : Finset κ) (f : κ → Lam) :
    radialMomentQ (∑ k ∈ s, f k) = ∑ k ∈ s, radialMomentQ (f k) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [radialMomentQ_zero]
  | insert a s ha ih => rw [sum_insert ha, sum_insert ha, radialMomentQ_add, ih]

theorem radialMomentQ_smul (x : ℚ) (f : Lam) : radialMomentQ (x • f) = x * radialMomentQ f := by
  rw [radialMomentQ_eq_of_subset (MvPolynomial.support_smul (a := x) (f := f)), radialMomentQ, mul_sum]
  simp only [MvPolynomial.coeff_smul, smul_eq_mul, mul_assoc]

theorem radialMomentQ_toQ (f : MvPolynomial (Fin 4) ℤ) : radialMomentQ (toQ f) = (radialMoment 4 f : ℚ) := by
  rw [radialMomentQ_eq_of_subset (MvPolynomial.support_map_subset _ f), radialMoment]
  push_cast
  simp [MvPolynomial.coeff_map]

/-! ### The scaling lemma in series form -/

/-- `𝓜_4` of `[z^q] ψ(z) h e^{-120 z e_1}` for `h` homogeneous of degree `D`:
`[z^q] ψ(z) (1 + 120 z)^{-(28 + D)} 𝓜_4(h)` (Part I, Lemma 4.2, second formula). -/
theorem radialMomentQ_coeff_scaling (ψ : PowerSeries ℚ) {h : MvPolynomial (Fin 4) ℤ} {D : ℕ}
    (hh : h.IsHomogeneous D) (q : ℕ) :
    radialMomentQ (PowerSeries.coeff q (toLam ψ * (PowerSeries.C (toQ h) * expS (-120 * toQ (eOne 4))))) =
      PowerSeries.coeff q (ψ * geo (-120 : ℚ) ^ (28 + D)) * (radialMoment 4 h : ℚ) := by
  rw [PowerSeries.coeff_mul, PowerSeries.coeff_mul, sum_mul, radialMomentQ_sum]
  refine sum_congr rfl fun x _ => ?_
  rw [PowerSeries.coeff_map, PowerSeries.coeff_C_mul, expS, PowerSeries.coeff_mk, Algebra.algebraMap_eq_smul_one,
    smul_mul_assoc, one_mul, radialMomentQ_smul, mul_smul_comm, radialMomentQ_smul, mul_pow]
  have hf : ((x.2 ! : ℚ)) ≠ 0 := by positivity
  have hc : PowerSeries.coeff x.2 (geo (-120 : ℚ) ^ (28 + D)) = (-120 : ℚ) ^ x.2 * ((28 + D).ascFactorial x.2 : ℚ) /
      (x.2 ! : ℚ) := by
    rw [eq_div_iff hf, coeff_geo_pow]
  have e : toQ h * ((-120 : Lam) ^ x.2 * toQ (eOne 4) ^ x.2) = ((-120 : ℚ) ^ x.2) • toQ (eOne 4 ^ x.2 * h) := by
    rw [map_mul, map_pow, Algebra.smul_def]
    simp only [map_pow, map_neg, map_ofNat]
    ring
  rw [e, radialMomentQ_smul, radialMomentQ_toQ, radialMoment_eOne_pow_mul hh,
    show 4 * (2 * 4 - 1) + D = 28 + D by norm_num, hc]
  push_cast
  field_simp

end AlonTarsiPPlus
