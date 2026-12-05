/-
Copyright (c) 2026 Nils Juenemann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Nils Juenemann
-/
import Mathlib
import AlonTarsiPPlus.PairInvariants

/-!
# The radial operator `L` (Part I, Section 4)

On polynomials in `λ = (λ_1, …, λ_r)` over a field `K`,
`L = Σ_i (λ_i ∂_i² + ∂_i) + 4 Σ_{i ≠ j} λ_i ∂_i / (λ_i - λ_j)` (`radialL`), with values in the field of
fractions `K(λ)`. This file proves:

* `radialL_mul`: `L(fg) = f L g + g L f + 2 Σ_i λ_i ∂_i f ∂_i g`;
* `radialL_psum`: `L P_{k+1} = (k + 1)(2 Σ_{s ≤ k} P_s P_{k-s} - (k + 1) P_k)` for the power sums `P_k`,
  using `2 Σ_{i ≠ j} λ_i^{m+1}/(λ_i - λ_j) = Σ_{s ≤ m} P_s P_{m-s} - (m + 1) P_m` (`sum_offDiag_pow`);
* `vand_logDeriv`: `∂_i Δ = Δ Σ_{j ≠ i} 1/(λ_i - λ_j)` for `Δ = ∏_{i<j} (λ_i - λ_j)`, and hence
  `Δ^4 L h = Σ_i ∂_i(λ_i (∂_i h) Δ^4)` (`vand_pow_four_mul_radialL`), the algebraic form of the
  integration by parts in the proof of Lemma 4.1 (c).
-/

namespace AlonTarsiPPlus

open MvPolynomial Finset

section RadialOperator

variable {K : Type*} [Field K] {r : ℕ}

/-- The embedding `K[λ] → K(λ)`. -/
noncomputable abbrev ιL : MvPolynomial (Fin r) K →+* FractionRing (MvPolynomial (Fin r) K) :=
  algebraMap _ _

/-- **The radial operator** `L = Σ_i (λ_i ∂_i² + ∂_i) + 4 Σ_{i ≠ j} λ_i ∂_i/(λ_i - λ_j)`. -/
noncomputable def radialL (h : MvPolynomial (Fin r) K) : FractionRing (MvPolynomial (Fin r) K) :=
  ιL (∑ i, (X i * pderiv i (pderiv i h) + pderiv i h)) +
    4 * ∑ i, ∑ j ∈ univ.erase i, ιL (X i * pderiv i h) / ιL (X i - X j)

/-- `Σ_i λ_i ∂_i f ∂_i g`. -/
noncomputable def radialG (f g : MvPolynomial (Fin r) K) : MvPolynomial (Fin r) K :=
  ∑ i, X i * pderiv i f * pderiv i g

theorem radialL_add (f g : MvPolynomial (Fin r) K) : radialL (f + g) = radialL f + radialL g := by
  unfold radialL
  have e1 : (∑ i, (X i * pderiv i (pderiv i (f + g)) + pderiv i (f + g)) : MvPolynomial (Fin r) K) =
      ∑ i, (X i * pderiv i (pderiv i f) + pderiv i f) + ∑ i, (X i * pderiv i (pderiv i g) + pderiv i g) := by
    rw [← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun i _ => by simp only [map_add]; ring
  have e2 : ∑ i, ∑ j ∈ univ.erase i, ιL (X i * pderiv i (f + g)) / ιL (X i - X j) =
      ∑ i, ∑ j ∈ univ.erase i, ιL (X i * pderiv i f) / ιL (X i - X j) +
        ∑ i, ∑ j ∈ univ.erase i, ιL (X i * pderiv i g) / ιL (X i - X j) := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun j _ => by simp only [map_add, mul_add, add_div]
  rw [e1, e2, map_add]
  ring

theorem radialL_mul (f g : MvPolynomial (Fin r) K) :
    radialL (f * g) = ιL f * radialL g + ιL g * radialL f + 2 * ιL (radialG f g) := by
  unfold radialL radialG
  have p1 : (∑ i, (X i * pderiv i (pderiv i (f * g)) + pderiv i (f * g)) : MvPolynomial (Fin r) K) =
      f * ∑ i, (X i * pderiv i (pderiv i g) + pderiv i g) +
        g * ∑ i, (X i * pderiv i (pderiv i f) + pderiv i f) +
          2 * ∑ i, X i * pderiv i f * pderiv i g := by
    simp only [Finset.mul_sum, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun i _ => by simp only [pderiv_mul, map_add]; ring
  have e2 : ∑ i, ∑ j ∈ univ.erase i, ιL (X i * pderiv i (f * g)) / ιL (X i - X j) =
      ιL f * ∑ i, ∑ j ∈ univ.erase i, ιL (X i * pderiv i g) / ιL (X i - X j) +
        ιL g * ∑ i, ∑ j ∈ univ.erase i, ιL (X i * pderiv i f) / ιL (X i - X j) := by
    simp only [Finset.mul_sum, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by
      simp only [pderiv_mul, map_add, map_mul]; ring
  rw [p1, e2]
  simp only [map_add, map_mul, map_ofNat]
  ring

theorem radialL_C_mul (c : K) (f : MvPolynomial (Fin r) K) :
    radialL (C c * f) = ιL (C c) * radialL f := by
  unfold radialL
  have p1 : (∑ i, (X i * pderiv i (pderiv i (C c * f)) + pderiv i (C c * f)) : MvPolynomial (Fin r) K) =
      C c * ∑ i, (X i * pderiv i (pderiv i f) + pderiv i f) := by
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ => by simp only [pderiv_C_mul]; ring
  have e2 : ∑ i, ∑ j ∈ univ.erase i, ιL (X i * pderiv i (C c * f)) / ιL (X i - X j) =
      ιL (C c) * ∑ i, ∑ j ∈ univ.erase i, ιL (X i * pderiv i f) / ιL (X i - X j) := by
    simp only [Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by
      simp only [pderiv_C_mul, map_mul]; ring
  rw [p1, e2, map_mul]
  ring

theorem radialL_C (c : K) : radialL (C c : MvPolynomial (Fin r) K) = 0 := by
  simp [radialL]

theorem radialG_C (c : K) (g : MvPolynomial (Fin r) K) : radialG (C c) g = 0 := by
  simp [radialG]

theorem radialG_comm (f g : MvPolynomial (Fin r) K) : radialG f g = radialG g f := by
  simp only [radialG]
  exact Finset.sum_congr rfl fun i _ => by ring

theorem radialG_add_left (f g h : MvPolynomial (Fin r) K) :
    radialG (f + g) h = radialG f h + radialG g h := by
  simp only [radialG, map_add, mul_add, add_mul, Finset.sum_add_distrib]

theorem radialG_mul_left (f g h : MvPolynomial (Fin r) K) :
    radialG (f * g) h = f * radialG g h + g * radialG f h := by
  simp only [radialG, pderiv_mul, Finset.mul_sum, ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun i _ => by ring

/-! ### Power sums -/

theorem X_mul_pderiv_X_pow (i : Fin r) (k : ℕ) :
    (X i * pderiv i (X i ^ k) : MvPolynomial (Fin r) K) = (k : MvPolynomial (Fin r) K) * X i ^ k := by
  rcases k with _ | k
  · simp
  · rw [pderiv_pow, pderiv_X_self, mul_one, Nat.add_sub_cancel]
    push_cast
    ring

theorem pderiv_psum (i : Fin r) (k : ℕ) :
    pderiv i (psum (Fin r) K (k + 1)) = C ((k : K) + 1) * X i ^ k := by
  rw [psum, map_sum, Finset.sum_eq_single i]
  · rw [pderiv_pow, pderiv_X_self, mul_one, Nat.add_sub_cancel]
    simp
  · intro j _ hj
    rw [pderiv_pow, pderiv_X_of_ne hj, mul_zero]
  · simp

/-- `2 Σ_{i ≠ j} λ_i^{m+1}/(λ_i - λ_j) = Σ_{s ≤ m} P_s P_{m-s} - (m + 1) P_m`. -/
theorem sum_offDiag_pow (m : ℕ) :
    2 * ∑ i : Fin r, ∑ j ∈ univ.erase i, ιL (X i ^ (m + 1) : MvPolynomial (Fin r) K) / ιL (X i - X j) =
      ∑ s ∈ range (m + 1), ιL (psum (Fin r) K s) * ιL (psum (Fin r) K (m - s)) -
        (m + 1) * ιL (psum (Fin r) K m) := by
  set x : Fin r → FractionRing (MvPolynomial (Fin r) K) := fun i => ιL (X i)
  have hx : ∀ i j, i ≠ j → x i - x j ≠ 0 := by
    intro i j hij
    rw [sub_ne_zero]
    intro h
    exact hij (X_injective (IsFractionRing.injective (MvPolynomial (Fin r) K) _ h))
  have hsym : ∀ F : Fin r → Fin r → FractionRing (MvPolynomial (Fin r) K),
      ∑ i, ∑ j ∈ univ.erase i, F i j = ∑ i, ∑ j, F i j - ∑ i, F i i := by
    intro F
    rw [← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun i _ => Finset.sum_erase_eq_sub (Finset.mem_univ i)
  have hgeom : ∀ i j, i ≠ j → x i ^ (m + 1) / (x i - x j) + x j ^ (m + 1) / (x j - x i) =
      ∑ s ∈ range (m + 1), x i ^ s * x j ^ (m - s) := by
    intro i j hij
    have h1 := hx i j hij
    have h2 : x j - x i ≠ 0 := by rw [← neg_sub]; exact neg_ne_zero.2 h1
    rw [div_add_div _ _ h1 h2, div_eq_iff (mul_ne_zero h1 h2)]
    have := geom_sum₂_mul (x i) (x j) (m + 1)
    simp only [Nat.add_sub_cancel] at this
    linear_combination (x i - x j) * this
  simp only [map_pow, map_sub]
  show 2 * ∑ i, ∑ j ∈ univ.erase i, x i ^ (m + 1) / (x i - x j) = _
  have hS : ∑ i, ∑ j ∈ univ.erase i, x i ^ (m + 1) / (x i - x j) =
      ∑ i, ∑ j ∈ univ.erase i, x j ^ (m + 1) / (x j - x i) := by
    rw [hsym, hsym, Finset.sum_comm]
  have hP : ∀ s, ιL (psum (Fin r) K s) = ∑ i, x i ^ s := by
    intro s; simp [psum, x, map_sum, map_pow]
  calc 2 * ∑ i, ∑ j ∈ univ.erase i, x i ^ (m + 1) / (x i - x j)
      = ∑ i, ∑ j ∈ univ.erase i, x i ^ (m + 1) / (x i - x j) +
          ∑ i, ∑ j ∈ univ.erase i, x j ^ (m + 1) / (x j - x i) := by rw [two_mul, ← hS]
    _ = ∑ i, ∑ j ∈ univ.erase i, ∑ s ∈ range (m + 1), x i ^ s * x j ^ (m - s) := by
        rw [← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [← Finset.sum_add_distrib]
        exact Finset.sum_congr rfl fun j hj => hgeom i j (Finset.ne_of_mem_erase hj).symm
    _ = ∑ s ∈ range (m + 1), ιL (psum (Fin r) K s) * ιL (psum (Fin r) K (m - s)) -
          (m + 1) * ιL (psum (Fin r) K m) := by
        rw [hsym]
        congr 1
        · simp only [hP, Finset.sum_mul_sum]
          have e : ∀ i : Fin r, (∑ j : Fin r, ∑ s ∈ range (m + 1), x i ^ s * x j ^ (m - s)) =
              ∑ s ∈ range (m + 1), ∑ j : Fin r, x i ^ s * x j ^ (m - s) := fun i => Finset.sum_comm
          rw [Finset.sum_congr rfl fun i _ => e i, Finset.sum_comm]
        · rw [hP, Finset.mul_sum]
          refine Finset.sum_congr rfl fun i _ => ?_
          rw [Finset.sum_congr rfl fun s hs => (pow_add (x i) s (m - s)).symm]
          rw [Finset.sum_congr rfl fun s hs => by
            rw [show s + (m - s) = m by have := Finset.mem_range.1 hs; omega]]
          rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
          push_cast
          ring

/-- `L P_{k+1} = (k + 1)(2 Σ_{s ≤ k} P_s P_{k-s} - (k + 1) P_k)`. -/
theorem radialL_psum (k : ℕ) :
    radialL (psum (Fin r) K (k + 1)) = ιL (C ((k : K) + 1) *
      (2 * ∑ s ∈ range (k + 1), psum (Fin r) K s * psum (Fin r) K (k - s) -
        C ((k : K) + 1) * psum (Fin r) K k)) := by
  have h1 : (∑ i, (X i * pderiv i (pderiv i (psum (Fin r) K (k + 1))) + pderiv i (psum (Fin r) K (k + 1))) :
      MvPolynomial (Fin r) K) = C ((k : K) + 1) * ((k + 1 : MvPolynomial (Fin r) K) * psum (Fin r) K k) := by
    simp only [pderiv_psum, pderiv_C_mul]
    rw [psum, Finset.mul_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [← mul_assoc, mul_comm (X i), mul_assoc, X_mul_pderiv_X_pow]
    ring
  have h2 : ∑ i, ∑ j ∈ univ.erase i, ιL (X i * pderiv i (psum (Fin r) K (k + 1))) / ιL (X i - X j) =
      ιL (C ((k : K) + 1)) * ∑ i, ∑ j ∈ univ.erase i, ιL (X i ^ (k + 1) : MvPolynomial (Fin r) K) /
        ιL (X i - X j) := by
    simp only [Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
    rw [pderiv_psum, mul_comm, mul_assoc, ← pow_succ, map_mul, mul_div_assoc]
  have h3 := sum_offDiag_pow (K := K) (r := r) k
  unfold radialL
  rw [h1, h2]
  rw [show (4 : FractionRing (MvPolynomial (Fin r) K)) * (ιL (C ((k : K) + 1)) *
      ∑ i, ∑ j ∈ univ.erase i, ιL (X i ^ (k + 1) : MvPolynomial (Fin r) K) / ιL (X i - X j)) =
      2 * ιL (C ((k : K) + 1)) * (2 * ∑ i, ∑ j ∈ univ.erase i,
        ιL (X i ^ (k + 1) : MvPolynomial (Fin r) K) / ιL (X i - X j)) by ring, h3]
  simp only [map_mul, map_sub, map_add, map_sum, map_ofNat, map_one, map_natCast]
  ring

theorem psum_zero_eq : (psum (Fin r) K 0 : MvPolynomial (Fin r) K) = (r : MvPolynomial (Fin r) K) := by
  rw [psum_zero, Fintype.card_fin]

/-- The radial image of `Lap p_{k+1}`: `L(2 (-1)^{k+1} P_{k+1})`, in terms of the `radP s = 2 (-1)^s P_s`. -/
theorem radialL_radP (k : ℕ) :
    radialL (radP r (k + 1) : MvPolynomial (Fin r) K) = ιL (C ((k : K) + 1) *
      (C ((k : K) + 1 - ((2 * r : ℕ) : K)) * radP r k -
        ∑ s ∈ range k, radP r s * radP r (k - s))) := by
  rw [radP, radialL_C_mul, radialL_psum, ← map_mul]
  congr 1
  rw [Finset.sum_range_succ, Nat.sub_self, psum_zero_eq]
  have hsum : ∑ s ∈ range k, (radP r s : MvPolynomial (Fin r) K) * radP r (k - s) =
      C (4 * (-1) ^ k) * ∑ s ∈ range k, psum (Fin r) K s * psum (Fin r) K (k - s) := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun s hs => ?_
    have hs' := Finset.mem_range.1 hs
    have hpow : (2 : K) * (-1) ^ s * (2 * (-1) ^ (k - s)) = 4 * (-1) ^ k := by
      rw [show (2 : K) * (-1) ^ s * (2 * (-1) ^ (k - s)) = 4 * ((-1) ^ s * (-1) ^ (k - s)) by ring,
        ← pow_add, show s + (k - s) = k by omega]
    calc (radP r s : MvPolynomial (Fin r) K) * radP r (k - s)
        = (C (2 * (-1) ^ s) * C (2 * (-1) ^ (k - s))) *
            (psum (Fin r) K s * psum (Fin r) K (k - s)) := by simp only [radP]; ring
      _ = C (4 * (-1) ^ k) * (psum (Fin r) K s * psum (Fin r) K (k - s)) := by rw [← C_mul, hpow]
  rw [hsum, radP]
  simp only [map_mul, map_sub, map_add, map_pow, map_neg, map_one, map_ofNat, map_natCast]
  push_cast
  ring

/-- `2 Σ_i λ_i ∂_i(radP (a+1)) ∂_i(radP (b+1)) = -4 (a + 1)(b + 1) radP (a+b+1)`. -/
theorem radialG_radP (a b : ℕ) :
    2 * radialG (radP r (a + 1) : MvPolynomial (Fin r) K) (radP r (b + 1)) =
      -(C (4 * ((a : K) + 1) * ((b : K) + 1)) * radP r (a + b + 1)) := by
  simp only [radialG, radP, pderiv_C_mul, pderiv_psum]
  rw [psum, Finset.mul_sum, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  simp only [map_mul, map_pow, map_neg, map_one, map_ofNat, map_add, map_natCast]
  ring

/-! ### The Vandermonde product and its logarithmic derivative -/

/-- `Δ = ∏_{i<j} (λ_i - λ_j)` over `K`. -/
noncomputable def vandK (r : ℕ) : MvPolynomial (Fin r) K := ∏ i : Fin r, ∏ j ∈ Ioi i, (X i - X j)

theorem X_sub_X_ne_zero {i j : Fin r} (h : i ≠ j) : (X i - X j : MvPolynomial (Fin r) K) ≠ 0 :=
  sub_ne_zero.2 fun h' => h (X_injective h')

theorem vandK_ne_zero : (vandK r : MvPolynomial (Fin r) K) ≠ 0 := by
  refine Finset.prod_ne_zero_iff.2 fun i _ => Finset.prod_ne_zero_iff.2 fun j hj => ?_
  exact X_sub_X_ne_zero (ne_of_lt (Finset.mem_Ioi.1 hj))

theorem ιL_ne_zero {p : MvPolynomial (Fin r) K} (h : p ≠ 0) : ιL p ≠ 0 :=
  fun h' => h (IsFractionRing.injective (MvPolynomial (Fin r) K) _ (by rw [h', map_zero]))

/-- Logarithmic derivative of a product. -/
theorem logDeriv_prod {α : Type*} (i : Fin r) (s : Finset α) (f : α → MvPolynomial (Fin r) K)
    (hf : ∀ t ∈ s, f t ≠ 0) :
    ιL (pderiv i (∏ t ∈ s, f t)) = ιL (∏ t ∈ s, f t) * ∑ t ∈ s, ιL (pderiv i (f t)) / ιL (f t) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.prod_insert ha, pderiv_mul, Finset.sum_insert ha, map_add, map_mul, map_mul,
      ih (fun t ht => hf t (Finset.mem_insert_of_mem ht)), map_mul]
    have hfa : ιL (f a) ≠ 0 := ιL_ne_zero (hf a (Finset.mem_insert_self a s))
    field_simp

/-- `∂_k Δ = Δ Σ_{j ≠ k} 1/(λ_k - λ_j)`. -/
theorem vand_logDeriv (k : Fin r) :
    ιL (pderiv k (vandK r : MvPolynomial (Fin r) K)) =
      ιL (vandK r) * ∑ j ∈ univ.erase k, (ιL (X k - X j : MvPolynomial (Fin r) K))⁻¹ := by
  have hin : ∀ i, ∀ j ∈ Ioi i, (X i - X j : MvPolynomial (Fin r) K) ≠ 0 :=
    fun i j hj => X_sub_X_ne_zero (ne_of_lt (Finset.mem_Ioi.1 hj))
  rw [vandK, logDeriv_prod k _ _ (fun i _ => Finset.prod_ne_zero_iff.2 (hin i))]
  congr 1
  have e1 : ∀ i, ιL (pderiv k (∏ j ∈ Ioi i, (X i - X j : MvPolynomial (Fin r) K))) /
      ιL (∏ j ∈ Ioi i, (X i - X j)) = ∑ j ∈ Ioi i, ιL (pderiv k (X i - X j : MvPolynomial (Fin r) K)) /
        ιL (X i - X j) := by
    intro i
    rw [logDeriv_prod k _ _ (hin i), mul_div_cancel_left₀ _ (ιL_ne_zero (Finset.prod_ne_zero_iff.2 (hin i)))]
  simp only [e1]
  have hpd : ∀ i j : Fin r, ιL (pderiv k (X i - X j : MvPolynomial (Fin r) K)) =
      (if i = k then 1 else 0) - (if j = k then 1 else 0) := by
    intro i j
    rw [map_sub, pderiv_X, pderiv_X, map_sub]
    by_cases hi : i = k <;> by_cases hj : j = k <;> simp [hi, hj]
  simp only [hpd, sub_div, ite_div, one_div, zero_div, Finset.sum_sub_distrib]
  have hA : ∑ i : Fin r, ∑ j ∈ Ioi i, (if i = k then (ιL (X i - X j : MvPolynomial (Fin r) K))⁻¹ else 0) =
      ∑ j ∈ Ioi k, (ιL (X k - X j : MvPolynomial (Fin r) K))⁻¹ := by
    rw [Finset.sum_eq_single k]
    · simp
    · intro i _ hik; simp [hik]
    · simp
  have hB : ∑ i : Fin r, ∑ j ∈ Ioi i, (if j = k then (ιL (X i - X j : MvPolynomial (Fin r) K))⁻¹ else 0) =
      -∑ j ∈ Iio k, (ιL (X k - X j : MvPolynomial (Fin r) K))⁻¹ := by
    simp only [Finset.sum_ite_eq', Finset.mem_Ioi]
    rw [← Finset.sum_filter, ← Finset.sum_neg_distrib]
    refine Finset.sum_congr (by ext j; simp) fun j _ => ?_
    rw [← inv_neg, ← map_neg, neg_sub]
  rw [hA, hB, sub_neg_eq_add]
  have hU : univ.erase k = Ioi k ∪ Iio k := by
    ext j
    simp only [Finset.mem_erase, Finset.mem_univ, and_true, Finset.mem_union, Finset.mem_Ioi,
      Finset.mem_Iio]
    exact ⟨fun h => (lt_or_gt_of_ne h).symm, fun h => by rcases h with h | h; exacts [ne_of_gt h, ne_of_lt h]⟩
  rw [hU, Finset.sum_union]
  exact Finset.disjoint_left.2 fun j h1 h2 =>
    lt_asymm (Finset.mem_Ioi.1 h1) (Finset.mem_Iio.1 h2)

end RadialOperator

end AlonTarsiPPlus
