/-
Copyright (c) 2026 Nils Juenemann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Nils Juenemann
-/
import Mathlib

/-!
# The gradient identity for elementary symmetric polynomials (proof of Proposition A.7)

Let `e_0 = 1, e_1, ..., e_r` be the elementary symmetric polynomials in `λ_1, ..., λ_r` over a commutative ring
(`MvPolynomial.esymm`; `e_q = 0` for `q > r`) and `Γ_{kℓ} = Σ_i λ_i (∂_i e_k)(∂_i e_ℓ)` (`gradientForm`). The proof of
Proposition A.7 uses, for any number `r` of radii,

  `Γ_{kℓ} = Σ_{j=0}^{k-1} (ℓ - k + 2j + 1) e_{k-1-j} e_{ℓ+j}`  for all `k, ℓ ≥ 0`   (identity (A.4), `gradient_identity`),

with integer coefficients over any commutative ring. The paper proves it with the
generating function `E(x) = ∏ (1 + x λ_i)`; here it follows from the recursion
`Γ_{k+1,ℓ} - Γ_{k,ℓ+1} = (ℓ - k) e_k e_ℓ` (`gradientForm_succ_sub`), which comes from three facts about the
polynomials `e_n^{(i)}` of the variables other than `λ_i` (`esymmOff`):
`∂_i e_{n+1} = e_n^{(i)}`, `λ_i ∂_i e_n = e_n - e_n^{(i)}` and `Σ_i e_n^{(i)} = (r - n) e_n`.

Also: `sum_pderiv_esymm` (`Σ_i ∂_i e_{n+1} = (r - n) e_n`), `sum_X_mul_pderiv_esymm` (`Σ_i λ_i ∂_i e_n = n e_n`), and
the three instances used for `r = 4`: `Γ_22 = e_1 e_2 + 3 e_3`, `Γ_23 = 2 e_1 e_3 + 4 e_4`, `Γ_33 = e_2 e_3 + 3 e_1 e_4`.
-/

namespace AlonTarsiPPlus

open Finset MvPolynomial

section Gradient

variable {R : Type*} [CommRing R] {r : ℕ}

variable (R r) in
/-- `e_n^{(i)}`: the `n`-th elementary symmetric polynomial in the variables `λ_j`, `j ≠ i`. -/
noncomputable def esymmOff (i : Fin r) (n : ℕ) : MvPolynomial (Fin r) R :=
  ∑ t ∈ powersetCard n (univ.erase i), ∏ j ∈ t, X j

variable (R r) in
/-- `Γ_{kℓ} = Σ_i λ_i (∂_i e_k)(∂_i e_ℓ)`. -/
noncomputable def gradientForm (k ℓ : ℕ) : MvPolynomial (Fin r) R :=
  ∑ i, X i * pderiv i (esymm (Fin r) R k) * pderiv i (esymm (Fin r) R ℓ)

/-- `e_{n+1} = e_{n+1}^{(i)} + λ_i e_n^{(i)}`. -/
theorem esymm_succ_eq (i : Fin r) (n : ℕ) :
    esymm (Fin r) R (n + 1) = esymmOff R r i (n + 1) + X i * esymmOff R r i n := by
  classical
  have hi : i ∉ univ.erase i := notMem_erase i univ
  have hpc : powersetCard (n + 1) (univ : Finset (Fin r)) =
      powersetCard (n + 1) (univ.erase i) ∪ (powersetCard n (univ.erase i)).image (insert i) := by
    rw [← powersetCard_succ_insert hi, insert_erase (mem_univ i)]
  rw [esymm, hpc, sum_union, sum_image, esymmOff, esymmOff, mul_sum]
  · congr 1
    refine sum_congr rfl fun t ht => ?_
    rw [prod_insert fun h => hi ((mem_powersetCard.1 ht).1 h)]
  · intro s hs t ht hst
    have hs' : i ∉ s := fun h => hi ((mem_powersetCard.1 (mem_coe.1 hs)).1 h)
    have ht' : i ∉ t := fun h => hi ((mem_powersetCard.1 (mem_coe.1 ht)).1 h)
    rw [← erase_insert hs', ← erase_insert ht', hst]
  · refine disjoint_left.2 fun t h1 h2 => ?_
    obtain ⟨s, -, rfl⟩ := mem_image.1 h2
    exact hi ((mem_powersetCard.1 h1).1 (mem_insert_self i s))

/-- A product of variables other than `λ_i` has derivative `0` in `λ_i`. -/
theorem pderiv_prod_X_of_notMem {i : Fin r} {t : Finset (Fin r)} (h : i ∉ t) :
    pderiv i (∏ j ∈ t, (X j : MvPolynomial (Fin r) R)) = 0 := by
  classical
  induction t using Finset.induction_on with
  | empty => simp
  | insert a t ha ih =>
    have hai : a ≠ i := by
      rintro rfl
      exact h (mem_insert_self _ _)
    rw [prod_insert ha, pderiv_mul, pderiv_X_of_ne hai, ih fun h' => h (mem_insert_of_mem h')]
    simp

theorem pderiv_esymmOff (i : Fin r) (n : ℕ) : pderiv i (esymmOff R r i n) = 0 := by
  rw [esymmOff, map_sum]
  exact sum_eq_zero fun t ht => pderiv_prod_X_of_notMem fun h => notMem_erase i univ ((mem_powersetCard.1 ht).1 h)

/-- `∂_i e_{n+1} = e_n^{(i)}`. -/
theorem pderiv_esymm_succ (i : Fin r) (n : ℕ) : pderiv i (esymm (Fin r) R (n + 1)) = esymmOff R r i n := by
  rw [esymm_succ_eq i n, map_add, pderiv_mul, pderiv_X_self, pderiv_esymmOff, pderiv_esymmOff]
  ring

theorem pderiv_esymm_zero (i : Fin r) : pderiv i (esymm (Fin r) R 0) = 0 := by
  rw [esymm_zero, pderiv_one]

/-- `λ_i ∂_i e_n = e_n - e_n^{(i)}`. -/
theorem X_mul_pderiv_esymm (i : Fin r) (n : ℕ) :
    X i * pderiv i (esymm (Fin r) R n) = esymm (Fin r) R n - esymmOff R r i n := by
  cases n with
  | zero => simp [esymmOff, powersetCard_zero]
  | succ n =>
    rw [pderiv_esymm_succ, esymm_succ_eq i n]
    ring

/-- `t ⊆ univ \ {i}` iff `i ∉ t`. -/
theorem powersetCard_erase_eq (i : Fin r) (n : ℕ) :
    powersetCard n (univ.erase i) = (powersetCard n univ).filter (i ∉ ·) := by
  ext t
  simp only [mem_powersetCard, mem_filter, subset_univ, true_and]
  constructor
  · rintro ⟨h1, h2⟩
    exact ⟨h2, fun h => notMem_erase i univ (h1 h)⟩
  · rintro ⟨h2, h1⟩
    exact ⟨fun x hx => mem_erase.2 ⟨fun h => h1 (h ▸ hx), mem_univ x⟩, h2⟩

/-- `Σ_i e_n^{(i)} = (r - n) e_n` (both sides vanish for `n > r`). -/
theorem sum_esymmOff (n : ℕ) :
    ∑ i, esymmOff R r i n = (((r : ℤ) - n : ℤ) : MvPolynomial (Fin r) R) * esymm (Fin r) R n := by
  classical
  have key : ∑ i, esymmOff R r i n = (r - n) • esymm (Fin r) R n := by
    simp only [esymmOff, powersetCard_erase_eq, sum_filter]
    rw [sum_comm, esymm, smul_sum]
    refine sum_congr rfl fun t ht => ?_
    rw [← sum_filter, sum_const]
    congr 1
    rw [filter_not, filter_mem_eq_inter, univ_inter, ← compl_eq_univ_sdiff, card_compl, Fintype.card_fin,
      (mem_powersetCard.1 ht).2]
  rw [key]
  rcases le_or_gt n r with h | h
  · rw [nsmul_eq_mul]
    push_cast [h]
    ring
  · have h0 : esymm (Fin r) R n = 0 := by
      rw [esymm, powersetCard_eq_empty.2 (by simpa using h), sum_empty]
    rw [h0, smul_zero, mul_zero]

/-- `Σ_i ∂_i e_{n+1} = (r - n) e_n`. -/
theorem sum_pderiv_esymm (n : ℕ) :
    ∑ i, pderiv i (esymm (Fin r) R (n + 1)) =
      (((r : ℤ) - n : ℤ) : MvPolynomial (Fin r) R) * esymm (Fin r) R n := by
  simp only [pderiv_esymm_succ]
  exact sum_esymmOff n

/-- Euler's identity `Σ_i λ_i ∂_i e_n = n e_n`. -/
theorem sum_X_mul_pderiv_esymm (n : ℕ) :
    ∑ i, X i * pderiv i (esymm (Fin r) R n) = (n : MvPolynomial (Fin r) R) * esymm (Fin r) R n := by
  simp only [X_mul_pderiv_esymm]
  rw [sum_sub_distrib, sum_esymmOff, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]
  push_cast
  ring

/-- **The recursion.** `Γ_{k+1,ℓ} - Γ_{k,ℓ+1} = (ℓ - k) e_k e_ℓ`. -/
theorem gradientForm_succ_sub (k ℓ : ℕ) :
    gradientForm R r (k + 1) ℓ - gradientForm R r k (ℓ + 1) =
      (((ℓ : ℤ) - k : ℤ) : MvPolynomial (Fin r) R) * esymm (Fin r) R k * esymm (Fin r) R ℓ := by
  have h1 : gradientForm R r (k + 1) ℓ =
      ∑ i, esymmOff R r i k * (esymm (Fin r) R ℓ - esymmOff R r i ℓ) := by
    unfold gradientForm
    refine sum_congr rfl fun i _ => ?_
    rw [pderiv_esymm_succ, ← X_mul_pderiv_esymm]
    ring
  have h2 : gradientForm R r k (ℓ + 1) =
      ∑ i, (esymm (Fin r) R k - esymmOff R r i k) * esymmOff R r i ℓ := by
    unfold gradientForm
    refine sum_congr rfl fun i _ => ?_
    rw [pderiv_esymm_succ, ← X_mul_pderiv_esymm]
  rw [h1, h2, ← sum_sub_distrib]
  have h3 : ∀ i, esymmOff R r i k * (esymm (Fin r) R ℓ - esymmOff R r i ℓ) -
      (esymm (Fin r) R k - esymmOff R r i k) * esymmOff R r i ℓ =
      esymmOff R r i k * esymm (Fin r) R ℓ - esymm (Fin r) R k * esymmOff R r i ℓ := fun i => by ring
  rw [sum_congr rfl fun i _ => h3 i, sum_sub_distrib, ← sum_mul, ← mul_sum, sum_esymmOff, sum_esymmOff]
  push_cast
  ring

/-- **The gradient identity** (A.4) in the proof of Proposition A.7: for all `k, ℓ`,
`Γ_{kℓ} = Σ_{j=0}^{k-1} (ℓ - k + 2j + 1) e_{k-1-j} e_{ℓ+j}`. -/
theorem gradient_identity (k ℓ : ℕ) :
    gradientForm R r k ℓ = ∑ j ∈ range k,
      (((ℓ : ℤ) - k + 2 * j + 1 : ℤ) : MvPolynomial (Fin r) R) * esymm (Fin r) R (k - 1 - j) *
        esymm (Fin r) R (ℓ + j) := by
  induction k generalizing ℓ with
  | zero => simp [gradientForm]
  | succ k ih =>
    rw [← sub_add_cancel (gradientForm R r (k + 1) ℓ) (gradientForm R r k (ℓ + 1)), gradientForm_succ_sub, ih,
      sum_range_succ']
    refine (add_comm _ _).trans (congrArg₂ (· + ·) (sum_congr rfl fun j _ => ?_) ?_)
    · rw [show k + 1 - 1 - (j + 1) = k - 1 - j by omega, show ℓ + (j + 1) = ℓ + 1 + j by omega]
      push_cast
      ring
    · rw [show k + 1 - 1 - 0 = k by omega, add_zero]
      push_cast
      ring

/-- `Γ_22 = e_1 e_2 + 3 e_3`. -/
theorem gradientForm_two_two :
    gradientForm R r 2 2 = esymm (Fin r) R 1 * esymm (Fin r) R 2 + 3 * esymm (Fin r) R 3 := by
  rw [gradient_identity]
  simp [sum_range_succ, esymm_zero]
  ring

/-- `Γ_23 = 2 e_1 e_3 + 4 e_4`. -/
theorem gradientForm_two_three :
    gradientForm R r 2 3 = 2 * esymm (Fin r) R 1 * esymm (Fin r) R 3 + 4 * esymm (Fin r) R 4 := by
  rw [gradient_identity]
  simp [sum_range_succ, esymm_zero]
  ring

/-- `Γ_33 = e_2 e_3 + 3 e_1 e_4 + 5 e_5`; for `r = 4`, `e_5 = 0`. -/
theorem gradientForm_three_three :
    gradientForm R r 3 3 = esymm (Fin r) R 2 * esymm (Fin r) R 3 + 3 * esymm (Fin r) R 1 * esymm (Fin r) R 4 +
      5 * esymm (Fin r) R 5 := by
  rw [gradient_identity]
  simp [sum_range_succ, esymm_zero]
  ring

/-- `e_q = 0` for `q > r`. -/
theorem esymm_eq_zero_of_lt {q : ℕ} (h : r < q) : esymm (Fin r) R q = 0 := by
  rw [esymm, powersetCard_eq_empty.2 (by simpa using h), sum_empty]

end Gradient

end AlonTarsiPPlus
