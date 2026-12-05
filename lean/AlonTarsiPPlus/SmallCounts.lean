/-
Copyright (c) 2026 Nils Juenemann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Nils Juenemann
-/
import AlonTarsiOrders.MainTheorems

/-!
# The small counts (Part I, Proposition 2.2)

Throughout, `A_k(N, a)` is `AlonTarsiOrders.fullLayerPoly k N` (a polynomial in `a`), from the library
`AlonTarsiOrders` of the paper "The Alon-Tarsi conjecture at orders 26, 94 and 118" (cited there as [AT26]).

* `fullLayerPoly_zero`, `fullLayerPoly_eq_zero_of_le`, `fullLayer_eval_one_eq_zero` (**Part I, Proposition 2.2**):
  `A_k(0, a) = 1`, and `A_k(N, 1) = 0` for `k ≥ 1` and `1 ≤ N ≤ k + 1`: for `N ≤ k` there is no tuple of `k` pairwise
  arc-disjoint derangements of `Fin N` (pigeonhole), and for `N = k + 1` the matrix in every summand is the all-ones
  matrix ([AT26]).
-/
namespace AlonTarsiPPlus

open Finset Polynomial Equiv AlonTarsiOrders DeterminantFormula
open scoped Nat

/-! ### Part I, Proposition 2.2: the small counts -/

/-- `A_k(0, a) = 1`: there is exactly one tuple of permutations of the empty set, and the empty determinant is `1`. -/
theorem fullLayerPoly_zero (k : ℕ) : fullLayerPoly k 0 = 1 := by
  unfold fullLayerPoly
  have hfull : ∀ σ : Fin k → Perm (Fin 0), IsFullLayerTuple σ :=
    fun σ => ⟨fun _ v => v.elim0, fun _ _ _ v => v.elim0⟩
  rw [filter_true_of_mem (fun σ _ => hfull σ), univ_unique, sum_singleton, Matrix.det_isEmpty, mul_one]
  have h1 : ∀ i, (default : Fin k → Perm (Fin 0)) i = 1 := fun i => Subsingleton.elim _ _
  simp [h1]

/-- For `N ≤ k` and `N ≥ 1` there is no tuple of `k` pairwise arc-disjoint derangements of `Fin N`: in a row `v` the
values `v, σ_1 v, ..., σ_k v` would be `k + 1 > N` distinct elements. Hence `A_k(N, a) = 0`. -/
theorem fullLayerPoly_eq_zero_of_le {k N : ℕ} (hN : 1 ≤ N) (hNk : N ≤ k) : fullLayerPoly k N = 0 := by
  unfold fullLayerPoly
  refine sum_eq_zero fun σ hσ => ?_
  rw [mem_filter] at hσ
  have hinj := (fl_cons_rowInj_iff σ).2 hσ.2 ⟨0, hN⟩
  have := Fintype.card_le_of_injective _ hinj
  simp only [Fintype.card_fin] at this
  omega

/-- **Part I, Proposition 2.2**, vanishing part, for every `k ≥ 1`: `A_k(N, 1) = 0` for `1 ≤ N ≤ k + 1`. -/
theorem fullLayer_eval_one_eq_zero {k N : ℕ} (hk : 1 ≤ k) (hN : 1 ≤ N) (hNk : N ≤ k + 1) :
    (fullLayerPoly k N).eval 1 = 0 := by
  rcases Nat.lt_or_ge N (k + 1) with h | h
  · rw [fullLayerPoly_eq_zero_of_le hN (by omega), eval_zero]
  · rw [show N = k + 1 by omega]
    exact fullLayer_eval_one_succ hk

end AlonTarsiPPlus
