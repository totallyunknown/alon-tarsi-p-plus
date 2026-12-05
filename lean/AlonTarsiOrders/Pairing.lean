/-
Copyright (c) 2026 Nils Juenemann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Nils Juenemann
-/
import Mathlib
import AlonTarsiOrders.FullLayers
import AlonTarsiOrders.PairingTokens
import AlonTarsiOrders.PairingMobius

/-!
# The pairing formula (Section 7, Theorem 7.4)

Theorem 7.4 of the paper: for every `k ≥ 0` and `N ≥ 0`, `S_k(N) = ⟨P^N, Q^N⟩`; for even `k`, hence,
`A_k(N, 1) = ⟨P^N, Q^N⟩ / N!`.
Here `S_k(N)` is `symmetricLayerSum k N` (from `AlonTarsiOrders.FullLayers`), and `P = layerP O`,
`Q = layerQ O`, `⟨·,·⟩ = pairing O` are the elements of the free super-commutative ring and the pairing of
`AlonTarsiOrders.PairingAlgebra`, for an arbitrary total order `O` of the blocks.

* `pairing_formula`: `S_k(N) = ⟨P^N, Q^N⟩` for every `k` (for odd `q = k + 2` the monomials of `P` and `Q` need
  not commute, and `P^N`, `Q^N` are the powers in the noncommutative algebra, as in the paper);
* `fullLayer_pairing`: `N! A_k(N, 1) = ⟨P^N, Q^N⟩` for even `k` (with Lemma 7.2 (1), `fullLayer_eval_one`).

## Files

* `PairingSign`: inversion counts, the sign of a permutation as `(-1)^(inversions)`, the Koszul sign of moving
  segments as wholes;
* `PairingAlgebra`: the super algebra, the Fock representation, the pairing, `P`, `Q`, and Step 5;
* `PairingMobius`: the Möbius function of the partition lattice (used in Step 1);
* `PairingTokens`: Steps 2 to 4;
* this file: Step 1 and the assembly.

## Proof

The index set is `I = Fin (k + 2)`; a tuple is `π : I → Perm (Fin N)` (`π 0 = π_0`).

* **Step 1** (Möbius inversion of the row condition, `rowCond_eq_sum`): the row condition of `S_k(N)` for the row
  values `r : I → Fin N` is `Σ_{τ'} g(τ')` over the partitions `τ'` on whose blocks `r` is constant, with
  `g(τ') = -μ(τ') [{0} ∉ τ']` (`rowWeight`). This reduces to `Σ_{τ'} μ(τ') = [r injective]`
  (`mobius_sum_compat`, from `mobius_sum_on`), applied to `r` and to `r` with a fresh value at `0`. Expanding the product over the rows
  gives `layerSum_eq_compat`: `S_k(N) = Σ_{(τ_v)} ∏_v g(τ_v) Σ_{π compatible} ∏_i sgn π_i`.
* **Steps 2 to 4** (tokens, signs, bijections, `tokens_sum` in `PairingTokens`): for fixed `(τ_v)`,
  `∏_v ε(τ_v) Σ_{π compatible} ∏_i sgn π_i = Σ_{(σ_c)} ∏_c ε(σ_c) w(τ, σ)`, where `w` is the pairing of the word
  products (`wordPairing`, Step 5).
* **Step 5** (`pairing_pow_eq` in `PairingAlgebra`): `⟨P^N, Q^N⟩` expands to the same double sum.
-/

namespace AlonTarsiOrders

open Finset Equiv WeightedPermanent
open scoped Nat

variable {q k N : ℕ}

/-! ## Step 1: Möbius inversion of the row condition -/

/-- **The Möbius function of the partition lattice.** For every map `r` on `Fin q`, the sum of
`μ(τ) = ∏_B (-1)^{|B|-1} (|B|-1)!` over the partitions `τ` on whose blocks `r` is constant is `1` if `r` is
injective and `0` otherwise (`Σ_{τ ≤ ker r} μ(0̂, τ) = [ker r = 0̂]`). -/
theorem mobius_sum_compat {α : Type*} [DecidableEq α] (r : Fin q → α) :
    ∑ τ : SetPartition q, (if Compat r τ then partMobius τ else 0) = if Function.Injective r then 1 else 0 := by
  rw [show (∑ τ : SetPartition q, (if Compat r τ then partMobius τ else 0)) =
      ∑ τ : SetPartition q, (if CompatOn r τ then mobOn τ else 0) from
    sum_congr rfl fun τ _ => if_congr Iff.rfl rfl rfl, mobius_sum_on r univ]
  exact if_congr (by rw [coe_univ, Set.injOn_univ]) rfl rfl

/-- The weight `g(τ) = -μ(τ) [{0} ∉ τ]` of Step 1. -/
def rowWeight (τ : SetPartition (k + 2)) : ℤ := if {0} ∈ τ.parts then 0 else -partMobius τ

/-- The row condition of `S_k(N)` for the values `r i = π_i(v)` of a row: `π_1(v), ..., π_{k+1}(v)` are pairwise
distinct and `π_0(v)` is one of them. -/
def RowCond {α : Type*} (r : Fin (k + 2) → α) : Prop :=
  Function.Injective (fun j : Fin (k + 1) => r j.succ) ∧ ∃ j : Fin (k + 1), r j.succ = r 0

instance {α : Type*} [DecidableEq α] (r : Fin (k + 2) → α) : Decidable (RowCond r) := by
  unfold RowCond; infer_instance

/-- `r` with a fresh value at the index `0`. -/
def freshZero {α : Type*} (r : Fin (k + 2) → α) : Fin (k + 2) → Option α :=
  fun i => if i = 0 then none else some (r i)

lemma compat_freshZero_iff {α : Type*} (r : Fin (k + 2) → α) (τ : SetPartition (k + 2)) :
    Compat (freshZero r) τ ↔ Compat r τ ∧ {0} ∈ τ.parts := by
  constructor
  · intro h
    have h0 : τ.part 0 = {0} := by
      refine Finset.eq_singleton_iff_unique_mem.2 ⟨τ.mem_part_self.2 (mem_univ 0), fun j hj => ?_⟩
      have := h _ (τ.part_mem.2 (mem_univ 0)) j hj 0 (τ.mem_part_self.2 (mem_univ 0))
      by_contra hj0
      simp [freshZero, hj0] at this
    refine ⟨fun B hB i hi j hj => ?_, h0 ▸ τ.part_mem.2 (mem_univ 0)⟩
    have hij := h B hB i hi j hj
    by_cases hi0 : i = 0
    · subst hi0
      have : B = {0} := h0 ▸ (τ.part_eq_of_mem hB hi).symm
      subst this
      rw [mem_singleton.1 hj]
    by_cases hj0 : j = 0
    · subst hj0
      have : B = {0} := h0 ▸ (τ.part_eq_of_mem hB hj).symm
      subst this
      rw [mem_singleton.1 hi]
    simpa [freshZero, hi0, hj0] using hij
  · rintro ⟨h, h0⟩ B hB i hi j hj
    by_cases hB0 : B = {0}
    · subst hB0
      rw [mem_singleton.1 hi, mem_singleton.1 hj]
    have hn0 : ∀ l ∈ B, l ≠ 0 := by
      intro l hl hl0
      subst hl0
      exact hB0 (τ.eq_of_mem_parts hB h0 hl (mem_singleton_self 0))
    simp [freshZero, hn0 i hi, hn0 j hj, h B hB i hi j hj]

lemma injective_freshZero_iff {α : Type*} (r : Fin (k + 2) → α) :
    Function.Injective (freshZero r) ↔ Function.Injective (fun j : Fin (k + 1) => r j.succ) := by
  constructor
  · intro h i j hij
    exact Fin.succ_injective _ (h (by simp [freshZero, hij]))
  · intro h i j hij
    induction i using Fin.cases with
    | zero =>
      induction j using Fin.cases with
      | zero => rfl
      | succ j => simp [freshZero] at hij
    | succ i =>
      induction j using Fin.cases with
      | zero => simp [freshZero] at hij
      | succ j => simpa [freshZero] using congrArg Fin.succ (h (by simpa [freshZero] using hij))

lemma injective_iff_rowCond {α : Type*} (r : Fin (k + 2) → α) :
    Function.Injective r ↔ Function.Injective (fun j : Fin (k + 1) => r j.succ) ∧ ∀ j : Fin (k + 1), r j.succ ≠ r 0 := by
  constructor
  · intro h
    exact ⟨fun i j hij => Fin.succ_injective _ (h hij), fun j hj => Fin.succ_ne_zero j (h hj)⟩
  · rintro ⟨h1, h2⟩ i j hij
    induction i using Fin.cases with
    | zero =>
      induction j using Fin.cases with
      | zero => rfl
      | succ j => exact absurd hij.symm (h2 j)
    | succ i =>
      induction j using Fin.cases with
      | zero => exact absurd hij (h2 i)
      | succ j => exact congrArg Fin.succ (h1 hij)

/-- **Step 1.** `f(τ_v(π)) = Σ_{τ' ≤ τ_v(π)} g(τ')`: the row condition as a sum of `g` over the partitions on
whose blocks the row values are constant. -/
theorem rowCond_eq_sum {α : Type*} [DecidableEq α] (r : Fin (k + 2) → α) :
    (if RowCond r then (1 : ℤ) else 0) = ∑ τ : SetPartition (k + 2), if Compat r τ then rowWeight τ else 0 := by
  have h1 := mobius_sum_compat r
  have h2 := mobius_sum_compat (freshZero r)
  simp only [compat_freshZero_iff, injective_freshZero_iff] at h2
  have h3 : ∑ τ : SetPartition (k + 2), (if Compat r τ then rowWeight τ else 0) =
      ∑ τ : SetPartition (k + 2), (if Compat r τ ∧ {0} ∈ τ.parts then partMobius τ else 0) -
        ∑ τ : SetPartition (k + 2), (if Compat r τ then partMobius τ else 0) := by
    rw [← sum_sub_distrib]
    refine sum_congr rfl fun τ _ => ?_
    unfold rowWeight
    by_cases hc : Compat r τ <;> by_cases h0 : {0} ∈ τ.parts <;> simp [hc, h0]
  rw [h3, h1, h2]
  simp only [injective_iff_rowCond]
  by_cases hi : Function.Injective (fun j : Fin (k + 1) => r j.succ)
  · by_cases he : ∃ j : Fin (k + 1), r j.succ = r 0
    · have h' : ¬ ∀ j : Fin (k + 1), r j.succ ≠ r 0 := fun h => he.elim fun j hj => h j hj
      simp [RowCond, hi, h']
    · have h' : ∀ j : Fin (k + 1), r j.succ ≠ r 0 := fun j hj => he ⟨j, hj⟩
      simp [RowCond, hi, h']
  · simp [RowCond, hi]

/-- `S_k(N)` as a sum over the tuples `π : Fin (k + 2) → Perm (Fin N)` with the row condition. -/
lemma layerSum_eq_rowCond (k N : ℕ) :
    symmetricLayerSum k N = ∑ π : Fin (k + 2) → Perm (Fin N),
      (∏ v, if RowCond (fun i => π i v) then (1 : ℤ) else 0) * ∏ i, sgnW (π i) := by
  unfold symmetricLayerSum
  rw [← (Fin.consEquiv fun _ => Perm (Fin N)).sum_comp, Fintype.sum_prod_type]
  refine sum_congr rfl fun π₀ _ => sum_congr rfl fun ρ _ => ?_
  have hc : Fin.consEquiv (fun _ => Perm (Fin N)) (π₀, ρ) = Fin.cons π₀ ρ := rfl
  rw [hc, Fintype.prod_boole, Fin.prod_univ_succ (fun i => sgnW ((Fin.cons π₀ ρ : Fin (k + 2) → Perm (Fin N)) i))]
  simp only [Fin.cons_zero, Fin.cons_succ]
  have hiff : (∀ v, RowCond (fun i => (Fin.cons π₀ ρ : Fin (k + 2) → Perm (Fin N)) i v)) ↔ LayerRowCond π₀ ρ := by
    simp only [RowCond, LayerRowCond, Fin.cons_succ, Fin.cons_zero, forall_and]
  by_cases h : LayerRowCond π₀ ρ
  · rw [ite_eq_left h, ite_eq_left (hiff.2 h), one_mul]
  · rw [ite_eq_right h, ite_eq_right (fun h' => h (hiff.1 h')), zero_mul]

/-- **Step 1, summed.** `S_k(N) = Σ_{(τ_v)} ∏_v g(τ_v) Σ_{π compatible with (τ_v)} ∏_i sgn π_i`. -/
theorem layerSum_eq_compat (k N : ℕ) :
    symmetricLayerSum k N = ∑ τ : Fin N → SetPartition (k + 2), (∏ v, rowWeight (τ v)) * compatSum τ := by
  rw [layerSum_eq_rowCond]
  simp only [rowCond_eq_sum, Fintype.prod_sum, sum_mul]
  rw [sum_comm]
  refine sum_congr rfl fun τ _ => ?_
  rw [compatSum, mul_sum]
  refine sum_congr rfl fun π _ => ?_
  rw [prod_ite_zero]
  by_cases h : CompatTuple τ π
  · rw [ite_eq_left (fun v _ => h v), ite_eq_left h]
  · rw [ite_eq_right (fun h' => h fun v => h' v (mem_univ v)), ite_eq_right h, zero_mul, mul_zero]

/-! ## Theorem 7.4 -/

lemma coefP_eq (O : BlockOrder (k + 2)) (τ : SetPartition (k + 2)) :
    coefP O τ = rowWeight τ * shuffleSign O τ := by
  unfold coefP rowWeight
  split_ifs <;> ring

/-- **Theorem 7.4 (pairing formula).** For every `N ≥ 0` and every total order `O` of the blocks,
`S_k(N) = ⟨P^N, Q^N⟩`, for every `k ≥ 0`. -/
theorem pairing_formula (O : BlockOrder (k + 2)) (N : ℕ) :
    symmetricLayerSum k N = pairing O (layerP O ^ N) (layerQ O ^ N) := by
  rw [pairing_pow_eq, layerSum_eq_compat]
  refine sum_congr rfl fun τ _ => ?_
  have hε : (∏ v, rowWeight (τ v)) = (∏ v, coefP O (τ v)) * ∏ v, shuffleSign O (τ v) := by
    rw [← prod_mul_distrib]
    refine prod_congr rfl fun v _ => ?_
    rw [coefP_eq, mul_assoc, shuffleSign_sq, mul_one]
  rw [hε, mul_assoc, tokens_sum O, mul_sum]
  refine sum_congr rfl fun σ _ => ?_
  ring

/-- **Theorem 7.4, second statement.** For even `k`, `N! A_k(N, 1) = ⟨P^N, Q^N⟩`. -/
theorem fullLayer_pairing (hk : Even k) (O : BlockOrder (k + 2)) (N : ℕ) :
    (N ! : ℤ) * (fullLayerPoly k N).eval 1 = pairing O (layerP O ^ N) (layerQ O ^ N) := by
  rw [fullLayer_eval_one hk, pairing_formula]

end AlonTarsiOrders
