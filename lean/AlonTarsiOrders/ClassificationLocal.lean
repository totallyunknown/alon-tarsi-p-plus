/-
Copyright (c) 2026 Nils Juenemann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Nils Juenemann
-/
import AlonTarsiOrders.ClassificationStructure

/-!
# Local weights (Theorem 5.5, Section 5.3)

This file turns the Leibniz sum into an explicit sum over configurations with explicit local vertex factors: the
local weights `ψ_v` of the proof of Theorem 5.5 in the paper (the table of local factors and equation (5.2)). In
`leibnizSum_eq_local` the set `B_σ` runs over all subsets of `S_π` and the common `π`-arcs `D` independently (the
paper collects the two choices on `D` into the factor `-2`), and the common arcs between fixed points of `π` are
written as a closure `(ρ, A')`.

* `prod_mul_markFactor`: the factor `B(q)` of Lemma 5.4 as a sum over marks: no mark or one mark on a vertex
  outside `V(P)` for `q = 0`, no mark for `q = 1`, nothing for `q ≥ 2` (`markSet`); a vertex has the factor
  `w₁` in `V(P)`, `w₀ + w₁` unmarked outside, `-w₁` marked (`layerMarkWeight`).
* `sum_powerset_prod_ite`: `∑_K ∏_v (K ∋ v ? f v : g v) = ∏_v (f v + g v)`, the sum over the decoupling set `K`.
* `leibnizSum_eq_local`: `S_n = ∑ (-1)^{|D| + |A'|} sign π (-1)^{c_σ + q_σ + c_τ + q_τ} ∑_{μ_σ, μ_τ} ∏_v ψ_v`,
  over `π`, `B_σ ⊆ S_π`, `D ⊆ S_π`, closures `(ρ, A')` on the fixed points of `π`, and marks, where `θ = π ρ`,
  `A_σ = B_σ ∪ D ∪ A'`, `A_τ = (S_π \ B_σ) ∪ D ∪ A'`, `W = A ∪ θ(A)` the vertex sets, `c` the number of cycles of
  `θ` inside `A`, `q` the number of starts, and `ψ_v = leibPsi`.
-/

namespace AlonTarsiOrders

open Finset Equiv

section General

variable {V : Type*} [Fintype V] [DecidableEq V] {R : Type*} [CommRing R]

/-- The factor of a vertex in one layer: `w₁` on `V(P) = W`, `-w₁` at the mark, `w₀ + w₁` otherwise. -/
def layerMarkWeight (w₀ w₁ : V → R) (W : Finset V) (μ : Option V) (v : V) : R :=
  if v ∈ W then w₁ v else if μ = some v then -w₁ v else w₀ v + w₁ v

/-- The admissible marks: none or one vertex outside `W` if `q = 0`, none if `q = 1`, nothing if `q ≥ 2`. -/
def markSet (W : Finset V) (q : ℕ) : Finset (Option V) :=
  if q = 0 then Finset.insertNone (univ \ W) else if q = 1 then {none} else ∅

/-- **Mark form of Lemma 5.4**: `∏_{v ∈ W} w₁ v · B(q) = ∑_{μ} ∏_v layerMarkWeight`. -/
theorem prod_mul_markFactor (w₀ w₁ : V → R) (W : Finset V) (q : ℕ) :
    (∏ v ∈ W, w₁ v) * markFactor w₀ w₁ W q = ∑ μ ∈ markSet W q, ∏ v, layerMarkWeight w₀ w₁ W μ v := by
  have hcompl : Wᶜ = univ \ W := Finset.compl_eq_univ_sdiff W
  have hnone : ∏ v, layerMarkWeight w₀ w₁ W none v = (∏ v ∈ W, w₁ v) * ∏ v ∈ univ \ W, (w₀ v + w₁ v) := by
    rw [← Finset.prod_mul_prod_compl W, hcompl]
    congr 1
    · exact Finset.prod_congr rfl fun v hv => by simp [layerMarkWeight, hv]
    · exact Finset.prod_congr rfl fun v hv => by simp [layerMarkWeight, (Finset.mem_sdiff.mp hv).2]
  have hsome : ∀ u ∈ univ \ W, ∏ v, layerMarkWeight w₀ w₁ W (some u) v =
      (∏ v ∈ W, w₁ v) * (-w₁ u * ∏ v ∈ (univ \ W).erase u, (w₀ v + w₁ v)) := by
    intro u hu
    rw [← Finset.prod_mul_prod_compl W, hcompl, ← Finset.mul_prod_erase _ _ hu]
    congr 1
    · exact Finset.prod_congr rfl fun v hv => by simp [layerMarkWeight, hv]
    · congr 1
      · simp [layerMarkWeight, (Finset.mem_sdiff.mp hu).2]
      · refine Finset.prod_congr rfl fun v hv => ?_
        have hvu : v ≠ u := Finset.ne_of_mem_erase hv
        have hvW : v ∉ W := (Finset.mem_sdiff.mp (Finset.mem_of_mem_erase hv)).2
        simp [layerMarkWeight, hvW, Ne.symm hvu]
  unfold markSet markFactor
  split_ifs with h0 h1
  · rw [Finset.sum_insertNone, hnone, Finset.sum_congr rfl hsome, ← Finset.mul_sum]
    simp only [neg_mul, Finset.sum_neg_distrib]
    ring
  · rw [Finset.sum_singleton, hnone]
  · simp

/-- The sum over the decoupling set `K`: `∑_K ∏_v (if v ∈ K then f v else g v) = ∏_v (f v + g v)`. -/
theorem sum_powerset_prod_ite (f g : V → R) :
    ∑ K ∈ (univ : Finset V).powerset, ∏ v, (if v ∈ K then f v else g v) = ∏ v, (f v + g v) := by
  rw [Finset.prod_add]
  refine Finset.sum_congr rfl fun K _ => ?_
  rw [← Finset.prod_mul_prod_compl K, Finset.compl_eq_univ_sdiff]
  congr 1
  · exact Finset.prod_congr rfl fun v hv => by simp [hv]
  · exact Finset.prod_congr rfl fun v hv => by simp [(Finset.mem_sdiff.mp hv).2]

end General

section Leibniz

variable {n : ℕ}

/-- The local factor `ψ_v` of a vertex after the sum over `K`: `κ_v · (layer factors with w₀ = 0, w₁ = 1)
+ p_v · (layer factors with w₀ = 1, w₁ = ℓ_v)`, for vertex sets `W_σ, W_τ` and marks `μ_σ, μ_τ`. -/
noncomputable def leibPsi (n : ℕ) (π : Perm (Fin n)) (Wσ Wτ : Finset (Fin n)) (μσ μτ : Option (Fin n))
    (v : Fin n) : ℚ :=
  leibKappa n π v * layerMarkWeight (fun _ => 0) (fun _ => 1) Wσ μσ v *
      layerMarkWeight (fun _ => 0) (fun _ => 1) Wτ μτ v +
    leibP n π v * layerMarkWeight (fun _ => 1) (leibL n π) Wσ μσ v * layerMarkWeight (fun _ => 1) (leibL n π) Wτ μτ v

theorem layerMarkWeight_leibW (π : Perm (Fin n)) (K : Finset (Fin n)) (W : Finset (Fin n)) (μ : Option (Fin n))
    (v : Fin n) :
    layerMarkWeight (leibW₀ K) (leibW₁ n π K) W μ v =
      if v ∈ K then layerMarkWeight (fun _ => 0) (fun _ => 1) W μ v
      else layerMarkWeight (fun _ => 1) (leibL n π) W μ v := by
  by_cases hv : v ∈ K <;> simp [layerMarkWeight, leibW₀, leibW₁, hv]

open Classical in
/-- **The Leibniz sum with local weights.** -/
theorem leibnizSum_eq_local (n : ℕ) :
    leibnizSum n = ∑ π : Perm (Fin n), ∑ Bσ ∈ π.support.powerset, ∑ D ∈ π.support.powerset,
      ∑ ρ ∈ univ.filter (fun ρ : Perm (Fin n) => ρ.support ⊆ π.supportᶜ),
        ∑ A' ∈ ρ.support.powerset.filter (IsClosure ρ),
          let θ := π * ρ
          let Aσ := (Bσ ∪ D) ∪ A'
          let Aτ := ((π.support \ Bσ) ∪ D) ∪ A'
          (-1) ^ (#D + #A') * ((Perm.sign π : ℤ) : ℚ) *
            ((-1) ^ ((restrictPerm θ (fullCycles θ Aσ) (fullCycles_invariant θ Aσ)).cycleType.card +
                #(restrictStarts θ Aσ)) *
              (-1) ^ ((restrictPerm θ (fullCycles θ Aτ) (fullCycles_invariant θ Aτ)).cycleType.card +
                #(restrictStarts θ Aτ))) *
            ∑ μσ ∈ markSet (Aσ ∪ Aσ.image θ) #(restrictStarts θ Aσ),
              ∑ μτ ∈ markSet (Aτ ∪ Aτ.image θ) #(restrictStarts θ Aτ),
                ∏ v, leibPsi n π (Aσ ∪ Aσ.image θ) (Aτ ∪ Aτ.image θ) μσ μτ v := by
  rw [leibnizSum_eq_closure]
  refine Finset.sum_congr rfl fun π _ => Finset.sum_congr rfl fun Bσ hB => ?_
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun D hD => ?_
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun ρ hρ => ?_
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun A' hA' => ?_
  have hρs : ρ.support ⊆ π.supportᶜ := (Finset.mem_filter.mp hρ).2
  have hA's : A' ⊆ ρ.support := (Finset.mem_filter.mp hA').2.1
  have hdisj : Perm.Disjoint π ρ := by
    intro v
    by_cases hv : v ∈ ρ.support
    · left; exact Perm.notMem_support.mp (Finset.mem_compl.mp (hρs hv))
    · right; exact Perm.notMem_support.mp hv
  have hsupp : (π * ρ).support = π.support ∪ ρ.support := hdisj.support_mul
  have hBs := Finset.mem_powerset.mp hB
  have hDs := Finset.mem_powerset.mp hD
  have hσs : (Bσ ∪ D) ∪ A' ⊆ (π * ρ).support := by
    rw [hsupp]; exact Finset.union_subset_union (Finset.union_subset hBs hDs) hA's
  have hτs : ((π.support \ Bσ) ∪ D) ∪ A' ⊆ (π * ρ).support := by
    rw [hsupp]; exact Finset.union_subset_union (Finset.union_subset Finset.sdiff_subset hDs) hA's
  simp only
  simp_rw [lambdaSumW_permArcsOn _ _ _ _ hσs, lambdaSumW_permArcsOn _ _ _ _ hτs]
  set Aσ := (Bσ ∪ D) ∪ A'
  set Aτ := ((π.support \ Bσ) ∪ D) ∪ A'
  set θ := π * ρ
  set sσ := (-1 : ℚ) ^ ((restrictPerm θ (fullCycles θ Aσ) (fullCycles_invariant θ Aσ)).cycleType.card +
    #(restrictStarts θ Aσ))
  set sτ := (-1 : ℚ) ^ ((restrictPerm θ (fullCycles θ Aτ) (fullCycles_invariant θ Aτ)).cycleType.card +
    #(restrictStarts θ Aτ))
  have hK : ∀ K : Finset (Fin n),
      (-1) ^ (#D + #A') * ((Perm.sign π : ℤ) : ℚ) *
          (∏ v, if v ∈ K then leibKappa n π v else leibP n π v) *
          (sσ * (∏ v ∈ Aσ ∪ Aσ.image θ, leibW₁ n π K v) *
            markFactor (leibW₀ K) (leibW₁ n π K) (Aσ ∪ Aσ.image θ) #(restrictStarts θ Aσ)) *
          (sτ * (∏ v ∈ Aτ ∪ Aτ.image θ, leibW₁ n π K v) *
            markFactor (leibW₀ K) (leibW₁ n π K) (Aτ ∪ Aτ.image θ) #(restrictStarts θ Aτ)) =
        (-1) ^ (#D + #A') * ((Perm.sign π : ℤ) : ℚ) * (sσ * sτ) *
          ∑ μσ ∈ markSet (Aσ ∪ Aσ.image θ) #(restrictStarts θ Aσ),
            ∑ μτ ∈ markSet (Aτ ∪ Aτ.image θ) #(restrictStarts θ Aτ),
              ∏ v, (if v ∈ K then leibKappa n π v * layerMarkWeight (fun _ => 0) (fun _ => 1) (Aσ ∪ Aσ.image θ) μσ v *
                  layerMarkWeight (fun _ => 0) (fun _ => 1) (Aτ ∪ Aτ.image θ) μτ v
                else leibP n π v * layerMarkWeight (fun _ => 1) (leibL n π) (Aσ ∪ Aσ.image θ) μσ v *
                  layerMarkWeight (fun _ => 1) (leibL n π) (Aτ ∪ Aτ.image θ) μτ v) := by
    intro K
    rw [mul_assoc sσ, prod_mul_markFactor, mul_assoc sτ, prod_mul_markFactor]
    have e : (∏ v, if v ∈ K then leibKappa n π v else leibP n π v) *
        (∑ μσ ∈ markSet (Aσ ∪ Aσ.image θ) #(restrictStarts θ Aσ),
          ∏ v, layerMarkWeight (leibW₀ K) (leibW₁ n π K) (Aσ ∪ Aσ.image θ) μσ v) *
        (∑ μτ ∈ markSet (Aτ ∪ Aτ.image θ) #(restrictStarts θ Aτ),
          ∏ v, layerMarkWeight (leibW₀ K) (leibW₁ n π K) (Aτ ∪ Aτ.image θ) μτ v) =
        ∑ μσ ∈ markSet (Aσ ∪ Aσ.image θ) #(restrictStarts θ Aσ),
          ∑ μτ ∈ markSet (Aτ ∪ Aτ.image θ) #(restrictStarts θ Aτ),
            ∏ v, (if v ∈ K then leibKappa n π v * layerMarkWeight (fun _ => 0) (fun _ => 1) (Aσ ∪ Aσ.image θ) μσ v *
                layerMarkWeight (fun _ => 0) (fun _ => 1) (Aτ ∪ Aτ.image θ) μτ v
              else leibP n π v * layerMarkWeight (fun _ => 1) (leibL n π) (Aσ ∪ Aσ.image θ) μσ v *
                layerMarkWeight (fun _ => 1) (leibL n π) (Aτ ∪ Aτ.image θ) μτ v) := by
      rw [mul_assoc, Finset.sum_mul_sum, Finset.mul_sum]
      refine Finset.sum_congr rfl fun μσ _ => ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun μτ _ => ?_
      rw [← Finset.prod_mul_distrib, ← Finset.prod_mul_distrib]
      refine Finset.prod_congr rfl fun v _ => ?_
      rw [layerMarkWeight_leibW, layerMarkWeight_leibW]
      split_ifs <;> ring
    linear_combination ((-1) ^ (#D + #A') * ((Perm.sign π : ℤ) : ℚ) * sσ * sτ) * e
  rw [Finset.sum_congr rfl (fun K _ => hK K), ← Finset.mul_sum]
  congr 1
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun μσ _ => ?_
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun μτ _ => ?_
  rw [sum_powerset_prod_ite]
  rfl

/-! ### Values of the local factor

With `a = 1/(n-2)`, `α = 1/(n-3)`, `β = 1/((n-2)(n-3))` (`n ≥ 4`). A vertex fixed by `π` that lies in no `W`:
`n + 2a(n-1) + α` (unmarked), `-(a(n-1) + α)` (one mark), `α` (two marks); fixed in both `W`: `α`. A vertex moved
by `π`: `β` in both `W`, `α` in one `W` (unmarked in the other), `-β` in one `W` and marked in the other. -/

section Values

variable (π : Perm (Fin n)) (Wσ Wτ : Finset (Fin n)) (μσ μτ : Option (Fin n)) {v : Fin n}

private theorem hn_ne (hn : 4 ≤ n) : ((n : ℚ) ≠ 0) ∧ ((n : ℚ) - 2 ≠ 0) ∧ ((n : ℚ) - 3 ≠ 0) := by
  have : (4 : ℚ) ≤ n := by exact_mod_cast hn
  refine ⟨?_, ?_, ?_⟩ <;> intro h <;> linarith

theorem leibPsi_fixed_free (hn : 4 ≤ n) (hπ : π v = v) (hσ : v ∉ Wσ) (hτ : v ∉ Wτ)
    (hμσ : μσ ≠ some v) (hμτ : μτ ≠ some v) :
    leibPsi n π Wσ Wτ μσ μτ v = n + 2 * ladderA n * (n - 1) + 1 / ((n : ℚ) - 3) := by
  obtain ⟨h0, h2, h3⟩ := hn_ne hn
  simp only [leibPsi, layerMarkWeight, leibKappa, leibP, leibL, hπ, hσ, hτ, hμσ, hμτ, ite_true, ite_false]
  field_simp
  ring

theorem leibPsi_fixed_mark (hn : 4 ≤ n) (hπ : π v = v) (hσ : v ∉ Wσ) (hτ : v ∉ Wτ)
    (hμσ : μσ = some v) (hμτ : μτ ≠ some v) :
    leibPsi n π Wσ Wτ μσ μτ v = -(ladderA n * (n - 1) + 1 / ((n : ℚ) - 3)) := by
  obtain ⟨h0, h2, h3⟩ := hn_ne hn
  simp only [leibPsi, layerMarkWeight, leibKappa, leibP, leibL, hπ, hσ, hτ, hμσ, hμτ, ite_true, ite_false]
  field_simp
  ring

theorem leibPsi_fixed_two_marks (hn : 4 ≤ n) (hπ : π v = v) (hσ : v ∉ Wσ) (hτ : v ∉ Wτ)
    (hμσ : μσ = some v) (hμτ : μτ = some v) :
    leibPsi n π Wσ Wτ μσ μτ v = 1 / ((n : ℚ) - 3) := by
  obtain ⟨h0, h2, h3⟩ := hn_ne hn
  simp only [leibPsi, layerMarkWeight, leibKappa, leibP, leibL, hπ, hσ, hτ, hμσ, hμτ, ite_true, ite_false]
  field_simp
  ring

theorem leibPsi_fixed_both (hn : 4 ≤ n) (hπ : π v = v) (hσ : v ∈ Wσ) (hτ : v ∈ Wτ) :
    leibPsi n π Wσ Wτ μσ μτ v = 1 / ((n : ℚ) - 3) := by
  obtain ⟨h0, h2, h3⟩ := hn_ne hn
  simp only [leibPsi, layerMarkWeight, leibKappa, leibP, leibL, hπ, hσ, hτ, ite_true]
  field_simp
  ring

theorem leibPsi_moved_both (hπ : π v ≠ v) (hσ : v ∈ Wσ) (hτ : v ∈ Wτ) :
    leibPsi n π Wσ Wτ μσ μτ v = 1 / (((n : ℚ) - 2) * ((n : ℚ) - 3)) := by
  simp only [leibPsi, layerMarkWeight, leibKappa, leibP, leibL, ladderKappa, hπ, hσ, hτ, ite_true, ite_false]
  ring

theorem leibPsi_moved_one (hn : 4 ≤ n) (hπ : π v ≠ v) (hσ : v ∈ Wσ) (hτ : v ∉ Wτ) (hμτ : μτ ≠ some v) :
    leibPsi n π Wσ Wτ μσ μτ v = 1 / ((n : ℚ) - 3) := by
  obtain ⟨h0, h2, h3⟩ := hn_ne hn
  simp only [leibPsi, layerMarkWeight, leibKappa, leibP, leibL, ladderKappa, ladderA, hπ, hσ, hτ, hμτ, ite_true,
    ite_false]
  field_simp
  ring

theorem leibPsi_moved_one_mark (hπ : π v ≠ v) (hσ : v ∈ Wσ) (hτ : v ∉ Wτ) (hμτ : μτ = some v) :
    leibPsi n π Wσ Wτ μσ μτ v = -(1 / (((n : ℚ) - 2) * ((n : ℚ) - 3))) := by
  simp only [leibPsi, layerMarkWeight, leibKappa, leibP, leibL, ladderKappa, hπ, hσ, hτ, hμτ, ite_true, ite_false]
  ring

end Values

end Leibniz

end AlonTarsiOrders
