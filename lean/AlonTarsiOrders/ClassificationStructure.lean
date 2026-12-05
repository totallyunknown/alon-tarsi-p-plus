/-
Copyright (c) 2026 Nils Juenemann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Nils Juenemann
-/
import AlonTarsiOrders.ClassificationClosure
import AlonTarsiOrders.ClassificationRestrict

/-!
# The Leibniz sum over restrictions of one permutation (Theorem 5.5, Section 5.4)

In the reduced Leibniz sum (`leibnizSum_eq_reduced`) the common arcs between fixed points of `π` form a set `E_F`.
Unless `E_F` has in- and out-degree at most one, both sums `Λ_W` vanish; otherwise `E_F = ρ|_{A'}` for a unique
closure `(ρ, A')` with `supp ρ` inside the fixed points of `π` (`ClassificationClosure`). Then both prescribed arc
sets are restrictions of the single permutation `θ = π ρ`:
`P_σ = θ|_{B_σ ∪ D ∪ A'}`, `P_τ = θ|_{(S_π \ B_σ) ∪ D ∪ A'}`, and Lemma 5.4 for restrictions
(`lambdaSumW_permArcsOn`) evaluates them. This file proves the resulting form `leibnizSum_eq_closure`.
-/

namespace AlonTarsiOrders

open Finset Equiv

section General

variable {V : Type*} [Fintype V] [DecidableEq V] {R : Type*} [CommRing R]

/-- Restrictions of two permutations with disjoint supports combine to a restriction of their product. -/
theorem permArcsOn_union_mul {π ρ : Perm V} (hρ : ρ.support ⊆ π.supportᶜ) {X Y : Finset V}
    (hX : X ⊆ π.support) (hY : Y ⊆ ρ.support) :
    permArcsOn π X ∪ permArcsOn ρ Y = permArcsOn (π * ρ) (X ∪ Y) := by
  rw [permArcsOn_union]
  congr 1
  · ext e
    simp only [mem_permArcsOn]
    refine and_congr_right fun he => ?_
    have hv : ρ e.1 = e.1 := by
      by_contra h
      exact Finset.mem_compl.mp (hρ (Perm.mem_support.mpr h)) (hX he)
    rw [Perm.mul_apply, hv]
  · ext e
    simp only [mem_permArcsOn]
    refine and_congr_right fun he => ?_
    have hs : ρ e.1 ∈ ρ.support := Perm.apply_mem_support.mpr (hY he)
    have hv : π (ρ e.1) = ρ e.1 := Perm.notMem_support.mp (Finset.mem_compl.mp (hρ hs))
    rw [Perm.mul_apply, hv]

/-- The arcs between fixed points of `π` with in- and out-degree at most one are the partial injections inside
`F × F`, `F = (supp π)ᶜ`. -/
theorem powerset_fixArcs_filter (π : Perm V) [DecidablePred (IsPartialInj (V := V))] :
    (fixArcs π).powerset.filter IsPartialInj =
      (π.supportᶜ ×ˢ π.supportᶜ).powerset.filter IsPartialInj := by
  ext P
  simp only [Finset.mem_filter, Finset.mem_powerset]
  refine and_congr_left fun hP => ⟨fun h e he => ?_, fun h e he => ?_⟩
  · have := h he
    simp only [fixArcs, Finset.mem_filter] at this
    simp [Perm.mem_support, this.2.1, this.2.2]
  · have := Finset.mem_product.mp (h he)
    simp only [Finset.mem_compl, Perm.mem_support, not_not] at this
    simp only [fixArcs, Finset.mem_filter]
    exact ⟨mem_offDiagArcs.mpr (hP.1 e he), this.1, this.2⟩

/-- If the common arcs `E_F` are not a partial injection, one of the two sums vanishes. -/
theorem lambdaSumW_mul_eq_zero_of_not_partialInj (w₀ w₁ : V → R) (P₁ P₂ EF : Finset (V × V))
    (hloop : ∀ e ∈ EF, e.1 ≠ e.2) (h : ¬ IsPartialInj EF) :
    lambdaSumW w₀ w₁ (P₁ ∪ EF) * lambdaSumW w₀ w₁ (P₂ ∪ EF) = 0 := by
  simp only [IsPartialInj, not_and_or, not_forall] at h
  rcases h with h | h | h
  · obtain ⟨e, he, hl⟩ := h; exact absurd (hloop e he) hl
  · obtain ⟨e, he, e', he', h1, hne⟩ := h
    have h2 : e.2 ≠ e'.2 := fun h2 => hne (Prod.ext h1 h2)
    obtain ⟨a, b⟩ := e; obtain ⟨a', b'⟩ := e'
    simp only at h1 h2; subst h1
    rw [lambdaSumW_eq_zero_of_out w₀ w₁ _ (Finset.mem_union_right _ he)
      (Finset.mem_union_right _ he') h2, zero_mul]
  · obtain ⟨e, he, e', he', h1, hne⟩ := h
    have h2 : e.1 ≠ e'.1 := fun h2 => hne (Prod.ext h2 h1)
    obtain ⟨a, b⟩ := e; obtain ⟨a', b'⟩ := e'
    simp only at h1 h2; subst h1
    rw [lambdaSumW_eq_zero_of_in w₀ w₁ _ (Finset.mem_union_right _ he)
      (Finset.mem_union_right _ he') h2, zero_mul]

end General

section Leibniz

variable {n : ℕ}

open Classical in
/-- **The Leibniz sum over closures.** The common arcs between fixed points of `π` are replaced by a closure
`(ρ, A')`, `supp ρ` disjoint from `supp π`; both prescribed arc sets are restrictions of `θ = π ρ`. -/
theorem leibnizSum_eq_closure (n : ℕ) :
    leibnizSum n = ∑ π : Perm (Fin n), ∑ Bσ ∈ π.support.powerset, ∑ K ∈ (univ : Finset (Fin n)).powerset,
      ∑ D ∈ π.support.powerset,
        ∑ ρ ∈ univ.filter (fun ρ : Perm (Fin n) => ρ.support ⊆ π.supportᶜ),
          ∑ A' ∈ ρ.support.powerset.filter (IsClosure ρ),
            (-1) ^ (#D + #A') * ((Perm.sign π : ℤ) : ℚ) *
              (∏ v, if v ∈ K then leibKappa n π v else leibP n π v) *
              lambdaSumW (leibW₀ K) (leibW₁ n π K) (permArcsOn (π * ρ) ((Bσ ∪ D) ∪ A')) *
              lambdaSumW (leibW₀ K) (leibW₁ n π K)
                (permArcsOn (π * ρ) (((π.support \ Bσ) ∪ D) ∪ A')) := by
  rw [leibnizSum_eq_reduced]
  refine Finset.sum_congr rfl fun π _ => Finset.sum_congr rfl fun Bσ hB => Finset.sum_congr rfl
    fun K _ => Finset.sum_congr rfl fun D hD => ?_
  have hBs := Finset.mem_powerset.mp hB
  have hDs := Finset.mem_powerset.mp hD
  set g : Finset (Fin n × Fin n) → ℚ := fun EF =>
    (-1) ^ (#D + #EF) * ((Perm.sign π : ℤ) : ℚ) *
      (∏ v, if v ∈ K then leibKappa n π v else leibP n π v) *
      lambdaSumW (leibW₀ K) (leibW₁ n π K) (permArcsOn π (Bσ ∪ D) ∪ EF) *
      lambdaSumW (leibW₀ K) (leibW₁ n π K) (permArcsOn π ((π.support \ Bσ) ∪ D) ∪ EF) with hg
  change ∑ EF ∈ (fixArcs π).powerset, g EF = _
  rw [← Finset.sum_filter_of_ne (p := IsPartialInj) (fun EF hEF hne => by
    by_contra hPI
    apply hne
    have hloop : ∀ e ∈ EF, e.1 ≠ e.2 := fun e he => by
      have := Finset.mem_powerset.mp hEF he
      simp only [fixArcs, Finset.mem_filter] at this
      exact mem_offDiagArcs.mp this.1
    rw [hg]; simp only
    rw [mul_assoc, lambdaSumW_mul_eq_zero_of_not_partialInj _ _ _ _ EF hloop hPI, mul_zero]),
    powerset_fixArcs_filter, sum_isPartialInj_subset_eq_sum_closure]
  refine Finset.sum_congr rfl fun ρ hρ => Finset.sum_congr rfl fun A' hA' => ?_
  have hρs : ρ.support ⊆ π.supportᶜ := (Finset.mem_filter.mp hρ).2
  have hA's : A' ⊆ ρ.support := (Finset.mem_filter.mp hA').2.1
  rw [hg]
  simp only
  rw [card_permArcsOn, permArcsOn_union_mul hρs (Finset.union_subset hBs hDs) hA's,
    permArcsOn_union_mul hρs (Finset.union_subset Finset.sdiff_subset hDs) hA's]

end Leibniz

end AlonTarsiOrders
