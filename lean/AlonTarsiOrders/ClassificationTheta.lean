/-
Copyright (c) 2026 Nils Juenemann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Nils Juenemann
-/
import AlonTarsiOrders.ClassificationLocal
import AlonTarsiOrders.ClassificationSplit

/-!
# The Leibniz sum indexed by one permutation (Theorem 5.5, Section 5.4)

`leibnizSum_eq_theta` rewrites the local form `leibnizSum_eq_local` as a sum over a single permutation `θ = π ρ`
and a `θ`-invariant set `U ⊆ supp θ` (the cycles of `θ` that are cycles of `π`; the other cycles are those of the
closure `ρ` of the common arcs between fixed points of `π`). This is the starting point for the exponential formula
over `θ` (`AlonTarsiOrders.ClassificationEGF`).
-/

namespace AlonTarsiOrders

open Finset Equiv

variable {n : ℕ}

open Classical in
/-- **The Leibniz sum over `(θ, U)`.** With `π = restrictPermOf θ U` (the cycles of `θ` inside `U`) and
`ρ = restrictPermOf θ (supp θ \ U)`, `B_σ, D ⊆ U` label the `π`-arcs and `(ρ, A')` is a closure. -/
theorem leibnizSum_eq_theta (n : ℕ) :
    leibnizSum n = ∑ θ : Perm (Fin n), ∑ U ∈ θ.support.powerset.filter (fun U => ∀ v, θ v ∈ U ↔ v ∈ U),
      ∑ Bσ ∈ U.powerset, ∑ D ∈ U.powerset,
        ∑ A' ∈ (θ.support \ U).powerset.filter (IsClosure (restrictPermOf θ (θ.support \ U))),
          let π := restrictPermOf θ U
          let Aσ := (Bσ ∪ D) ∪ A'
          let Aτ := ((U \ Bσ) ∪ D) ∪ A'
          (-1) ^ (#D + #A') * ((Perm.sign π : ℤ) : ℚ) *
            ((-1) ^ ((restrictPerm θ (fullCycles θ Aσ) (fullCycles_invariant θ Aσ)).cycleType.card +
                #(restrictStarts θ Aσ)) *
              (-1) ^ ((restrictPerm θ (fullCycles θ Aτ) (fullCycles_invariant θ Aτ)).cycleType.card +
                #(restrictStarts θ Aτ))) *
            ∑ μσ ∈ markSet (Aσ ∪ Aσ.image θ) #(restrictStarts θ Aσ),
              ∑ μτ ∈ markSet (Aτ ∪ Aτ.image θ) #(restrictStarts θ Aτ),
                ∏ v, leibPsi n π (Aσ ∪ Aσ.image θ) (Aτ ∪ Aτ.image θ) μσ μτ v := by
  rw [leibnizSum_eq_local]
  have hmove : ∀ π : Perm (Fin n),
      (∑ Bσ ∈ π.support.powerset, ∑ D ∈ π.support.powerset,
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
                  ∏ v, leibPsi n π (Aσ ∪ Aσ.image θ) (Aτ ∪ Aτ.image θ) μσ μτ v) =
      ∑ ρ ∈ univ.filter (fun ρ : Perm (Fin n) => ρ.support ⊆ π.supportᶜ),
        ∑ Bσ ∈ π.support.powerset, ∑ D ∈ π.support.powerset,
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
                  ∏ v, leibPsi n π (Aσ ∪ Aσ.image θ) (Aτ ∪ Aτ.image θ) μσ μτ v :=
    fun π => sum_comm_three _ _ _ _
  rw [Finset.sum_congr rfl fun π _ => hmove π]
  refine (sum_disjoint_pairs_eq _).trans ?_
  refine Finset.sum_congr rfl fun θ _ => Finset.sum_congr (by ext; simp) fun U hU => ?_
  obtain ⟨hUs, hinv⟩ := Finset.mem_filter.mp hU
  have hUs' := Finset.mem_powerset.mp hUs
  have h1 : (restrictPermOf θ U).support = U := support_restrictPermOf hinv hUs'
  have h2 : restrictPermOf θ U * restrictPermOf θ (θ.support \ U) = θ := restrictPermOf_mul_compl hinv
  have h3 : (restrictPermOf θ (θ.support \ U)).support = θ.support \ U :=
    support_restrictPermOf (sdiff_invariant hinv) Finset.sdiff_subset
  simp only [h1, h2, h3]
