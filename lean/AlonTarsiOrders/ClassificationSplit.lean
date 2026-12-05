/-
Copyright (c) 2026 Nils Juenemann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Nils Juenemann
-/
import AlonTarsiOrders.ClassificationRestrict

/-!
# Pairs of permutations with disjoint supports (Theorem 5.5, Section 5.4)

A generic reindexing for the Leibniz route to Theorem 5.5: pairs `(π, ρ)` of permutations with disjoint supports
correspond to pairs `(θ, U)` of a permutation `θ = π ρ` and a `θ`-invariant set `U = supp π ⊆ supp θ` (a union
of cycles of `θ`), with `π = θ|_U` and `ρ = θ|_{supp θ \ U}` as permutations (`restrictPermOf`).
-/

namespace AlonTarsiOrders

open Finset Equiv

variable {V : Type*} [Fintype V] [DecidableEq V]

open Classical in
/-- The permutation agreeing with `θ` on `U` and fixing the other vertices, if `U` is `θ`-invariant
(otherwise `1`). -/
noncomputable def restrictPermOf (θ : Perm V) (U : Finset V) : Perm V :=
  if h : ∀ v, θ v ∈ U ↔ v ∈ U then restrictPerm θ U h else 1

theorem restrictPermOf_eq {θ : Perm V} {U : Finset V} (h : ∀ v, θ v ∈ U ↔ v ∈ U) :
    restrictPermOf θ U = restrictPerm θ U h := by
  classical
  unfold restrictPermOf; rw [dite_eq_left h]

theorem support_restrictPerm {θ : Perm V} {U : Finset V} (h : ∀ v, θ v ∈ U ↔ v ∈ U) (hU : U ⊆ θ.support) :
    (restrictPerm θ U h).support = U := by
  ext v
  rw [Perm.mem_support]
  by_cases hv : v ∈ U
  · rw [restrictPerm_apply_of_mem h hv]
    exact ⟨fun _ => hv, fun _ => Perm.mem_support.mp (hU hv)⟩
  · rw [restrictPerm_apply_of_notMem h hv]
    exact ⟨fun h' => absurd rfl h', fun h' => absurd h' hv⟩

/-- The support of a permutation is invariant. -/
theorem support_invariant (θ : Perm V) : ∀ v, θ v ∈ θ.support ↔ v ∈ θ.support :=
  fun _ => Perm.apply_mem_support

theorem sdiff_invariant {θ : Perm V} {U : Finset V} (h : ∀ v, θ v ∈ U ↔ v ∈ U) :
    ∀ v, θ v ∈ θ.support \ U ↔ v ∈ θ.support \ U := by
  intro v
  simp only [Finset.mem_sdiff, Perm.apply_mem_support, h v]

/-- For `π, ρ` with disjoint supports, restricting `π ρ` to `supp π` and to the rest gives back `π` and `ρ`. -/
theorem restrictPermOf_mul_of_support_subset {π ρ : Perm V} (hp : ρ.support ⊆ π.supportᶜ) :
    restrictPermOf (π * ρ) π.support = π ∧
      restrictPermOf (π * ρ) ((π * ρ).support \ π.support) = ρ := by
  have hdisj : Perm.Disjoint π ρ := by
    intro v
    by_cases hv : v ∈ ρ.support
    · left; exact Perm.notMem_support.mp (Finset.mem_compl.mp (hp hv))
    · right; exact Perm.notMem_support.mp hv
  have hinv : ∀ v, (π * ρ) v ∈ π.support ↔ v ∈ π.support := by
    intro v
    rw [Perm.mul_apply]
    by_cases hv : v ∈ π.support
    · have hρv : ρ v = v := Perm.notMem_support.mp (fun h => Finset.mem_compl.mp (hp h) hv)
      rw [hρv]; exact ⟨fun _ => hv, fun _ => Perm.apply_mem_support.mpr hv⟩
    · refine ⟨fun h => ?_, fun h => by exfalso; exact hv (by simpa using h)⟩
      by_cases hvρ : v ∈ ρ.support
      · have h1 : ρ v ∈ ρ.support := Perm.apply_mem_support.mpr hvρ
        have h2 : π (ρ v) = ρ v := Perm.notMem_support.mp (Finset.mem_compl.mp (hp h1))
        rw [h2] at h; exact absurd h (Finset.mem_compl.mp (hp h1))
      · rw [Perm.notMem_support.mp hvρ] at h; exact absurd (Perm.apply_mem_support.mp h) hv
  have hsd : (π * ρ).support \ π.support = ρ.support := by
    rw [hdisj.support_mul]; ext v
    simp only [Finset.mem_sdiff, Finset.mem_union]
    constructor
    · rintro ⟨h | h, h'⟩; · exact absurd h h'
      · exact h
    · intro h; exact ⟨Or.inr h, Finset.mem_compl.mp (hp h)⟩
  refine ⟨?_, ?_⟩
  · rw [restrictPermOf_eq hinv]
    ext v
    by_cases hv : v ∈ π.support
    · rw [restrictPerm_apply_of_mem hinv hv, Perm.mul_apply,
        Perm.notMem_support.mp (fun h => Finset.mem_compl.mp (hp h) hv)]
    · rw [restrictPerm_apply_of_notMem hinv hv, Perm.notMem_support.mp hv]
  · have hinv' := sdiff_invariant hinv
    rw [restrictPermOf_eq hinv']
    ext v
    by_cases hv : v ∈ (π * ρ).support \ π.support
    · rw [restrictPerm_apply_of_mem hinv' hv, Perm.mul_apply]
      rw [hsd] at hv
      exact Perm.notMem_support.mp (Finset.mem_compl.mp (hp (Perm.apply_mem_support.mpr hv)))
    · rw [restrictPerm_apply_of_notMem hinv' hv]
      rw [hsd] at hv
      exact (Perm.notMem_support.mp hv).symm

/-- For a `θ`-invariant `U ⊆ supp θ`, the restrictions to `U` and to `supp θ \ U` multiply to `θ`. -/
theorem restrictPermOf_mul_compl {θ : Perm V} {U : Finset V} (hinv : ∀ v, θ v ∈ U ↔ v ∈ U) :
    restrictPermOf θ U * restrictPermOf θ (θ.support \ U) = θ := by
  rw [restrictPermOf_eq hinv, restrictPermOf_eq (sdiff_invariant hinv)]
  ext v
  rw [Perm.mul_apply]
  by_cases hvU : v ∈ U
  · have : v ∉ θ.support \ U := fun h => (Finset.mem_sdiff.mp h).2 hvU
    rw [restrictPerm_apply_of_notMem (sdiff_invariant hinv) this, restrictPerm_apply_of_mem hinv hvU]
  · by_cases hvS : v ∈ θ.support
    · have h1 : v ∈ θ.support \ U := Finset.mem_sdiff.mpr ⟨hvS, hvU⟩
      rw [restrictPerm_apply_of_mem (sdiff_invariant hinv) h1,
        restrictPerm_apply_of_notMem hinv (fun h => hvU ((hinv v).mp h))]
    · have h1 : v ∉ θ.support \ U := fun h => hvS (Finset.mem_sdiff.mp h).1
      rw [restrictPerm_apply_of_notMem (sdiff_invariant hinv) h1, restrictPerm_apply_of_notMem hinv hvU,
        Perm.notMem_support.mp hvS]

theorem support_restrictPermOf {θ : Perm V} {U : Finset V} (hinv : ∀ v, θ v ∈ U ↔ v ∈ U)
    (hU : U ⊆ θ.support) : (restrictPermOf θ U).support = U := by
  rw [restrictPermOf_eq hinv, support_restrictPerm hinv hU]

open Classical in
/-- **Reindexing pairs with disjoint supports.** -/
theorem sum_disjoint_pairs_eq {M : Type*} [AddCommMonoid M] (f : Perm V → Perm V → M) :
    ∑ π : Perm V, ∑ ρ ∈ univ.filter (fun ρ : Perm V => ρ.support ⊆ π.supportᶜ), f π ρ =
      ∑ θ : Perm V, ∑ U ∈ θ.support.powerset.filter (fun U => ∀ v, θ v ∈ U ↔ v ∈ U),
        f (restrictPermOf θ U) (restrictPermOf θ (θ.support \ U)) := by
  rw [Finset.sum_sigma', Finset.sum_sigma']
  refine Finset.sum_bij' (fun p _ => ⟨p.1 * p.2, p.1.support⟩)
    (fun q _ => ⟨restrictPermOf q.1 q.2, restrictPermOf q.1 (q.1.support \ q.2)⟩) ?_ ?_ ?_ ?_ ?_
  · rintro ⟨π, ρ⟩ hp
    simp only [Finset.mem_sigma, Finset.mem_univ, Finset.mem_filter, true_and] at hp
    have hdisj : Perm.Disjoint π ρ := by
      intro v
      by_cases hv : v ∈ ρ.support
      · left; exact Perm.notMem_support.mp (Finset.mem_compl.mp (hp hv))
      · right; exact Perm.notMem_support.mp hv
    simp only [Finset.mem_sigma, Finset.mem_univ, Finset.mem_filter, Finset.mem_powerset, true_and]
    refine ⟨by rw [hdisj.support_mul]; exact Finset.subset_union_left, fun v => ?_⟩
    rw [Perm.mul_apply]
    by_cases hv : v ∈ π.support
    · have hρv : ρ v = v := Perm.notMem_support.mp (fun h => Finset.mem_compl.mp (hp h) hv)
      rw [hρv]; exact ⟨fun _ => hv, fun _ => Perm.apply_mem_support.mpr hv⟩
    · refine ⟨fun h => ?_, fun h => by exfalso; exact hv (by simpa using h)⟩
      by_cases hvρ : v ∈ ρ.support
      · have h1 : ρ v ∈ ρ.support := Perm.apply_mem_support.mpr hvρ
        have h2 : π (ρ v) = ρ v := Perm.notMem_support.mp (Finset.mem_compl.mp (hp h1))
        rw [h2] at h; exact absurd h (Finset.mem_compl.mp (hp h1))
      · rw [Perm.notMem_support.mp hvρ] at h; exact absurd (Perm.apply_mem_support.mp h) hv
  · rintro ⟨θ, U⟩ hq
    simp only [Finset.mem_sigma, Finset.mem_univ, Finset.mem_filter, Finset.mem_powerset, true_and] at hq
    obtain ⟨hU, hinv⟩ := hq
    simp only [Finset.mem_sigma, Finset.mem_univ, Finset.mem_filter, true_and]
    rw [restrictPermOf_eq hinv, restrictPermOf_eq (sdiff_invariant hinv),
      support_restrictPerm hinv hU, support_restrictPerm (sdiff_invariant hinv) Finset.sdiff_subset]
    intro v hv
    exact Finset.mem_compl.mpr (Finset.mem_sdiff.mp hv).2
  · rintro ⟨π, ρ⟩ hp
    simp only [Finset.mem_sigma, Finset.mem_univ, Finset.mem_filter, true_and] at hp
    obtain ⟨h1, h2⟩ := restrictPermOf_mul_of_support_subset hp
    simp only [h1, h2]
  · rintro ⟨θ, U⟩ hq
    simp only [Finset.mem_sigma, Finset.mem_univ, Finset.mem_filter, Finset.mem_powerset, true_and] at hq
    obtain ⟨hU, hinv⟩ := hq
    simp only
    rw [restrictPermOf_eq hinv, restrictPermOf_eq (sdiff_invariant hinv), support_restrictPerm hinv hU]
    congr 1
    ext v
    rw [Perm.mul_apply]
    by_cases hvU : v ∈ U
    · have : v ∉ θ.support \ U := fun h => (Finset.mem_sdiff.mp h).2 hvU
      rw [restrictPerm_apply_of_notMem (sdiff_invariant hinv) this, restrictPerm_apply_of_mem hinv hvU]
    · by_cases hvS : v ∈ θ.support
      · have h1 : v ∈ θ.support \ U := Finset.mem_sdiff.mpr ⟨hvS, hvU⟩
        rw [restrictPerm_apply_of_mem (sdiff_invariant hinv) h1,
          restrictPerm_apply_of_notMem hinv (fun h => hvU ((hinv v).mp h))]
      · have h1 : v ∉ θ.support \ U := fun h => hvS (Finset.mem_sdiff.mp h).1
        rw [restrictPerm_apply_of_notMem (sdiff_invariant hinv) h1, restrictPerm_apply_of_notMem hinv hvU,
          Perm.notMem_support.mp hvS]
  · rintro ⟨π, ρ⟩ hp
    simp only [Finset.mem_sigma, Finset.mem_univ, Finset.mem_filter, true_and] at hp
    obtain ⟨h1, h2⟩ := restrictPermOf_mul_of_support_subset hp
    simp only [h1, h2]

end AlonTarsiOrders
