/-
Copyright (c) 2026 Nils Juenemann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Nils Juenemann
-/
import AlonTarsiOrders.ClassificationLocal
import AlonTarsiOrders.ClassificationGF

/-!
# Marks as nilpotent variables (Theorem 5.5, Section 5.4)

The sum over the marks `μ ∈ markSet W q` of one layer (no mark or one mark outside `W` if `q = 0`, no mark if
`q = 1`, nothing if `q ≥ 2`) is the functional `x ↦ x.fst + x.snd` applied to `ε^q ∏_v (h_v + [v ∉ W] ε m_v)` in
the dual numbers (`sum_markSet_eq`). Applied to both layers, with `s` for `σ` and `t` for `τ`:
`∑_{μ_σ, μ_τ} ∏_v ψ_v = L(s^{q_σ} t^{q_τ} ∏_v Ψ_v)` (`sum_markSet_leibPsi`).
-/

namespace AlonTarsiOrders

namespace ClassificationGF

open Finset Equiv TrivSqZeroExt ClassificationPowers

section Dual

variable {R : Type*} [CommRing R] {V : Type*} [Fintype V] [DecidableEq V]

/-- `x ↦ x.fst + x.snd` on the dual numbers. -/
def Leps (x : DualNumber R) : R := x.fst + x.snd

theorem Leps_add (x y : DualNumber R) : Leps (x + y) = Leps x + Leps y := by simp [Leps]; ring

theorem Leps_sum {ι : Type*} (s : Finset ι) (f : ι → DualNumber R) :
    Leps (∑ i ∈ s, f i) = ∑ i ∈ s, Leps (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [Leps]
  | @insert a s ha ih => rw [Finset.sum_insert ha, Finset.sum_insert ha, Leps_add, ih]

theorem prod_dual (s : Finset V) (f : V → DualNumber R) :
    (∏ v ∈ s, f v).fst = ∏ v ∈ s, (f v).fst ∧
      (∏ v ∈ s, f v).snd = ∑ u ∈ s, (f u).snd * ∏ v ∈ s.erase u, (f v).fst := by
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    rw [Finset.prod_insert ha, fst_mul, snd_mul, ih.1, ih.2, Finset.prod_insert ha, Finset.sum_insert ha,
      Finset.erase_insert ha]
    refine ⟨rfl, ?_⟩
    have hs : ∑ u ∈ s, (f u).snd * ∏ v ∈ (insert a s).erase u, (f v).fst =
        ∑ u ∈ s, (f a).fst * ((f u).snd * ∏ v ∈ s.erase u, (f v).fst) := by
      refine Finset.sum_congr rfl fun u hu => ?_
      have hua : u ≠ a := fun h => ha (h ▸ hu)
      rw [Finset.erase_insert_of_ne hua.symm, Finset.prod_insert (fun h => ha (Finset.mem_of_mem_erase h))]
      ring
    simp only [smul_eq_mul, MulOpposite.smul_eq_mul_unop, MulOpposite.unop_op]
    rw [hs, ← Finset.mul_sum]
    ring

/-- **The marks of one layer.** For `h μ v` depending on `μ` only through `μ = some v`,
`∑_{μ ∈ markSet W q} ∏_v h μ v = Leps (ε^q ∏_v (h none v + [v ∉ W] ε h (some v) v))`. -/
theorem sum_markSet_eq (W : Finset V) (q : ℕ) (h : Option V → V → R)
    (hloc : ∀ μ v, μ ≠ some v → h μ v = h none v) :
    ∑ μ ∈ markSet W q, ∏ v, h μ v =
      Leps ((DualNumber.eps : DualNumber R) ^ q *
        ∏ v, (inl (h none v) + inr (if v ∈ W then 0 else h (some v) v))) := by
  obtain ⟨h1, h2⟩ := prod_dual univ (fun v => (inl (h none v) + inr (if v ∈ W then 0 else h (some v) v) :
    DualNumber R))
  simp only [fst_add, fst_inl, fst_inr, add_zero, snd_add, snd_inl, snd_inr, zero_add] at h1 h2
  rcases q with _ | _ | q
  · rw [markSet, if_pos rfl, Finset.sum_insertNone, pow_zero, one_mul, Leps, h1, h2]
    congr 1
    rw [← Finset.sum_filter_add_sum_filter_not (univ : Finset V) (fun u => u ∈ W)
      (fun x => (if x ∈ W then 0 else h (some x) x) * ∏ v ∈ univ.erase x, h none v)]
    rw [Finset.sum_eq_zero (s := univ.filter (· ∈ W)) (fun u hu => by
      rw [Finset.mem_filter] at hu; simp [hu.2]), zero_add]
    have : univ.filter (fun u => u ∉ W) = univ \ W := by ext; simp
    rw [this]
    refine Finset.sum_congr rfl fun u hu => ?_
    have huW : u ∉ W := (Finset.mem_sdiff.1 hu).2
    rw [if_neg huW, ← Finset.mul_prod_erase univ _ (Finset.mem_univ u)]
    congr 1
    refine Finset.prod_congr rfl fun v hv => hloc _ _ ?_
    simpa using (Finset.ne_of_mem_erase hv).symm
  · have hm : markSet W (0 + 1) = {none} := by simp [markSet]
    rw [hm, Finset.sum_singleton, zero_add, pow_one, Leps]
    simp only [DualNumber.eps, fst_mul, snd_mul, fst_inr, snd_inr, zero_mul, smul_eq_mul, zero_add,
      MulOpposite.smul_eq_mul_unop, MulOpposite.unop_op, mul_one, h1, one_mul, mul_zero]
  · have hm : markSet W (q + 1 + 1) = ∅ := by simp [markSet]
    rw [hm, Finset.sum_empty]
    have : (DualNumber.eps : DualNumber R) ^ (q + 1 + 1) = 0 := by
      rw [pow_succ, pow_succ, mul_assoc, DualNumber.eps_mul_eps, mul_zero]
    rw [this, zero_mul, Leps, fst_zero, snd_zero, add_zero]

end Dual

section Leibniz

variable {n : ℕ}

/-- The vertex factor of both layers: `ψ + t [v ∉ W_τ] ψ_τ + s [v ∉ W_σ] ψ_σ + s t [v ∉ W_σ ∪ W_τ] ψ_στ`. -/
noncomputable def PsiA (n : ℕ) (π : Perm (Fin n)) (Wσ Wτ : Finset (Fin n)) (v : Fin n) : LA :=
  mkA (leibPsi n π Wσ Wτ none none v)
    (if v ∈ Wτ then 0 else leibPsi n π Wσ Wτ none (some v) v)
    (if v ∈ Wσ then 0 else leibPsi n π Wσ Wτ (some v) none v)
    (if v ∈ Wσ then 0 else if v ∈ Wτ then 0 else leibPsi n π Wσ Wτ (some v) (some v) v)

theorem leibPsi_loc_σ (π : Perm (Fin n)) (Wσ Wτ : Finset (Fin n)) (μσ μτ : Option (Fin n)) (v : Fin n)
    (h : μσ ≠ some v) : leibPsi n π Wσ Wτ μσ μτ v = leibPsi n π Wσ Wτ none μτ v := by
  simp [leibPsi, layerMarkWeight, h]

theorem leibPsi_loc_τ (π : Perm (Fin n)) (Wσ Wτ : Finset (Fin n)) (μσ μτ : Option (Fin n)) (v : Fin n)
    (h : μτ ≠ some v) : leibPsi n π Wσ Wτ μσ μτ v = leibPsi n π Wσ Wτ μσ none v := by
  simp [leibPsi, layerMarkWeight, h]

/-- **The marks of both layers.** -/
theorem sum_markSet_leibPsi (π : Perm (Fin n)) (Wσ Wτ : Finset (Fin n)) (qσ qτ : ℕ) :
    ∑ μσ ∈ markSet Wσ qσ, ∑ μτ ∈ markSet Wτ qτ, ∏ v, leibPsi n π Wσ Wτ μσ μτ v =
      Lfun (mkA 0 0 1 0 ^ qσ * mkA 0 1 0 0 ^ qτ * ∏ v, PsiA n π Wσ Wτ v) := by
  set G : Option (Fin n) → Fin n → DualNumber ℚ := fun μσ v =>
    inl (leibPsi n π Wσ Wτ μσ none v) + inr (if v ∈ Wτ then 0 else leibPsi n π Wσ Wτ μσ (some v) v) with hG
  have h1 : ∀ μσ, ∑ μτ ∈ markSet Wτ qτ, ∏ v, leibPsi n π Wσ Wτ μσ μτ v =
      Leps ((DualNumber.eps : DualNumber ℚ) ^ qτ * ∏ v, G μσ v) :=
    fun μσ => sum_markSet_eq Wτ qτ (fun μτ v => leibPsi n π Wσ Wτ μσ μτ v)
      (fun μτ v h => leibPsi_loc_τ π Wσ Wτ μσ μτ v h)
  simp_rw [h1]
  rw [← Leps_sum, ← Finset.mul_sum]
  have h2 := sum_markSet_eq (R := DualNumber ℚ) Wσ qσ G (fun μ v h => by
    simp only [hG, leibPsi_loc_σ π Wσ Wτ μ none v h, leibPsi_loc_σ π Wσ Wτ μ (some v) v h])
  rw [h2]
  set Y : LA := (DualNumber.eps : LA) ^ qσ * ∏ v, (inl (G none v) + inr (if v ∈ Wσ then 0 else G (some v) v))
    with hY
  have hD : ∀ v, (inl (G none v) + inr (if v ∈ Wσ then 0 else G (some v) v) : LA) = PsiA n π Wσ Wτ v := by
    intro v
    refine LA_ext ?_ ?_ ?_ ?_ <;> by_cases hσ : v ∈ Wσ <;> by_cases hτ : v ∈ Wτ <;> simp [hG, PsiA, hσ, hτ]
  have heps : (DualNumber.eps : LA) = mkA 0 0 1 0 := by
    rw [show (DualNumber.eps : LA) = inr 1 from rfl]
    exact LA_ext (by simp) (by simp) (by simp) (by simp)
  have heps' : (inl (DualNumber.eps : DualNumber ℚ) : LA) = mkA 0 1 0 0 := by
    rw [show (DualNumber.eps : DualNumber ℚ) = inr 1 from rfl]
    exact LA_ext (by simp) (by simp) (by simp) (by simp)
  have hfin : mkA 0 0 1 0 ^ qσ * mkA 0 1 0 0 ^ qτ * ∏ v, PsiA n π Wσ Wτ v =
      inl ((DualNumber.eps : DualNumber ℚ) ^ qτ) * Y := by
    rw [hY, ← heps, ← heps', ← Finset.prod_congr rfl (fun v _ => hD v), TrivSqZeroExt.inl_pow]
    ring
  rw [hfin]
  simp only [Leps, Lfun, fst_mul, snd_mul, fst_inl, snd_inl, fst_add, snd_add, smul_eq_mul,
    MulOpposite.smul_eq_mul_unop, MulOpposite.unop_op, zero_mul, mul_zero, add_zero, zero_smul, smul_zero]
  ring

end Leibniz


end ClassificationGF

end AlonTarsiOrders
