/-
Copyright (c) 2026 Nils Juenemann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Nils Juenemann
-/
import AlonTarsiOrders.ClassificationExpansion

/-!
# Leibniz expansion of the pair sum `S_n` (Theorem 5.5, Section 5.3)

This file expands the sum `S_n` of Theorem 5.5 of the paper (`pairSum n`) by the Leibniz formula for
`det (n I - L_{σ ∪ τ})`, as in Steps 1 and 2 of the proof of Theorem 5.5 in the paper (an expansion into forests by
Lemma 5.3 is in `AlonTarsiOrders.ClassificationExpansion`, kept for reference). It is the first step of the route to
Theorem 5.5 described in `AlonTarsiOrders.Classification`, whose classification has no trees. Where the paper
applies equation (5.1) (the two-layer form of Lemma 5.4, by linearity in the vertex factors `h_v`), Lean decouples
`h_v` explicitly with an extra sum over a set `K` of vertices.

## The expansion

For arc-disjoint `σ, τ`, the matrix `n I - L_{σ ∪ τ}` has diagonal entries `n - d_v` and off-diagonal entries
`[σ v = w] + [τ v = w]` (`matrix_entry_eq`). By the Leibniz formula,
`det (n I - L_{σ ∪ τ}) = ∑_π sign π ∏_v M_{v, π v}` (`det_eq_sum_leibProd`). For a vertex moved by `π`, the factor
`[σ v = π v] + [τ v = π v]` is expanded by choosing a set `B_σ ⊆ S_π` of vertices whose `π`-arc is used by `σ`, the
other moved vertices `B_τ = S_π \ B_σ` using `τ`. The vertex weights are
`h_v(s, t) = λ(s + t) (n - s - t)` for `π v = v` and `h_v(s, t) = λ(s + t)` otherwise (`s = [v ∈ S_σ]`,
`t = [v ∈ S_τ]`), and they are decoupled as `h_v(s, t) = p_v ℓ_v(s) ℓ_v(t) + κ_v s t` with
`p_v = n`, `ℓ_v(1) = a (n - 1) / n`, `κ_v = 1/(n-3) - a^2 (n-1)^2 / n` for `π v = v` and
`p_v = 1`, `ℓ_v(1) = a`, `κ_v = κ` otherwise (`ℓ_v(0) = 1`, `a = 1/(n-2)`); expanding the product over `v` introduces
a set `K` of vertices (weight `κ_v s t`). Arc-disjointness is removed by inclusion-exclusion over the common arcs `E`
as in Step 2 of the proof of Theorem 5.5. The result (`pairSum_eq_leibnizSum`) is
`S_n = ∑_{E, π, B_σ, K} (-1)^{|E|} sign π ∏_v c_v Λ_W(E ∪ π|_{B_σ}) Λ_W(E ∪ π|_{B_τ})`,
with `c_v = κ_v` (`v ∈ K`) or `p_v` (`v ∉ K`) and the weighted sign-cancellation sums
`Λ_W(P) = ∑_{σ ⊇ P} (-1)^{c(σ)} ∏_v w_v(σ)` (`lambdaSumW`), where `w_v(σ) = 1` or `0` for `v ∈ K`
(moved or fixed by `σ`) and `ℓ_v(1)` or `1` for `v ∉ K`.
-/

namespace AlonTarsiOrders

open Finset Equiv

section Weighted

variable {V : Type*} [Fintype V] [DecidableEq V] {R : Type*} [CommRing R]

open Classical in
/-- The weighted sign-cancellation sum `Λ_W(P) = ∑_{σ ⊇ P} (-1)^{c(σ)} ∏_v w_v(σ)`, where `w_v(σ) = w₁ v` if `σ`
moves `v` and `w₀ v` otherwise. For `w₀ v = [v ∉ K]` and `w₁ v = a^{[v ∉ K]}` it is `Λ(P, K)` of Lemma 5.4. -/
noncomputable def lambdaSumW (w₀ w₁ : V → R) (P : Finset (V × V)) : R :=
  ∑ σ : Perm V, if ContainsArcs σ P then
    (-1) ^ σ.cycleType.card * ∏ v, (if v ∈ σ.support then w₁ v else w₀ v) else 0

/-- The arcs `(v, π v)`, `v ∈ B`, of a permutation `π` on a set `B` of vertices. -/
def permArcsOn (π : Perm V) (B : Finset V) : Finset (V × V) :=
  B.image fun v => (v, π v)

omit [Fintype V] in
theorem containsArcs_permArcsOn {σ π : Perm V} {B : Finset V} :
    ContainsArcs σ (permArcsOn π B) ↔ ∀ v ∈ B, σ v = π v := by
  simp [ContainsArcs, permArcsOn]

/-- For arc-disjoint `σ, τ`, the out-degree of `v` in `σ ∪ τ` is `d_v = [v ∈ S_σ] + [v ∈ S_τ]`. -/
theorem card_out_permArcs_union {σ τ : Perm V} (h : ArcDisjoint σ τ) (v : V) :
    Fintype.card {w // (v, w) ∈ permArcs σ ∪ permArcs τ} = supportDeg σ τ v := by
  rw [Fintype.card_subtype]
  have hmem : ∀ w, (v, w) ∈ permArcs σ ∪ permArcs τ ↔ (v ≠ w ∧ σ v = w) ∨ (v ≠ w ∧ τ v = w) := by
    intro w; simp [mem_permArcs]
  by_cases hs : σ v = v <;> by_cases ht : τ v = v
  · have : univ.filter (fun w => (v, w) ∈ permArcs σ ∪ permArcs τ) = ∅ := by
      ext w; simp only [mem_filter, mem_univ, true_and, hmem, Finset.notMem_empty, iff_false]
      rintro (⟨h1, h2⟩ | ⟨h1, h2⟩)
      · exact h1 (hs ▸ h2)
      · exact h1 (ht ▸ h2)
    rw [this]; simp [supportDeg, Perm.mem_support, hs, ht]
  · have : univ.filter (fun w => (v, w) ∈ permArcs σ ∪ permArcs τ) = {τ v} := by
      ext w; simp only [mem_filter, mem_univ, true_and, hmem, mem_singleton]
      constructor
      · rintro (⟨h1, h2⟩ | ⟨h1, h2⟩)
        · exact absurd (hs ▸ h2) h1
        · exact h2.symm
      · rintro rfl; exact Or.inr ⟨Ne.symm ht, rfl⟩
    rw [this]; simp [supportDeg, Perm.mem_support, hs, ht]
  · have : univ.filter (fun w => (v, w) ∈ permArcs σ ∪ permArcs τ) = {σ v} := by
      ext w; simp only [mem_filter, mem_univ, true_and, hmem, mem_singleton]
      constructor
      · rintro (⟨h1, h2⟩ | ⟨h1, h2⟩)
        · exact h2.symm
        · exact absurd (ht ▸ h2) h1
      · rintro rfl; exact Or.inl ⟨Ne.symm hs, rfl⟩
    rw [this]; simp [supportDeg, Perm.mem_support, hs, ht]
  · have hne : σ v ≠ τ v := fun he => hs (h v he)
    have : univ.filter (fun w => (v, w) ∈ permArcs σ ∪ permArcs τ) = {σ v, τ v} := by
      ext w; simp only [mem_filter, mem_univ, true_and, hmem, mem_insert, mem_singleton]
      constructor
      · rintro (⟨h1, h2⟩ | ⟨h1, h2⟩)
        · exact Or.inl h2.symm
        · exact Or.inr h2.symm
      · rintro (rfl | rfl)
        · exact Or.inl ⟨Ne.symm hs, rfl⟩
        · exact Or.inr ⟨Ne.symm ht, rfl⟩
    rw [this, Finset.card_pair hne]
    simp [supportDeg, Perm.mem_support, hs, ht]

end Weighted

section Leibniz

variable {n : ℕ}

/-- The entries of `n I - L_{σ ∪ τ}` for arc-disjoint `σ, τ`: `n - d_v` on the diagonal and
`[σ v = w] + [τ v = w]` off the diagonal. -/
theorem matrix_entry_eq {σ τ : Perm (Fin n)} (h : ArcDisjoint σ τ) (v w : Fin n) :
    ((n : ℚ) • (1 : Matrix (Fin n) (Fin n) ℚ) -
        outLaplacian ℚ (arcSetHead (permArcs σ ∪ permArcs τ))) v w =
      if v = w then (n : ℚ) - supportDeg σ τ v
      else (if σ v = w then 1 else 0) + (if τ v = w then 1 else 0) := by
  simp only [outLaplacian, Matrix.sub_apply, Matrix.smul_apply, Matrix.one_apply, Matrix.diagonal_apply,
    adjMatrix_arcSetHead_apply, smul_eq_mul]
  by_cases hvw : v = w
  · subst hvw
    have hl : (v, v) ∉ permArcs σ ∪ permArcs τ := by simp [mem_permArcs]
    simp only [ite_true, hl, ite_false, card_out_permArcs_union h v, mul_one, sub_zero]
  · simp only [hvw, ite_false, mul_zero, zero_sub, sub_neg_eq_add, zero_add]
    have hmem : (v, w) ∈ permArcs σ ∪ permArcs τ ↔ σ v = w ∨ τ v = w := by
      simp [mem_permArcs, hvw]
    by_cases h1 : σ v = w <;> by_cases h2 : τ v = w
    · exact absurd ((h v (h1.trans h2.symm)).symm.trans h1) hvw
    · simp [hmem, h1, h2]
    · simp [hmem, h1, h2]
    · simp [hmem, h1, h2]

/-- The Leibniz product `∏_v M_{v, π v}` for the matrix `M` with diagonal entries `n - d_v` and off-diagonal
entries `[σ v = w] + [τ v = w]` (defined for all pairs `σ, τ`). -/
noncomputable def leibProd (n : ℕ) (σ τ π : Perm (Fin n)) : ℚ :=
  ∏ v, if v = π v then (n : ℚ) - supportDeg σ τ v
    else (if σ v = π v then 1 else 0) + (if τ v = π v then 1 else 0)

/-- **Leibniz formula** for `det (n I - L_{σ ∪ τ})`, `σ, τ` arc-disjoint. -/
theorem det_eq_sum_leibProd {σ τ : Perm (Fin n)} (h : ArcDisjoint σ τ) :
    ((n : ℚ) • (1 : Matrix (Fin n) (Fin n) ℚ) -
        outLaplacian ℚ (arcSetHead (permArcs σ ∪ permArcs τ))).det =
      ∑ π : Perm (Fin n), ((Perm.sign π : ℤ) : ℚ) * leibProd n σ τ π := by
  rw [← Matrix.det_transpose, Matrix.det_apply']
  refine Finset.sum_congr rfl fun π _ => ?_
  simp only [leibProd, Matrix.transpose_apply, matrix_entry_eq h]

/-- The factor `p_v` of the decoupled vertex weight: `n` if `π` fixes `v`, `1` otherwise. -/
noncomputable def leibP (n : ℕ) (π : Perm (Fin n)) (v : Fin n) : ℚ :=
  if π v = v then n else 1

/-- The factor `ℓ_v(1)` of the decoupled vertex weight: `a (n - 1) / n` if `π` fixes `v`, `a` otherwise. -/
noncomputable def leibL (n : ℕ) (π : Perm (Fin n)) (v : Fin n) : ℚ :=
  if π v = v then ladderA n * ((n : ℚ) - 1) / n else ladderA n

/-- The factor `κ_v` of the decoupled vertex weight: `1/(n-3) - a^2 (n-1)^2 / n` if `π` fixes `v`, `κ` otherwise. -/
noncomputable def leibKappa (n : ℕ) (π : Perm (Fin n)) (v : Fin n) : ℚ :=
  if π v = v then 1 / ((n : ℚ) - 3) - ladderA n ^ 2 * ((n : ℚ) - 1) ^ 2 / n else ladderKappa n

/-- The weight `w₀` (vertex fixed by the layer): `0` on `K`, `1` off `K`. -/
noncomputable def leibW₀ (K : Finset (Fin n)) (v : Fin n) : ℚ :=
  if v ∈ K then 0 else 1

/-- The weight `w₁` (vertex moved by the layer): `1` on `K`, `ℓ_v(1)` off `K`. -/
noncomputable def leibW₁ (n : ℕ) (π : Perm (Fin n)) (K : Finset (Fin n)) (v : Fin n) : ℚ :=
  if v ∈ K then 1 else leibL n π v

/-- The decoupling of the vertex weights:
`λ(d_v) (n - d_v) = n ℓ(s) ℓ(t) + κ_v s t` for `π v = v` and `λ(d_v) = ℓ(s) ℓ(t) + κ s t` otherwise. -/
theorem vertexWeight_decouple (hn : (n : ℚ) ≠ 0) (hn2 : (n : ℚ) - 2 ≠ 0) (σ τ π : Perm (Fin n)) (v : Fin n) :
    ladderLam n (supportDeg σ τ v) * (if π v = v then (n : ℚ) - supportDeg σ τ v else 1) =
      leibKappa n π v * (if v ∈ σ.support then 1 else 0) * (if v ∈ τ.support then 1 else 0) +
        leibP n π v * (if v ∈ σ.support then leibL n π v else 1) *
          (if v ∈ τ.support then leibL n π v else 1) := by
  have h2 := ladderLam_two n
  have h1 := ladderLam_one n
  have h0 := ladderLam_zero n
  by_cases hπ : π v = v <;> by_cases hs : v ∈ σ.support <;> by_cases ht : v ∈ τ.support <;>
    simp only [supportDeg, hπ, hs, ht, ite_true, ite_false, leibKappa, leibP, leibL, ladderKappa,
      Nat.reduceAdd, Nat.cast_ofNat, Nat.cast_one, Nat.cast_zero, add_zero, zero_add, h0, h1, h2]
  · have key : 1 / (((n : ℚ) - 2) * ((n : ℚ) - 3)) * ((n : ℚ) - 2) = 1 / ((n : ℚ) - 3) := by
      rw [one_div, mul_inv, mul_comm, ← mul_assoc, mul_inv_cancel₀ hn2, one_mul, one_div]
    rw [key]
    field_simp
    ring
  all_goals first
    | ring1
    | (simp only [mul_zero, mul_one, zero_add]; rw [mul_div_cancel₀ _ hn])

open Classical in
/-- The product of the vertex weights `λ(d_v)` and the Leibniz product, expanded over the set `B_σ ⊆ S_π` of
`π`-arcs used by `σ` and the set `K` of the decoupling. -/
theorem prod_ladderLam_mul_leibProd (hn : (n : ℚ) ≠ 0) (hn2 : (n : ℚ) - 2 ≠ 0) (σ τ π : Perm (Fin n)) :
    (∏ v, ladderLam n (supportDeg σ τ v)) * leibProd n σ τ π =
      ∑ Bσ ∈ π.support.powerset, ∑ K ∈ (univ : Finset (Fin n)).powerset,
        if ContainsArcs σ (permArcsOn π Bσ) ∧ ContainsArcs τ (permArcsOn π (π.support \ Bσ)) then
          (∏ v, if v ∈ K then leibKappa n π v else leibP n π v) *
            (∏ v, if v ∈ σ.support then leibW₁ n π K v else leibW₀ K v) *
              (∏ v, if v ∈ τ.support then leibW₁ n π K v else leibW₀ K v)
        else 0 := by
  set Z : Fin n → ℚ := fun v =>
    ladderLam n (supportDeg σ τ v) * (if π v = v then (n : ℚ) - supportDeg σ τ v else 1) with hZ
  set X : Fin n → ℚ := fun v =>
    if π v = v then 0 else ladderLam n (supportDeg σ τ v) * (if σ v = π v then 1 else 0) with hX
  set Y : Fin n → ℚ := fun v =>
    if π v = v then ladderLam n (supportDeg σ τ v) * ((n : ℚ) - supportDeg σ τ v)
    else ladderLam n (supportDeg σ τ v) * (if τ v = π v then 1 else 0) with hY
  have h1 : (∏ v, ladderLam n (supportDeg σ τ v)) * leibProd n σ τ π = ∏ v, (X v + Y v) := by
    rw [leibProd, ← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun v _ => ?_
    by_cases hπ : π v = v
    · simp [hX, hY, hπ]
    · have : ¬ v = π v := fun h => hπ h.symm
      simp only [hX, hY, hπ, this, ite_false]
      ring
  rw [h1, Finset.prod_add]
  have hsub := Finset.sum_subset (f := fun B => (∏ v ∈ B, X v) * ∏ v ∈ univ \ B, Y v)
    (Finset.powerset_mono.mpr (Finset.subset_univ π.support)) (by
      intro B _ hB
      rw [Finset.mem_powerset, Finset.not_subset] at hB
      obtain ⟨v, hvB, hv⟩ := hB
      rw [Finset.prod_eq_zero hvB (by simp [hX, Perm.notMem_support.mp hv]), zero_mul])
  rw [← hsub]
  refine Finset.sum_congr rfl fun B hB => ?_
  have hBs := Finset.mem_powerset.mp hB
  have hXY : (∏ v ∈ B, X v) * ∏ v ∈ univ \ B, Y v =
      ∏ v, ((if (v ∈ B → σ v = π v) ∧ (v ∉ B → π v ≠ v → τ v = π v) then 1 else 0) * Z v) := by
    have hsplit : ∏ v, (if v ∈ B then X v else Y v) = (∏ v ∈ B, X v) * ∏ v ∈ univ \ B, Y v := by
      rw [← Finset.prod_mul_prod_compl B, Finset.compl_eq_univ_sdiff]
      congr 1
      · exact Finset.prod_congr rfl fun v hv => by simp [hv]
      · exact Finset.prod_congr rfl fun v hv => by simp [(Finset.mem_sdiff.mp hv).2]
    rw [← hsplit]
    refine Finset.prod_congr rfl fun v _ => ?_
    by_cases hvB : v ∈ B
    · have hπ : π v ≠ v := Perm.mem_support.mp (hBs hvB)
      by_cases hσ : σ v = π v <;> simp [hX, hZ, hvB, hπ, hσ]
    · by_cases hπ : π v = v
      · simp [hY, hZ, hvB, hπ]
      · by_cases hτ : τ v = π v <;> simp [hY, hZ, hvB, hπ, hτ]
  have hC : (∀ v, (v ∈ B → σ v = π v) ∧ (v ∉ B → π v ≠ v → τ v = π v)) ↔
      ContainsArcs σ (permArcsOn π B) ∧ ContainsArcs τ (permArcsOn π (π.support \ B)) := by
    rw [containsArcs_permArcsOn, containsArcs_permArcsOn]
    constructor
    · intro h
      exact ⟨fun v hv => (h v).1 hv, fun v hv => (h v).2 (Finset.mem_sdiff.mp hv).2
        (Perm.mem_support.mp (Finset.mem_sdiff.mp hv).1)⟩
    · intro h v
      exact ⟨h.1 v, fun hvB hπ => h.2 v (Finset.mem_sdiff.mpr ⟨Perm.mem_support.mpr hπ, hvB⟩)⟩
  have hZK : ∏ v, Z v = ∑ K ∈ (univ : Finset (Fin n)).powerset,
      (∏ v, if v ∈ K then leibKappa n π v else leibP n π v) *
        (∏ v, if v ∈ σ.support then leibW₁ n π K v else leibW₀ K v) *
          (∏ v, if v ∈ τ.support then leibW₁ n π K v else leibW₀ K v) := by
    simp only [hZ]
    simp_rw [vertexWeight_decouple hn hn2 σ τ π]
    rw [Finset.prod_add]
    refine Finset.sum_congr rfl fun K _ => ?_
    rw [← Finset.prod_mul_distrib, ← Finset.prod_mul_distrib, ← Finset.prod_mul_prod_compl K,
      Finset.compl_eq_univ_sdiff]
    congr 1
    · refine Finset.prod_congr rfl fun v hv => ?_
      by_cases hs : v ∈ σ.support <;> by_cases ht : v ∈ τ.support <;>
        simp [hv, hs, ht, leibW₀, leibW₁]
    · refine Finset.prod_congr rfl fun v hv => ?_
      have hv' := (Finset.mem_sdiff.mp hv).2
      by_cases hs : v ∈ σ.support <;> by_cases ht : v ∈ τ.support <;>
        simp [hv', hs, ht, leibW₀, leibW₁]
  rw [hXY, Finset.prod_mul_distrib, Finset.prod_boole, hZK]
  by_cases h : ∀ v, (v ∈ B → σ v = π v) ∧ (v ∉ B → π v ≠ v → τ v = π v)
  · have h' : ∀ v ∈ (univ : Finset (Fin n)), (v ∈ B → σ v = π v) ∧ (v ∉ B → π v ≠ v → τ v = π v) :=
      fun v _ => h v
    rw [ite_eq_left h', one_mul]
    exact Finset.sum_congr rfl fun K _ => (ite_eq_left (hC.mp h)).symm
  · have h' : ¬ ∀ v ∈ (univ : Finset (Fin n)), (v ∈ B → σ v = π v) ∧ (v ∉ B → π v ≠ v → τ v = π v) :=
      fun h'' => h fun v => h'' v (Finset.mem_univ v)
    rw [ite_eq_right h', zero_mul]
    exact (Finset.sum_eq_zero fun K _ => ite_eq_right fun hc => h (hC.mpr hc)).symm

open Classical in
/-- **Leibniz expansion of `S_n`.** For `n ≥ 3`,
`S_n = ∑_{E, π, B_σ, K} (-1)^{|E|} sign π ∏_v c_v Λ_W(E ∪ π|_{B_σ}) Λ_W(E ∪ π|_{S_π \ B_σ})`,
where `E` runs over the sets of non-loop arcs, `π` over the permutations of `Fin n`, `B_σ` over the subsets of the
support `S_π`, `K` over the sets of vertices, `c_v = κ_v` for `v ∈ K` and `c_v = p_v` otherwise, and `Λ_W` is the
weighted sign-cancellation sum with weights `w₀ = leibW₀ K`, `w₁ = leibW₁ n π K`. -/
theorem pairSum_eq_leibnizSum (hn : 3 ≤ n) :
    pairSum n =
      ∑ E ∈ (offDiagArcs : Finset (Fin n × Fin n)).powerset, ∑ π : Perm (Fin n),
        ∑ Bσ ∈ π.support.powerset, ∑ K ∈ (univ : Finset (Fin n)).powerset,
          (-1) ^ #E * ((Perm.sign π : ℤ) : ℚ) * (∏ v, if v ∈ K then leibKappa n π v else leibP n π v) *
            lambdaSumW (leibW₀ K) (leibW₁ n π K) (E ∪ permArcsOn π Bσ) *
            lambdaSumW (leibW₀ K) (leibW₁ n π K) (E ∪ permArcsOn π (π.support \ Bσ)) := by
  have hn0 : (n : ℚ) ≠ 0 := by
    have : (3 : ℚ) ≤ n := by exact_mod_cast hn
    intro h; rw [h] at this; norm_num at this
  have hn2 : (n : ℚ) - 2 ≠ 0 := by
    have : (3 : ℚ) ≤ n := by exact_mod_cast hn
    intro h; linarith
  set T : Perm (Fin n) → Perm (Fin n) → Perm (Fin n) → Finset (Fin n) → Finset (Fin n) → ℚ :=
    fun σ τ π Bσ K =>
      if ContainsArcs σ (permArcsOn π Bσ) ∧ ContainsArcs τ (permArcsOn π (π.support \ Bσ)) then
        (∏ v, if v ∈ K then leibKappa n π v else leibP n π v) *
          (∏ v, if v ∈ σ.support then leibW₁ n π K v else leibW₀ K v) *
            (∏ v, if v ∈ τ.support then leibW₁ n π K v else leibW₀ K v)
      else 0 with hT
  have hstep : ∀ σ τ : Perm (Fin n),
      (if ArcDisjoint σ τ then
        (-1) ^ (σ.cycleType.card + τ.cycleType.card) * (∏ v, ladderLam n (supportDeg σ τ v)) *
          ((n : ℚ) • (1 : Matrix (Fin n) (Fin n) ℚ) -
            outLaplacian ℚ (arcSetHead (permArcs σ ∪ permArcs τ))).det
      else 0) =
      ∑ E ∈ (offDiagArcs : Finset (Fin n × Fin n)).powerset, ∑ π : Perm (Fin n),
        ∑ Bσ ∈ π.support.powerset, ∑ K ∈ (univ : Finset (Fin n)).powerset,
          (if ContainsArcs σ E ∧ ContainsArcs τ E then (-1 : ℚ) ^ #E else 0) *
            ((-1) ^ (σ.cycleType.card + τ.cycleType.card) *
              (((Perm.sign π : ℤ) : ℚ) * T σ τ π Bσ K)) := by
    intro σ τ
    have h1 : (if ArcDisjoint σ τ then
        (-1) ^ (σ.cycleType.card + τ.cycleType.card) * (∏ v, ladderLam n (supportDeg σ τ v)) *
          ((n : ℚ) • (1 : Matrix (Fin n) (Fin n) ℚ) -
            outLaplacian ℚ (arcSetHead (permArcs σ ∪ permArcs τ))).det
        else 0) =
        (∑ E ∈ (offDiagArcs : Finset (Fin n × Fin n)).powerset,
          if ContainsArcs σ E ∧ ContainsArcs τ E then (-1 : ℚ) ^ #E else 0) *
        ((-1) ^ (σ.cycleType.card + τ.cycleType.card) *
          ∑ π : Perm (Fin n), ((Perm.sign π : ℤ) : ℚ) *
            ((∏ v, ladderLam n (supportDeg σ τ v)) * leibProd n σ τ π)) := by
      rw [sum_neg_one_pow_commonArcs]
      split_ifs with h
      · rw [det_eq_sum_leibProd h, one_mul, mul_assoc, Finset.mul_sum]
        congr 1
        exact Finset.sum_congr rfl fun π _ => by ring
      · rw [zero_mul]
    rw [h1, Finset.sum_mul]
    refine Finset.sum_congr rfl fun E _ => ?_
    rw [Finset.mul_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun π _ => ?_
    rw [prod_ladderLam_mul_leibProd hn0 hn2, Finset.mul_sum, Finset.mul_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun Bσ _ => ?_
    rw [Finset.mul_sum, Finset.mul_sum, Finset.mul_sum]
  unfold pairSum
  simp_rw [hstep]
  rw [sum_comm_three]
  refine Finset.sum_congr rfl fun E _ => ?_
  rw [sum_comm_three]
  refine Finset.sum_congr rfl fun π _ => ?_
  rw [sum_comm_three]
  refine Finset.sum_congr rfl fun Bσ _ => ?_
  rw [sum_comm_three]
  refine Finset.sum_congr rfl fun K _ => ?_
  unfold lambdaSumW
  rw [mul_assoc _ (∑ σ : Perm (Fin n), _), Finset.sum_mul_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun σ _ => ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun τ _ => ?_
  rw [hT]
  have hc : ∀ (ρ : Perm (Fin n)) (P : Finset (Fin n × Fin n)),
      ContainsArcs ρ (E ∪ P) ↔ ContainsArcs ρ E ∧ ContainsArcs ρ P := fun _ _ => containsArcs_union
  simp only [hc]
  by_cases c1 : ContainsArcs σ E <;> by_cases c2 : ContainsArcs τ E <;>
    by_cases c3 : ContainsArcs σ (permArcsOn π Bσ) <;>
    by_cases c4 : ContainsArcs τ (permArcsOn π (π.support \ Bσ)) <;>
    simp only [c1, c2, c3, c4, and_self, and_true, and_false, ite_true, ite_false,
      mul_zero, zero_mul]
  all_goals ring

end Leibniz

end AlonTarsiOrders
