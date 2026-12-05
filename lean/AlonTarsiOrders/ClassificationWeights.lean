/-
Copyright (c) 2026 Nils Juenemann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Nils Juenemann
-/
import AlonTarsiOrders.ClassificationLeibniz

/-!
# Lemma 5.4 with vertex weights, in mark form

For the weighted sign-cancellation sum `Λ_W(P) = ∑_{σ ⊇ P} (-1)^{c(σ)} ∏_v w_v(σ)` (`lambdaSumW`, with `w_v(σ) = w₁ v`
if `σ` moves `v` and `w₀ v` otherwise) and `P` the arc set of `c(P)` cycles and `q` paths with vertex set `V(P)`,
Lemma 5.4 of the paper takes the form (`lambdaSumW_arcSet`)
`Λ_W(P) = (-1)^{c(P) + q} ∏_{v ∈ V(P)} w₁ v · B`, where
`B = ∏_{v ∉ V(P)} (w₀ v + w₁ v) - ∑_{u ∉ V(P)} w₁ u ∏_{v ∉ V(P), v ≠ u} (w₀ v + w₁ v)` for `q = 0`,
`B = ∏_{v ∉ V(P)} (w₀ v + w₁ v)` for `q = 1`, and `B = 0` for `q ≥ 2` (`markFactor`).
For `q = 0` this is the reading as a sum over marks that follows Lemma 5.4 in the paper:
`B = ∑_μ ∏_{v ∉ V(P)} φ_μ(v)` over "no mark" and a mark on one vertex `u ∉ V(P)`, with `φ = w₀ + w₁` for unmarked
and `φ = -w₁` for the marked vertex.
If two arcs of `P` leave or enter the same vertex, `Λ_W(P) = 0` (`lambdaSumW_eq_zero_of_out`,
`lambdaSumW_eq_zero_of_in`).
-/

namespace AlonTarsiOrders

open Finset Equiv

variable {V : Type*} [Fintype V] [DecidableEq V] {R : Type*} [CommRing R]

/-- `Λ_W(P)` as a signed weighted sum with weights `w₀` (fixed) and `-w₁` (moved). -/
theorem lambdaSumW_eq_weightedSum (w₀ w₁ : V → R) (P : Finset (V × V)) :
    lambdaSumW w₀ w₁ P = weightedSum w₀ (fun v => -w₁ v) (fun σ => ∀ p ∈ P, σ p.1 = p.2) := by
  classical
  unfold lambdaSumW weightedSum
  refine Finset.sum_congr rfl fun σ _ => ?_
  by_cases hP : ContainsArcs σ P
  · rw [ite_eq_left hP, ite_eq_left (show ∀ p ∈ P, σ p.1 = p.2 from hP)]
    have hprod : ∏ v, vertexWeight w₀ (fun v => -w₁ v) σ v =
        (-1) ^ σ.support.card * ∏ v, (if v ∈ σ.support then w₁ v else w₀ v) := by
      rw [← Finset.prod_mul_prod_compl σ.support, ← Finset.prod_mul_prod_compl σ.support
        (fun v => if v ∈ σ.support then w₁ v else w₀ v)]
      have h1 : ∏ v ∈ σ.support, vertexWeight w₀ (fun v => -w₁ v) σ v =
          (-1) ^ σ.support.card * ∏ v ∈ σ.support, (if v ∈ σ.support then w₁ v else w₀ v) := by
        rw [← Finset.prod_const, ← Finset.prod_mul_distrib]
        refine Finset.prod_congr rfl fun v hv => ?_
        rw [vertexWeight, ite_eq_right (Perm.mem_support.mp hv), ite_eq_left hv]
        ring
      have h2 : ∏ v ∈ σ.supportᶜ, vertexWeight w₀ (fun v => -w₁ v) σ v =
          ∏ v ∈ σ.supportᶜ, (if v ∈ σ.support then w₁ v else w₀ v) := by
        refine Finset.prod_congr rfl fun v hv => ?_
        have hv' : v ∉ σ.support := Finset.mem_compl.mp hv
        rw [vertexWeight, ite_eq_left (Perm.notMem_support.mp hv'), ite_eq_right hv']
      rw [h1, h2]
      ring
    rw [hprod, Perm.sign_of_cycleType, Perm.sum_cycleType]
    push_cast
    have h2 : ((-1 : R) ^ σ.support.card) ^ 2 = 1 := by
      rw [← pow_mul]; exact Even.neg_one_pow ⟨σ.support.card, by ring⟩
    rw [pow_add]
    linear_combination (-(-1 : R) ^ σ.cycleType.card *
      ∏ v, (if v ∈ σ.support then w₁ v else w₀ v)) * h2
  · rw [ite_eq_right hP, ite_eq_right (show ¬ ∀ p ∈ P, σ p.1 = p.2 from hP)]

omit [Fintype V] [DecidableEq V] in
/-- The factors of the prescribed chains for the weights `w₀`, `-w₁`. -/
theorem prod_chain_factors_neg (w₁ : V → R) (L : List (List V)) :
    (L.map fun l => -((-1) ^ l.length * (l.map fun v => -w₁ v).prod)).prod =
      (-1) ^ L.length * (L.flatten.map w₁).prod := by
  induction L with
  | nil => simp
  | cons l L ih =>
    rw [List.map_cons, List.prod_cons, ih]
    have hl : (-1 : R) ^ l.length * (l.map fun v => -w₁ v).prod = (l.map w₁).prod := by
      induction l with
      | nil => simp
      | cons v l ihl =>
        simp only [List.length_cons, List.map_cons, List.prod_cons, pow_succ]
        rw [← ihl]
        ring
    rw [hl, List.length_cons, List.flatten_cons, List.map_append, List.prod_append, pow_succ]
    ring

/-- The factor `B` of Lemma 5.4 with vertex weights: for `q = 0` the mark sum
`∏_{v ∉ W} (w₀ v + w₁ v) - ∑_{u ∉ W} w₁ u ∏_{v ∉ W, v ≠ u} (w₀ v + w₁ v)`, for `q = 1` the product
`∏_{v ∉ W} (w₀ v + w₁ v)`, and `0` for `q ≥ 2`. -/
noncomputable def markFactor (w₀ w₁ : V → R) (W : Finset V) (q : ℕ) : R :=
  if q = 0 then
    (∏ v ∈ univ \ W, (w₀ v + w₁ v)) -
      ∑ u ∈ univ \ W, w₁ u * ∏ v ∈ (univ \ W).erase u, (w₀ v + w₁ v)
  else if q = 1 then ∏ v ∈ univ \ W, (w₀ v + w₁ v) else 0

/-- Evaluation of the determinant-type closed form of `weightedSum_true` for the final weights of
`weightedSum_arcSet`: `H` the path heads, `W ⊇ H` the vertex set. -/
theorem weightedSum_final_evalW (w₀ w₁ : V → R) (H W : Finset V) (hHW : H ⊆ W) :
    (∏ v, (if v ∈ H then 0 else if v ∈ W then 1 else w₀ v + w₁ v)) +
      ∑ u, (if u ∈ H then 1 else if u ∈ W then 0 else -w₁ u) *
        ∏ v ∈ univ.erase u, (if v ∈ H then 0 else if v ∈ W then 1 else w₀ v + w₁ v) =
      markFactor w₀ w₁ W H.card := by
  set F : V → R := fun v => if v ∈ H then 0 else if v ∈ W then 1 else w₀ v + w₁ v with hF
  have hprodW : ∀ s : Finset V, (∀ v ∈ s, v ∉ H) → ∏ v ∈ s, F v = ∏ v ∈ s \ W, (w₀ v + w₁ v) := by
    intro s hs
    rw [← Finset.prod_filter_mul_prod_filter_not s (fun v => v ∈ W)]
    rw [Finset.prod_eq_one (fun v hv => by
      rw [Finset.mem_filter] at hv; simp [hF, hs v hv.1, hv.2]), one_mul]
    have hfs : s.filter (fun v => ¬ v ∈ W) = s \ W := by ext; simp
    rw [hfs]
    refine Finset.prod_congr rfl fun v hv => ?_
    rw [Finset.mem_sdiff] at hv
    simp [hF, hs v hv.1, hv.2]
  rcases Nat.lt_or_ge H.card 2 with hlt | hge
  · rcases Nat.lt_succ_iff.mp hlt |> Nat.le_one_iff_eq_zero_or_eq_one.mp with h0 | h1
    · have hH : H = ∅ := Finset.card_eq_zero.mp h0
      subst hH
      rw [markFactor, ite_eq_left (by simp)]
      rw [hprodW univ (by simp), ← Finset.sum_filter_add_sum_filter_not univ (fun u => u ∈ W)]
      rw [Finset.sum_eq_zero (fun u hu => by
        rw [Finset.mem_filter] at hu; simp [hu.2]), zero_add]
      have hfilt : univ.filter (fun u => u ∉ W) = univ \ W := by ext; simp
      rw [hfilt, sub_eq_add_neg, ← Finset.sum_neg_distrib]
      congr 1
      refine Finset.sum_congr rfl fun u hu => ?_
      have huW : u ∉ W := (Finset.mem_sdiff.mp hu).2
      rw [hprodW _ (by simp)]
      simp only [Finset.notMem_empty, ite_false, huW]
      have : (univ.erase u) \ W = (univ \ W).erase u := by ext; simp [and_comm]
      rw [this]
      ring
    · obtain ⟨h, rfl⟩ := Finset.card_eq_one.mp h1
      rw [Finset.card_singleton, markFactor, ite_eq_right (by norm_num), ite_eq_left rfl]
      have hhW : h ∈ W := hHW (Finset.mem_singleton_self h)
      rw [Finset.prod_eq_zero (Finset.mem_univ h) (by simp), zero_add]
      rw [Finset.sum_eq_single h]
      · rw [hprodW _ (by simp)]
        have : (univ.erase h) \ W = univ \ W := by
          ext v; simp only [Finset.mem_sdiff, Finset.mem_erase, Finset.mem_univ, and_true, true_and]
          exact ⟨fun h' => h'.2, fun h' => ⟨fun e => h' (e ▸ hhW), h'⟩⟩
        rw [this]
        simp
      · intro u _ hu
        rw [Finset.prod_eq_zero (Finset.mem_erase.mpr ⟨Ne.symm hu, Finset.mem_univ h⟩) (by simp),
          mul_zero]
      · simp
  · rw [markFactor, ite_eq_right (by omega), ite_eq_right (by omega)]
    obtain ⟨h₁, hh₁, h₂, hh₂, hne⟩ := Finset.one_lt_card.mp (by omega : 1 < H.card)
    rw [Finset.prod_eq_zero (Finset.mem_univ h₁) (by simp [hh₁]), zero_add]
    refine Finset.sum_eq_zero fun u _ => ?_
    by_cases hu : u = h₁
    · subst hu
      rw [Finset.prod_eq_zero (Finset.mem_erase.mpr ⟨Ne.symm hne, Finset.mem_univ h₂⟩) (by simp [hh₂]),
        mul_zero]
    · rw [Finset.prod_eq_zero (Finset.mem_erase.mpr ⟨Ne.symm hu, Finset.mem_univ h₁⟩) (by simp [hh₁]),
        mul_zero]

/-- **Lemma 5.4 with vertex weights.** For `P` the arc set of the vertex-disjoint cycles `cycles` and paths `paths`
(each with at least two vertices), `Λ_W(P) = (-1)^{c(P) + q} ∏_{v ∈ V(P)} w₁ v · B(q)` with `B = markFactor`. -/
theorem lambdaSumW_arcSet (w₀ w₁ : V → R) (cycles paths : List (List V))
    (hc : ∀ l ∈ cycles, 2 ≤ l.length) (hp : ∀ l ∈ paths, 2 ≤ l.length)
    (hnd : (cycles.flatten ++ paths.flatten).Nodup) :
    lambdaSumW w₀ w₁ (arcSet cycles paths) =
      (-1) ^ (cycles.length + paths.length) * (∏ v ∈ vertexSet cycles paths, w₁ v) *
        markFactor w₀ w₁ (vertexSet cycles paths) paths.length := by
  rw [lambdaSumW_eq_weightedSum, weightedSum_arcSet _ _ _ _ hc hp hnd, prod_chain_factors_neg]
  set H : Finset V := (paths.filterMap List.head?).toFinset with hH
  set W : Finset V := vertexSet cycles paths with hW
  have hHW : H ⊆ W := by
    intro v hv
    rw [hH, List.mem_toFinset] at hv
    simp [hW, vertexSet, mem_flatten_of_mem_heads hv]
  have hd : ∀ v, ((if v ∈ paths.flatten then 1 else if v ∈ cycles.flatten then 1 else w₀ v) -
      (if v ∈ H then 1 else if v ∈ W then 0 else -w₁ v) : R) =
      if v ∈ H then 0 else if v ∈ W then 1 else w₀ v + w₁ v := by
    intro v
    by_cases h1 : v ∈ paths.filterMap List.head?
    · simp [hH, h1, mem_flatten_of_mem_heads h1]
    · by_cases h2 : v ∈ paths.flatten
      · simp [hH, hW, vertexSet, h1, h2]
      · by_cases h3 : v ∈ cycles.flatten
        · simp [hH, hW, vertexSet, h1, h2, h3]
        · simp [hH, hW, vertexSet, h1, h2, h3]
  have hb : ∀ v, (if v ∈ paths.filterMap List.head? then 1 else if v ∈ paths.flatten then 0 else
        if v ∈ cycles.flatten then 0 else -w₁ v : R) =
      if v ∈ H then 1 else if v ∈ W then 0 else -w₁ v := by
    intro v
    by_cases h1 : v ∈ paths.filterMap List.head?
    · simp [hH, h1]
    · by_cases h2 : v ∈ paths.flatten
      · simp [hH, hW, vertexSet, h1, h2]
      · by_cases h3 : v ∈ cycles.flatten
        · simp [hH, hW, vertexSet, h1, h2, h3]
        · simp [hH, hW, vertexSet, h1, h2, h3]
  simp only [hb]
  simp only [hd]
  rw [weightedSum_final_evalW w₀ w₁ H W hHW]
  have hHcard : H.card = paths.length := by
    rw [hH, List.toFinset_card_of_nodup ((List.nodup_append.mp hnd).2.1.sublist
      (filterMap_head_sublist paths))]
    exact length_filterMap_head paths (fun l hl h => by have := hp l hl; simp [h] at this)
  rw [hHcard, List.length_append]
  have hprod : ((cycles ++ paths).flatten.map w₁).prod = ∏ v ∈ W, w₁ v := by
    rw [hW, vertexSet, ← List.flatten_append, List.prod_toFinset _ (by rwa [List.flatten_append])]
  rw [hprod]

/-- If two arcs of `P` leave the same vertex towards different heads, `Λ_W(P) = 0`. -/
theorem lambdaSumW_eq_zero_of_out (w₀ w₁ : V → R) (P : Finset (V × V)) {u v w : V}
    (hv : (u, v) ∈ P) (hw : (u, w) ∈ P) (hvw : v ≠ w) : lambdaSumW w₀ w₁ P = 0 := by
  unfold lambdaSumW
  refine Finset.sum_eq_zero fun σ _ => ite_eq_right fun h => ?_
  exact absurd ((h (u, v) hv).symm.trans (h (u, w) hw)) hvw

/-- If two arcs of `P` enter the same vertex from different tails, `Λ_W(P) = 0`. -/
theorem lambdaSumW_eq_zero_of_in (w₀ w₁ : V → R) (P : Finset (V × V)) {u v w : V}
    (hu : (u, w) ∈ P) (hv : (v, w) ∈ P) (huv : u ≠ v) : lambdaSumW w₀ w₁ P = 0 := by
  unfold lambdaSumW
  refine Finset.sum_eq_zero fun σ _ => ite_eq_right fun h => ?_
  exact absurd (σ.injective ((h (u, w) hu).trans (h (v, w) hv).symm)) huv

end AlonTarsiOrders
