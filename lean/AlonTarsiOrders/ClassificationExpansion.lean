/-
Copyright (c) 2026 Nils Juenemann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Nils Juenemann
-/
import AlonTarsiOrders.ForestExpansion
import AlonTarsiOrders.SignCancellation

/-!
# Expansion of the pair sum `S_n` through forests

This file contains the definition of the sum `S_n` of Theorem 5.5 of the paper (the sum over pairs of arc-disjoint
partial derangements in Lemma 5.1 for `k = 2`) and its forest expansion: `det (n I - L_{σ ∪ τ})` is expanded into
forests by Lemma 5.3, which writes `S_n` as a sum over configurations `(E, K, Φ_σ, Φ_τ)` of products of two
sign-cancellation sums `Λ(P, K)` of Lemma 5.4. The paper proves Theorem 5.5 through the Leibniz expansion instead
(`AlonTarsiOrders.ClassificationLeibniz`), and Lean follows it; the forest expansion of `S_n` is not used in the
proof and is kept for reference. Lemma 5.3 itself is used in the paper for `k = 1` (Appendix A).

## Definitions

* Partial derangements of `V` are permutations `σ : Equiv.Perm V`, with support `S_σ = σ.support` and number of
  cycles `c(σ) = σ.cycleType.card`. The arc set of `σ` is `permArcs σ = {(v, σ v) : σ v ≠ v}`.
* `ArcDisjoint σ τ`: no vertex `v` has `σ v = τ v ≠ v`.
* `ladderLam n d = λ(d) = ∏_{i=1}^{d} 1/(n-1-i)`, so `λ(0) = 1`, `λ(1) = 1/(n-2)`, `λ(2) = 1/((n-2)(n-3))`.
* `pairSum n` is
  `S_n = ∑_{(σ,τ) arc-disjoint} (-1)^{c(σ)+c(τ)} ∏_v λ(d_v) det(n I - L_{σ ∪ τ})`,
  `d_v = [v ∈ S_σ] + [v ∈ S_τ]`, with `L_F` the out-degree Laplacian of the arc set `F = σ ∪ τ`.

## Main result

`AlonTarsiOrders.pairSum_eq_configSum` (forest expansion): with `a = 1/(n-2)` and
`κ = 1/((n-2)(n-3)) - a^2`,
`S_n = ∑_{E, K, Φ_σ, Φ_τ} (-1)^{|E| + |Φ_σ| + |Φ_τ|} n^{n - |Φ_σ| - |Φ_τ|} κ^{|K|} Λ(Φ_σ ∪ E, K) Λ(Φ_τ ∪ E, K)`,
where `E`, `Φ_σ`, `Φ_τ` run over the sets of non-loop arcs, `K` over the sets of vertices, and only pairs
`(Φ_σ, Φ_τ)` that form a forest of the multigraph `Φ_σ ⊔ Φ_τ` contribute (`IsForestPair`: the two sets are disjoint
and their union is a forest).

## Proof

Four steps.
(i) Disjointness: `[σ, τ arc-disjoint] = ∑_{E ⊆ σ ∩ τ} (-1)^{|E|}` (`sum_neg_one_pow_commonArcs`).
(ii) Vertex weights: `λ(s + t) = ℓ(s) ℓ(t) + κ s t` with `ℓ(0) = 1`, `ℓ(1) = a`, which gives
`∏_v λ(d_v) = ∑_{K ⊆ S_σ ∩ S_τ} κ^{|K|} a^{|S_σ \ K|} a^{|S_τ \ K|}` (`prod_ladderLam_eq_sum`).
(iii) Forests: for arc-disjoint `σ, τ`, the forests of `σ ∪ τ` (Lemma 5.3) are the unions `Φ_σ ∪ Φ_τ` of forest
pairs with `Φ_σ ⊆ σ`, `Φ_τ ⊆ τ` (`det_eq_forestPairSum`). The multigraph `σ ⊔ τ` is not needed: the
right-hand side of `det_eq_forestPairSum` is defined for all pairs, and it is only used for arc-disjoint pairs.
(iv) Separation: after exchanging the order of summation, the sums over `σ` and over `τ` are the sums `Λ(P, K)` of
Lemma 5.4 (`lambdaSum`) with `P = Φ_σ ∪ E` and `P = Φ_τ ∪ E`.
-/

namespace AlonTarsiOrders

open Finset Equiv

section General

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- The non-loop arcs `(u, v)`, `u ≠ v`, on `V`. -/
def offDiagArcs : Finset (V × V) :=
  univ.filter fun e => e.1 ≠ e.2

/-- The arc set `{(v, σ v) : σ v ≠ v}` of a partial derangement `σ`. -/
def permArcs (σ : Perm V) : Finset (V × V) :=
  univ.filter fun e => e.1 ≠ e.2 ∧ σ e.1 = e.2

/-- `σ` contains the arcs of `P`: `σ u = v` for every arc `(u, v) ∈ P`. -/
def ContainsArcs (σ : Perm V) (P : Finset (V × V)) : Prop :=
  ∀ p ∈ P, σ p.1 = p.2

/-- Two partial derangements are arc-disjoint if no vertex `v` has `σ v = τ v ≠ v`. -/
def ArcDisjoint (σ τ : Perm V) : Prop :=
  ∀ v, σ v = τ v → σ v = v

/-- A pair `(Φ_σ, Φ_τ)` of arc sets is a forest of the multigraph `Φ_σ ⊔ Φ_τ` (parallel arcs distinguished): the
two sets are disjoint (a common arc would be two arcs leaving the same vertex) and their union has at most one arc
leaving each vertex and no directed cycle. -/
def IsForestPair (Φσ Φτ : Finset (V × V)) : Prop :=
  Disjoint Φσ Φτ ∧ IsArcForest (Φσ ∪ Φτ)

omit [Fintype V] in
theorem containsArcs_union {σ : Perm V} {P Q : Finset (V × V)} :
    ContainsArcs σ (P ∪ Q) ↔ ContainsArcs σ P ∧ ContainsArcs σ Q := by
  simp only [ContainsArcs, Finset.mem_union]
  exact ⟨fun h => ⟨fun p hp => h p (Or.inl hp), fun p hp => h p (Or.inr hp)⟩,
    fun h p hp => hp.elim (h.1 p) (h.2 p)⟩

theorem mem_permArcs {σ : Perm V} {e : V × V} : e ∈ permArcs σ ↔ e.1 ≠ e.2 ∧ σ e.1 = e.2 := by
  simp [permArcs]

theorem mem_offDiagArcs {e : V × V} : e ∈ offDiagArcs ↔ e.1 ≠ e.2 := by
  simp [offDiagArcs]

/-- For a set `P` of non-loop arcs, `P ⊆ permArcs σ` if and only if `σ` contains the arcs of `P`. -/
theorem subset_permArcs_iff {σ : Perm V} {P : Finset (V × V)} (hP : P ⊆ offDiagArcs) :
    P ⊆ permArcs σ ↔ ContainsArcs σ P := by
  constructor
  · intro h p hp
    exact (mem_permArcs.mp (h hp)).2
  · intro h p hp
    exact mem_permArcs.mpr ⟨mem_offDiagArcs.mp (hP hp), h p hp⟩

theorem permArcs_subset_offDiagArcs (σ : Perm V) : permArcs σ ⊆ offDiagArcs := fun _ he =>
  mem_offDiagArcs.mpr (mem_permArcs.mp he).1

/-- Arc-disjointness is disjointness of the arc sets. -/
theorem arcDisjoint_iff_disjoint {σ τ : Perm V} :
    ArcDisjoint σ τ ↔ Disjoint (permArcs σ) (permArcs τ) := by
  rw [Finset.disjoint_left]
  constructor
  · intro h e he he'
    rw [mem_permArcs] at he he'
    exact he.1 (by have := h e.1 (he.2.trans he'.2.symm); rw [he.2] at this; exact this.symm)
  · intro h v hv
    by_contra hne
    exact h (show (v, σ v) ∈ permArcs σ from mem_permArcs.mpr ⟨Ne.symm hne, rfl⟩)
      (show (v, σ v) ∈ permArcs τ from mem_permArcs.mpr ⟨Ne.symm hne, hv.symm⟩)

/-! ### Step (i): disjointness by inclusion-exclusion -/

open Classical in
/-- **Step (i).** `∑_{E} (-1)^{|E|}` over the sets `E` of non-loop arcs contained in both `σ` and `τ` is `1` if
`σ` and `τ` are arc-disjoint and `0` otherwise. -/
theorem sum_neg_one_pow_commonArcs {R : Type*} [CommRing R] (σ τ : Perm V) :
    ∑ E ∈ (offDiagArcs : Finset (V × V)).powerset,
        (if ContainsArcs σ E ∧ ContainsArcs τ E then (-1 : R) ^ #E else 0) =
      if ArcDisjoint σ τ then 1 else 0 := by
  rw [← Finset.sum_filter]
  have hset : (offDiagArcs : Finset (V × V)).powerset.filter
      (fun E => ContainsArcs σ E ∧ ContainsArcs τ E) = (permArcs σ ∩ permArcs τ).powerset := by
    ext E
    simp only [Finset.mem_filter, Finset.mem_powerset, Finset.subset_inter_iff]
    constructor
    · rintro ⟨hE, h1, h2⟩
      exact ⟨(subset_permArcs_iff hE).mpr h1, (subset_permArcs_iff hE).mpr h2⟩
    · rintro ⟨h1, h2⟩
      have hE := h1.trans (permArcs_subset_offDiagArcs σ)
      exact ⟨hE, (subset_permArcs_iff hE).mp h1, (subset_permArcs_iff hE).mp h2⟩
  rw [hset]
  have h := Finset.sum_powerset_neg_one_pow_card (x := permArcs σ ∩ permArcs τ)
  have h' := congrArg (Int.cast : ℤ → R) h
  push_cast at h'
  rw [h', arcDisjoint_iff_disjoint, Finset.disjoint_iff_inter_eq_empty]
  split_ifs <;> simp

/-! ### Step (iii): forests of `σ ∪ τ` as forest pairs -/

open Classical in
/-- The forests of the arc set `σ ∪ τ` of two arc-disjoint partial derangements correspond to the forest pairs
`(Φ_σ, Φ_τ)` with `Φ_σ ⊆ σ` and `Φ_τ ⊆ τ`. -/
theorem sum_forest_union_eq {R : Type*} [CommRing R] {σ τ : Perm V} (hστ : ArcDisjoint σ τ)
    (f : ℕ → R) :
    ∑ Φ ∈ (permArcs σ ∪ permArcs τ).powerset.filter IsArcForest, f #Φ =
      ∑ Φσ ∈ (offDiagArcs : Finset (V × V)).powerset, ∑ Φτ ∈ (offDiagArcs : Finset (V × V)).powerset,
        if ContainsArcs σ Φσ ∧ ContainsArcs τ Φτ ∧ IsForestPair Φσ Φτ then f (#Φσ + #Φτ) else 0 := by
  have hdisj := arcDisjoint_iff_disjoint.mp hστ
  rw [← Finset.sum_product' (f := fun Φσ Φτ =>
    if ContainsArcs σ Φσ ∧ ContainsArcs τ Φτ ∧ IsForestPair Φσ Φτ then f (#Φσ + #Φτ) else 0)]
  rw [← Finset.sum_filter]
  refine Finset.sum_nbij' (fun Φ => (Φ ∩ permArcs σ, Φ ∩ permArcs τ)) (fun p => p.1 ∪ p.2) ?_ ?_ ?_ ?_ ?_
  · intro Φ hΦ
    simp only [Finset.mem_filter, Finset.mem_powerset] at hΦ
    obtain ⟨hsub, hfor⟩ := hΦ
    simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_powerset]
    have h1 : Φ ∩ permArcs σ ⊆ offDiagArcs := Finset.inter_subset_right.trans (permArcs_subset_offDiagArcs σ)
    have h2 : Φ ∩ permArcs τ ⊆ offDiagArcs := Finset.inter_subset_right.trans (permArcs_subset_offDiagArcs τ)
    refine ⟨⟨h1, h2⟩, (subset_permArcs_iff h1).mp Finset.inter_subset_right,
      (subset_permArcs_iff h2).mp Finset.inter_subset_right, ?_, ?_⟩
    · exact Finset.disjoint_of_subset_left Finset.inter_subset_right
        (Finset.disjoint_of_subset_right Finset.inter_subset_right hdisj)
    · rwa [← Finset.inter_union_distrib_left, Finset.inter_eq_left.mpr hsub]
  · intro p hp
    simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_powerset] at hp
    obtain ⟨⟨h1, h2⟩, c1, c2, -, hfor⟩ := hp
    simp only [Finset.mem_filter, Finset.mem_powerset]
    exact ⟨Finset.union_subset_union ((subset_permArcs_iff h1).mpr c1) ((subset_permArcs_iff h2).mpr c2), hfor⟩
  · intro Φ hΦ
    simp only [Finset.mem_filter, Finset.mem_powerset] at hΦ
    simp only
    rw [← Finset.inter_union_distrib_left, Finset.inter_eq_left.mpr hΦ.1]
  · intro p hp
    simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_powerset] at hp
    obtain ⟨⟨h1, h2⟩, c1, c2, -, -⟩ := hp
    have s1 := (subset_permArcs_iff h1).mpr c1
    have s2 := (subset_permArcs_iff h2).mpr c2
    rw [Finset.union_inter_distrib_right, Finset.union_inter_distrib_right,
      Finset.inter_eq_left.mpr s1, Finset.inter_eq_left.mpr s2,
      Finset.disjoint_iff_inter_eq_empty.mp (Finset.disjoint_of_subset_left s2 hdisj.symm),
      Finset.disjoint_iff_inter_eq_empty.mp (Finset.disjoint_of_subset_left s1 hdisj),
      Finset.union_empty, Finset.empty_union]
  · intro Φ hΦ
    simp only [Finset.mem_filter, Finset.mem_powerset] at hΦ
    have h1 : Φ ∩ permArcs σ ⊆ offDiagArcs := Finset.inter_subset_right.trans (permArcs_subset_offDiagArcs σ)
    have h2 : Φ ∩ permArcs τ ⊆ offDiagArcs := Finset.inter_subset_right.trans (permArcs_subset_offDiagArcs τ)
    have hd : Disjoint (Φ ∩ permArcs σ) (Φ ∩ permArcs τ) :=
      Finset.disjoint_of_subset_left Finset.inter_subset_right
        (Finset.disjoint_of_subset_right Finset.inter_subset_right hdisj)
    have hU : Φ ∩ permArcs σ ∪ Φ ∩ permArcs τ = Φ := by
      rw [← Finset.inter_union_distrib_left, Finset.inter_eq_left.mpr hΦ.1]
    rw [← Finset.card_union_of_disjoint hd, hU]

end General

/-! ### The pair sum `S_n` -/

section PairSum

variable {n : ℕ}

/-- `λ(d) = ∏_{i=1}^{d} 1/(n-1-i)`: `λ(0) = 1`, `λ(1) = 1/(n-2)`, `λ(2) = 1/((n-2)(n-3))`. -/
noncomputable def ladderLam (n d : ℕ) : ℚ :=
  ∏ i ∈ range d, 1 / ((n : ℚ) - 2 - i)

/-- The parameter `a = 1/(n-2)` of Section 5.3 of the paper. -/
noncomputable def ladderA (n : ℕ) : ℚ := 1 / ((n : ℚ) - 2)

/-- The parameter `κ = β - a^2` of the decoupling `λ(s + t) = ℓ(s) ℓ(t) + κ s t`, `β = 1/((n-2)(n-3))`. -/
noncomputable def ladderKappa (n : ℕ) : ℚ := 1 / (((n : ℚ) - 2) * ((n : ℚ) - 3)) - ladderA n ^ 2

/-- `d_v = [v ∈ S_σ] + [v ∈ S_τ]`. -/
def supportDeg {V : Type*} [Fintype V] [DecidableEq V] (σ τ : Perm V) (v : V) : ℕ :=
  (if v ∈ σ.support then 1 else 0) + (if v ∈ τ.support then 1 else 0)

open Classical in
/-- The sum `S_n` of Theorem 5.5 (Lemma 5.1 for `k = 2`):
`S_n = ∑_{(σ,τ) arc-disjoint} (-1)^{c(σ)+c(τ)} ∏_v λ(d_v) det(n I - L_{σ ∪ τ})`, over pairs of arc-disjoint partial
derangements of `Fin n`. -/
noncomputable def pairSum (n : ℕ) : ℚ :=
  ∑ σ : Perm (Fin n), ∑ τ : Perm (Fin n),
    if ArcDisjoint σ τ then
      (-1) ^ (σ.cycleType.card + τ.cycleType.card) * (∏ v, ladderLam n (supportDeg σ τ v)) *
        ((n : ℚ) • (1 : Matrix (Fin n) (Fin n) ℚ) -
          outLaplacian ℚ (arcSetHead (permArcs σ ∪ permArcs τ))).det
    else 0

/-! ### Step (ii): vertex weights -/

theorem ladderLam_zero (n : ℕ) : ladderLam n 0 = 1 := by simp [ladderLam]

theorem ladderLam_one (n : ℕ) : ladderLam n 1 = ladderA n := by simp [ladderLam, ladderA]

theorem ladderLam_two (n : ℕ) : ladderLam n 2 = 1 / (((n : ℚ) - 2) * ((n : ℚ) - 3)) := by
  simp only [ladderLam, Finset.prod_range_succ, Finset.prod_range_zero, one_mul]
  rw [one_div_mul_one_div]
  congr 2
  norm_num
  ring

open Classical in
/-- **Step (ii).** `∏_v λ(d_v) = ∑_{K ⊆ S_σ ∩ S_τ} κ^{|K|} a^{|S_σ \ K|} a^{|S_τ \ K|}`. -/
theorem prod_ladderLam_eq_sum {V : Type*} [Fintype V] [DecidableEq V] (σ τ : Perm V) :
    ∏ v, ladderLam n (supportDeg σ τ v) =
      ∑ K ∈ (univ : Finset V).powerset,
        if K ⊆ σ.support ∧ K ⊆ τ.support then
          ladderKappa n ^ #K * ladderA n ^ #(σ.support \ K) * ladderA n ^ #(τ.support \ K)
        else 0 := by
  have hpt : ∀ v, ladderLam n (supportDeg σ τ v) =
      (if v ∈ σ.support ∧ v ∈ τ.support then ladderKappa n else 0) +
        (if v ∈ σ.support then ladderA n else 1) * (if v ∈ τ.support then ladderA n else 1) := by
    intro v
    by_cases h1 : v ∈ σ.support <;> by_cases h2 : v ∈ τ.support <;>
      (simp only [supportDeg, h1, h2, ite_true, ite_false, and_self, and_true, and_false]; norm_num [ladderLam_zero,
        ladderLam_one, ladderLam_two, ladderKappa]; try ring)
  simp_rw [hpt]
  rw [Finset.prod_add]
  refine Finset.sum_congr rfl fun K _ => ?_
  have hℓ : ∀ S : Finset V, ∏ v ∈ univ \ K, (if v ∈ S then ladderA n else 1) = ladderA n ^ #(S \ K) := by
    intro S
    rw [Finset.prod_ite, Finset.prod_const, Finset.prod_const, one_pow, mul_one]
    congr 2
    ext v; simp [and_comm]
  rw [Finset.prod_mul_distrib, hℓ, hℓ]
  split_ifs with h
  · rw [Finset.prod_congr rfl (fun v hv => ite_eq_left ⟨h.1 hv, h.2 hv⟩), Finset.prod_const]
    ring
  · obtain ⟨v, hvK, hv⟩ : ∃ v ∈ K, ¬ (v ∈ σ.support ∧ v ∈ τ.support) := by
      by_contra hc
      push Not at hc
      exact h ⟨fun v hv => (hc v hv).1, fun v hv => (hc v hv).2⟩
    rw [Finset.prod_eq_zero hvK (ite_eq_right hv), zero_mul]

/-! ### Step (iii) for `Fin n` -/

open Classical in
/-- The forest pair sum `∑ (-1)^{|Φ_σ| + |Φ_τ|} n^{n - |Φ_σ| - |Φ_τ|}` over the forest pairs `(Φ_σ, Φ_τ)` with
`Φ_σ ⊆ σ` and `Φ_τ ⊆ τ`; it is the forest expansion of `det (n I - L_{σ ⊔ τ})` for the multigraph `σ ⊔ τ`
(Lemma 5.3), and equals `det (n I - L_{σ ∪ τ})` for arc-disjoint `σ, τ` (`det_eq_forestPairSum`). -/
noncomputable def forestPairSum (n : ℕ) (σ τ : Perm (Fin n)) : ℚ :=
  ∑ Φσ ∈ (offDiagArcs : Finset (Fin n × Fin n)).powerset,
    ∑ Φτ ∈ (offDiagArcs : Finset (Fin n × Fin n)).powerset,
      if ContainsArcs σ Φσ ∧ ContainsArcs τ Φτ ∧ IsForestPair Φσ Φτ then
        (-1) ^ (#Φσ + #Φτ) * (n : ℚ) ^ (n - (#Φσ + #Φτ))
      else 0

/-- **Step (iii).** For arc-disjoint `σ, τ`, the forest expansion (Lemma 5.3) of `det (n I - L_{σ ∪ τ})` is the
forest pair sum. -/
theorem det_eq_forestPairSum {σ τ : Perm (Fin n)} (h : ArcDisjoint σ τ) :
    ((n : ℚ) • (1 : Matrix (Fin n) (Fin n) ℚ) -
        outLaplacian ℚ (arcSetHead (permArcs σ ∪ permArcs τ))).det = forestPairSum n σ τ := by
  rw [det_natCast_smul_one_sub_outLaplacian_arcSet _ (fun e he => ?_)]
  · exact sum_forest_union_eq h (fun k => (-1) ^ k * (n : ℚ) ^ (n - k))
  · rcases Finset.mem_union.mp he with he | he <;> exact (mem_permArcs.mp he).1

/-! ### Step (iv): separation -/

/-- Moving two outer sums past a third one. -/
theorem sum_comm_three {α β γ M : Type*} [AddCommMonoid M] (s : Finset α) (t : Finset β) (u : Finset γ)
    (f : α → β → γ → M) :
    ∑ a ∈ s, ∑ b ∈ t, ∑ c ∈ u, f a b c = ∑ c ∈ u, ∑ a ∈ s, ∑ b ∈ t, f a b c :=
  calc ∑ a ∈ s, ∑ b ∈ t, ∑ c ∈ u, f a b c = ∑ a ∈ s, ∑ c ∈ u, ∑ b ∈ t, f a b c :=
        Finset.sum_congr rfl fun _ _ => Finset.sum_comm
    _ = _ := Finset.sum_comm

/-- Moving two outer sums past four inner ones. -/
theorem sum_comm_six {α β γ δ ε ζ M : Type*} [AddCommMonoid M] (s₁ : Finset α) (s₂ : Finset β)
    (s₃ : Finset γ) (s₄ : Finset δ) (s₅ : Finset ε) (s₆ : Finset ζ) (f : α → β → γ → δ → ε → ζ → M) :
    ∑ a ∈ s₁, ∑ b ∈ s₂, ∑ c ∈ s₃, ∑ d ∈ s₄, ∑ e ∈ s₅, ∑ g ∈ s₆, f a b c d e g =
      ∑ c ∈ s₃, ∑ d ∈ s₄, ∑ e ∈ s₅, ∑ g ∈ s₆, ∑ a ∈ s₁, ∑ b ∈ s₂, f a b c d e g := by
  rw [sum_comm_three]
  refine Finset.sum_congr rfl fun c _ => ?_
  rw [sum_comm_three]
  refine Finset.sum_congr rfl fun d _ => ?_
  rw [sum_comm_three]
  refine Finset.sum_congr rfl fun e _ => ?_
  rw [sum_comm_three]

open Classical in
/-- **Forest expansion of `S_n`** (steps (i) to (iv) above; kept for reference, not used in the proof of
Theorem 5.5). With `a = 1/(n-2)` and
`κ = 1/((n-2)(n-3)) - a^2`,
`S_n = ∑_{E, K, Φ_σ, Φ_τ} (-1)^{|E| + |Φ_σ| + |Φ_τ|} n^{n - |Φ_σ| - |Φ_τ|} κ^{|K|} Λ(Φ_σ ∪ E, K) Λ(Φ_τ ∪ E, K)`,
where `E`, `Φ_σ`, `Φ_τ` run over the sets of non-loop arcs on `Fin n`, `K` over the sets of vertices, only forest
pairs `(Φ_σ, Φ_τ)` contribute, and `Λ(P, K) = lambdaSum a P K` is the sum of Lemma 5.4. -/
theorem pairSum_eq_configSum (n : ℕ) :
    pairSum n =
      ∑ E ∈ (offDiagArcs : Finset (Fin n × Fin n)).powerset, ∑ K ∈ (univ : Finset (Fin n)).powerset,
        ∑ Φσ ∈ (offDiagArcs : Finset (Fin n × Fin n)).powerset,
          ∑ Φτ ∈ (offDiagArcs : Finset (Fin n × Fin n)).powerset,
            if IsForestPair Φσ Φτ then
              (-1) ^ (#E + #Φσ + #Φτ) * (n : ℚ) ^ (n - (#Φσ + #Φτ)) * ladderKappa n ^ #K *
                lambdaSum (ladderA n) (Φσ ∪ E) K * lambdaSum (ladderA n) (Φτ ∪ E) K
            else 0 := by
  set G : Finset (Fin n × Fin n) → Finset (Fin n) → Finset (Fin n × Fin n) → Finset (Fin n × Fin n) →
      Perm (Fin n) → Perm (Fin n) → ℚ := fun E K Φσ Φτ σ τ =>
    (if ContainsArcs σ E ∧ ContainsArcs τ E then (-1 : ℚ) ^ #E else 0) *
      ((-1) ^ (σ.cycleType.card + τ.cycleType.card) *
        (if K ⊆ σ.support ∧ K ⊆ τ.support then
          ladderKappa n ^ #K * ladderA n ^ #(σ.support \ K) * ladderA n ^ #(τ.support \ K)
        else 0) *
        (if ContainsArcs σ Φσ ∧ ContainsArcs τ Φτ ∧ IsForestPair Φσ Φτ then
          (-1) ^ (#Φσ + #Φτ) * (n : ℚ) ^ (n - (#Φσ + #Φτ))
        else 0)) with hG
  have hstep : ∀ σ τ : Perm (Fin n),
      (if ArcDisjoint σ τ then
        (-1) ^ (σ.cycleType.card + τ.cycleType.card) * (∏ v, ladderLam n (supportDeg σ τ v)) *
          ((n : ℚ) • (1 : Matrix (Fin n) (Fin n) ℚ) -
            outLaplacian ℚ (arcSetHead (permArcs σ ∪ permArcs τ))).det
      else 0) =
      ∑ E ∈ (offDiagArcs : Finset (Fin n × Fin n)).powerset, ∑ K ∈ (univ : Finset (Fin n)).powerset,
        ∑ Φσ ∈ (offDiagArcs : Finset (Fin n × Fin n)).powerset,
          ∑ Φτ ∈ (offDiagArcs : Finset (Fin n × Fin n)).powerset, G E K Φσ Φτ σ τ := by
    intro σ τ
    have h1 : (if ArcDisjoint σ τ then
        (-1) ^ (σ.cycleType.card + τ.cycleType.card) * (∏ v, ladderLam n (supportDeg σ τ v)) *
          ((n : ℚ) • (1 : Matrix (Fin n) (Fin n) ℚ) -
            outLaplacian ℚ (arcSetHead (permArcs σ ∪ permArcs τ))).det
        else 0) =
        (∑ E ∈ (offDiagArcs : Finset (Fin n × Fin n)).powerset,
          if ContainsArcs σ E ∧ ContainsArcs τ E then (-1 : ℚ) ^ #E else 0) *
        ((-1) ^ (σ.cycleType.card + τ.cycleType.card) * ((∏ v, ladderLam n (supportDeg σ τ v)) *
          forestPairSum n σ τ)) := by
      rw [sum_neg_one_pow_commonArcs]
      split_ifs with h
      · rw [det_eq_forestPairSum h, one_mul, mul_assoc]
      · rw [zero_mul]
    rw [h1, prod_ladderLam_eq_sum, forestPairSum, Finset.sum_mul]
    refine Finset.sum_congr rfl fun E _ => ?_
    rw [Finset.sum_mul_sum, Finset.mul_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun K _ => ?_
    rw [Finset.mul_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun Φσ _ => ?_
    rw [Finset.mul_sum, Finset.mul_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun Φτ _ => ?_
    rw [hG]
    ring
  unfold pairSum
  simp_rw [hstep]
  rw [sum_comm_six]
  refine Finset.sum_congr rfl fun E _ => Finset.sum_congr rfl fun K _ =>
    Finset.sum_congr rfl fun Φσ _ => Finset.sum_congr rfl fun Φτ _ => ?_
  by_cases hF : IsForestPair Φσ Φτ
  · rw [ite_eq_left hF]
    unfold lambdaSum
    rw [Finset.sum_filter, Finset.sum_filter, mul_assoc _ (∑ σ : Perm (Fin n), _), Finset.sum_mul_sum,
      Finset.mul_sum]
    refine Finset.sum_congr rfl fun σ _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun τ _ => ?_
    rw [hG]
    have hc : ∀ (ρ : Perm (Fin n)) (P : Finset (Fin n × Fin n)),
        (∀ p ∈ P ∪ E, ρ p.1 = p.2) ↔ ContainsArcs ρ P ∧ ContainsArcs ρ E := fun _ _ => containsArcs_union
    simp only [hc]
    by_cases c1 : ContainsArcs σ Φσ <;> by_cases c2 : ContainsArcs σ E <;>
      by_cases c3 : ContainsArcs τ Φτ <;> by_cases c4 : ContainsArcs τ E <;>
      by_cases c5 : K ⊆ σ.support <;> by_cases c6 : K ⊆ τ.support <;>
      simp only [c1, c2, c3, c4, c5, c6, hF, and_self, and_true, and_false,
        ite_true, ite_false, mul_zero, zero_mul]
    all_goals ring
  · rw [ite_eq_right hF]
    refine Finset.sum_eq_zero fun σ _ => Finset.sum_eq_zero fun τ _ => ?_
    rw [hG]
    simp [hF]

end PairSum

end AlonTarsiOrders
