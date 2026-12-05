/-
Copyright (c) 2026 Nils Juenemann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Nils Juenemann
-/
import Mathlib

/-!
# Forest expansion of `det (c I - L_F)`

This file proves Lemma 5.3 of the paper (forest expansion). Let `F` be a directed multigraph without loops on a
finite vertex set `V`, with parallel arcs distinguished, and let `L_F = D_F - A_F` be its out-degree Laplacian
(`D_F` the diagonal matrix of out-degrees, `A_F` the adjacency matrix counting parallel arcs). Then for every
element `c` of a commutative ring
`det (c I - L_F) = ∑_Φ (-1)^{|Φ|} c^{|V| - |Φ|}`,
where `Φ` runs over the forests of `F`: sets of arcs with at most one arc leaving each vertex and no directed cycle.

## Representation

* The multigraph is given by a type family `arc : V → Type*` (the arcs leaving `v`) together with a head map
  `head : (v : V) → arc v → V`; it has no loops if `head v a ≠ v` for all `v` and `a`.
* A set of arcs with at most one arc leaving each vertex is an `ArcChoice arc`, a map `φ : (v : V) → Option (arc v)`;
  `φ v = some a` means that `a` is the chosen arc leaving `v`, and `φ v = none` that no arc leaving `v` is chosen.
* `choiceNext head φ : V → V` sends `v` to the head of its chosen arc, and fixes `v` if no arc leaving `v` is chosen.
  The choice `φ` is a forest (`IsForest head φ`) if every vertex that returns to itself after at least one step of
  `choiceNext head φ` has no chosen arc, i.e. the chosen arcs contain no directed cycle.
* `numChosen φ` is the number of chosen arcs `|Φ|`.

## Main results

* `AlonTarsiOrders.det_smul_one_sub_outLaplacian`: the forest expansion (Lemma 5.3) for multigraphs.
* `AlonTarsiOrders.det_smul_one_sub_outLaplacian_arcSet`: the same for a set of arcs `F : Finset (V × V)`, with the
  forests as subsets `Φ ⊆ F` (`IsArcForest`).
* `AlonTarsiOrders.det_natCast_smul_one_sub_outLaplacian_arcSet`: the special case of a set of arcs on `Fin n` and
  `c = n`, in the form used in the paper.

## Proof

Row `v` of `c I - L_F` is `c e_v + ∑_{arcs (v, w)} (e_w - e_v)`. Expanding the determinant multilinearly in the rows
gives a sum over all choices `φ`. If the chosen arcs contain a directed cycle, the rows of its vertices sum to zero.
Otherwise every permutation other than the identity meets a zero entry in the Leibniz formula, and the diagonal
entries are `c` (no arc chosen) and `-1` (arc chosen).
-/

namespace AlonTarsiOrders

open Finset Matrix

variable {V : Type*} [Fintype V] [DecidableEq V] {arc : V → Type*} [∀ v, Fintype (arc v)]
  {R : Type*} [CommRing R]

section Defs

variable (R) in
/-- The adjacency matrix `A_F` of a multigraph: the entry `(v, w)` is the number of arcs from `v` to `w`. -/
def adjMatrix (head : (v : V) → arc v → V) : Matrix V V R :=
  Matrix.of fun v w => ((univ.filter fun a => head v a = w).card : R)

variable (R) in
/-- The out-degree Laplacian `L_F = D_F - A_F` of a multigraph, where `D_F` is the diagonal matrix of
out-degrees. -/
def outLaplacian (head : (v : V) → arc v → V) : Matrix V V R :=
  diagonal (fun v => (Fintype.card (arc v) : R)) - adjMatrix R head

variable (arc) in
/-- A choice of at most one out-arc at every vertex: `φ v = some a` chooses the arc `a` leaving `v`,
`φ v = none` chooses no arc at `v`. -/
abbrev ArcChoice : Type _ := (v : V) → Option (arc v)

/-- The successor map of a choice: the head of the chosen arc, or the vertex itself if no arc is chosen. -/
def choiceNext (head : (v : V) → arc v → V) (φ : ArcChoice arc) (v : V) : V :=
  (φ v).elim v (head v)

/-- A choice of out-arcs is a forest if the chosen arcs contain no directed cycle: every vertex that is mapped
to itself by an iterate `(choiceNext head φ)^[k + 1]` has no chosen arc. -/
def IsForest (head : (v : V) → arc v → V) (φ : ArcChoice arc) : Prop :=
  ∀ (v : V) (k : ℕ), (choiceNext head φ)^[k + 1] v = v → φ v = none

/-- The number of chosen arcs of a choice. -/
def numChosen (φ : ArcChoice arc) : ℕ :=
  #(univ.filter fun v => (φ v).isSome)

end Defs

section Proof

variable (head : (v : V) → arc v → V) (c : R)

/-- The row of `c I - L_F` at `v` contributed by the option `o`: `c e_v` for `o = none`, and `e_w - e_v` for an
arc from `v` to `w`. -/
def choiceRow (v : V) : Option (arc v) → V → R
  | none => Pi.single v c
  | some a => Pi.single (head v a) 1 - Pi.single v 1

/-- The matrix whose row `v` is `choiceRow head c v (φ v)`. -/
def choiceMatrix (φ : ArcChoice arc) : Matrix V V R :=
  Matrix.of fun v => choiceRow head c v (φ v)

omit [Fintype V] in
lemma row_eq_sum_choiceRow (v : V) :
    (c • (1 : Matrix V V R) - outLaplacian R head) v = ∑ o, choiceRow head c v o := by
  ext w
  simp [Fintype.sum_option, choiceRow, outLaplacian, adjMatrix, Matrix.one_apply, diagonal_apply,
    Pi.single_apply, Finset.sum_sub_distrib, Finset.sum_boole, eq_comm]
  ring

/-- Multilinear expansion of the determinant in the rows. -/
lemma det_eq_sum_choiceMatrix :
    (c • (1 : Matrix V V R) - outLaplacian R head).det =
      ∑ φ : ArcChoice arc, (choiceMatrix head c φ).det := by
  have h : (c • (1 : Matrix V V R) - outLaplacian R head) = fun v => ∑ o, choiceRow head c v o :=
    funext (row_eq_sum_choiceRow head c)
  unfold Matrix.det
  rw [h]
  exact (detRowAlternating : (V → R) [⋀^V]→ₗ[R] R).toMultilinearMap.map_sum
    fun v o => choiceRow head c v o

variable {head c}

omit [Fintype V] [∀ v, Fintype (arc v)] in
lemma choiceMatrix_apply_eq_zero {φ : ArcChoice arc} {v w : V} (h1 : w ≠ v) (h2 : w ≠ choiceNext head φ v) :
    choiceMatrix head c φ v w = 0 := by
  cases hφ : φ v with
  | none => simp [choiceMatrix, choiceRow, hφ, h1]
  | some a =>
    simp only [choiceNext, hφ, Option.elim] at h2
    simp [choiceMatrix, choiceRow, hφ, h1, h2]

omit [Fintype V] [∀ v, Fintype (arc v)] in
lemma choiceMatrix_apply_self (hhead : ∀ v a, head v a ≠ v) (φ : ArcChoice arc) (v : V) :
    choiceMatrix head c φ v v = if (φ v).isSome then -1 else c := by
  cases hφ : φ v with
  | none => simp [choiceMatrix, choiceRow, hφ]
  | some a => simp [choiceMatrix, choiceRow, hφ, (hhead v a).symm]

omit [Fintype V] [∀ v, Fintype (arc v)] in
lemma choiceMatrix_apply_of_some {φ : ArcChoice arc} {v : V} {a : arc v} (hφ : φ v = some a) :
    choiceMatrix head c φ v = Pi.single (choiceNext head φ v) 1 - Pi.single v 1 := by
  show choiceRow head c v (φ v) = _
  rw [hφ]
  simp [choiceRow, choiceNext, hφ]

omit [∀ v, Fintype (arc v)] in
/-- For a forest the matrix is triangular after reordering the vertices; only the identity permutation contributes
to the Leibniz formula. -/
lemma det_choiceMatrix_of_isForest (hhead : ∀ v a, head v a ≠ v) {φ : ArcChoice arc}
    (hφ : IsForest head φ) :
    (choiceMatrix head c φ).det = (-1) ^ numChosen φ * c ^ (Fintype.card V - numChosen φ) := by
  rw [det_apply, Finset.sum_eq_single (1 : Equiv.Perm V)]
  · simp only [Equiv.Perm.sign_one, Equiv.Perm.coe_one, id_eq, one_smul, choiceMatrix_apply_self hhead,
      Finset.prod_ite, Finset.prod_const, numChosen]
    congr 2
    have := Finset.card_filter_add_card_filter_not (s := (univ : Finset V))
      (fun v => (φ v).isSome = true)
    rw [Finset.card_univ] at this
    omega
  · intro σ _ hσ
    have : ∃ i, choiceMatrix head c φ (σ i) i = 0 := by
      by_contra hne
      push Not at hne
      have key : ∀ u, σ u ≠ u → choiceNext head φ u = σ⁻¹ u := by
        intro u hu
        by_contra hne'
        apply hne (σ⁻¹ u)
        apply choiceMatrix_apply_eq_zero
        · rw [show σ (σ⁻¹ u) = u from σ.apply_symm_apply u]
          intro h
          exact hu (by simpa using (congrArg σ h).symm)
        · rw [show σ (σ⁻¹ u) = u from σ.apply_symm_apply u]
          exact fun h => hne' h.symm
      have iter : ∀ k u, σ u ≠ u → (choiceNext head φ)^[k] u = (σ⁻¹ ^ k) u := by
        intro k
        induction k with
        | zero => simp
        | succ k ih =>
          intro u hu
          have hu' : σ (σ⁻¹ u) ≠ σ⁻¹ u := by
            rw [show σ (σ⁻¹ u) = u from σ.apply_symm_apply u]
            intro h
            exact hu (by simpa using (congrArg σ h.symm).symm)
          rw [Function.iterate_succ_apply, key u hu, ih _ hu', pow_succ, Equiv.Perm.mul_apply]
      obtain ⟨u, hu⟩ : ∃ u, σ u ≠ u := by
        by_contra h
        push Not at h
        exact hσ (Equiv.ext h)
      have hpos : 0 < orderOf σ⁻¹ := orderOf_pos σ⁻¹
      have hret : (choiceNext head φ)^[(orderOf σ⁻¹ - 1) + 1] u = u := by
        rw [Nat.sub_add_cancel hpos, iter _ u hu, pow_orderOf_eq_one]
        rfl
      have hnone := hφ u _ hret
      have hfix : choiceNext head φ u = u := by simp [choiceNext, hnone]
      rw [key u hu] at hfix
      apply hu
      conv_lhs => rw [← hfix]
      simp
    obtain ⟨i, hi⟩ := this
    rw [Finset.prod_eq_zero (f := fun j => choiceMatrix head c φ (σ j) j) (mem_univ i) hi, smul_zero]
  · simp

omit [∀ v, Fintype (arc v)] in
/-- If the chosen arcs contain a directed cycle, the rows of its vertices sum to zero. -/
lemma det_choiceMatrix_of_not_isForest {φ : ArcChoice arc} (hφ : ¬ IsForest head φ) :
    (choiceMatrix head c φ).det = 0 := by
  simp only [IsForest, not_forall] at hφ
  obtain ⟨v, k, hk, hv⟩ := hφ
  have hfix : ∀ u, φ u = none → choiceNext head φ u = u := fun u hu => by simp [choiceNext, hu]
  generalize hf : choiceNext head φ = f at hk hfix
  have hper : Function.IsPeriodicPt f (k + 1) v := hk
  have hp : 0 < Function.minimalPeriod f v := hper.minimalPeriod_pos (Nat.succ_pos k)
  have hpv : Function.IsPeriodicPt f (Function.minimalPeriod f v) v :=
    Function.isPeriodicPt_minimalPeriod f v
  have hinj' : Set.InjOn (fun j => f^[j] v) (Set.Iio (Function.minimalPeriod f v)) :=
    Function.iterate_injOn_Iio_minimalPeriod
  generalize Function.minimalPeriod f v = p at hp hpv hinj'
  have hchosen : ∀ j, φ (f^[j] v) ≠ none := by
    intro j hj
    have h1 : f^[p * (j + 1)] v = v := (hpv.mul_const (j + 1)).eq
    have h2 : p * (j + 1) = (p * (j + 1) - j) + j := by
      have : j ≤ p * (j + 1) := by nlinarith
      omega
    rw [h2, Function.iterate_add_apply, Function.iterate_fixed (hfix _ hj)] at h1
    exact hv (h1 ▸ hj)
  have hrow : ∀ j, choiceMatrix head c φ (f^[j] v) =
      Pi.single (f^[j + 1] v) 1 - Pi.single (f^[j] v) 1 := by
    intro j
    obtain ⟨a, ha⟩ := Option.ne_none_iff_exists'.mp (hchosen j)
    rw [choiceMatrix_apply_of_some ha, Function.iterate_succ_apply', hf]
  have hsum : ∑ u ∈ (range p).image (fun j => f^[j] v), choiceMatrix head c φ u = 0 := by
    rw [Finset.sum_image (f := fun u => (choiceMatrix head c φ u : V → R)) (s := range p)
      fun i hi j hj h => hinj' (by simpa using hi) (by simpa using hj) h]
    simp_rw [hrow]
    rw [Finset.sum_range_sub (fun j => (Pi.single (f^[j] v) (1 : R) : V → R)), hpv.eq]
    simp
  have hvS : v ∈ (range p).image (fun j => f^[j] v) :=
    Finset.mem_image.mpr ⟨0, Finset.mem_range.mpr hp, rfl⟩
  have hz : (∑ u, (if u ∈ (range p).image (fun j => f^[j] v) then (1 : R) else 0) •
      (choiceMatrix head c φ u : V → R)) = 0 := by
    rw [← hsum, ← Finset.sum_filter_of_ne (p := (· ∈ (range p).image (fun j => f^[j] v)))
      (fun u _ hu => by by_contra h; simp [h] at hu)]
    refine Finset.sum_congr (by ext; simp) fun u hu => ?_
    simp only [hu, ↓reduceIte, one_smul]
  have h := det_updateRow_sum (choiceMatrix head c φ) v
    (fun u => if u ∈ (range p).image (fun j => f^[j] v) then 1 else 0)
  rw [hz] at h
  simp only [hvS, ↓reduceIte, one_smul] at h
  rw [← h]
  exact det_eq_zero_of_row_eq_zero v (by simp)

end Proof

open scoped Classical in
/-- **Forest expansion** (Lemma 5.3 of the paper). Let `F` be a directed multigraph without loops on the finite
vertex set `V`, given by the arcs `arc v` leaving each vertex `v` and their heads `head v a ≠ v`, and let
`L_F = outLaplacian R head` be its out-degree Laplacian. Then for every `c` in a commutative ring
`det (c I - L_F) = ∑_Φ (-1)^{|Φ|} c^{|V| - |Φ|}`, where `Φ` runs over the forests of `F`, i.e. the choices of at
most one out-arc at every vertex without a directed cycle. -/
theorem det_smul_one_sub_outLaplacian (head : (v : V) → arc v → V) (hhead : ∀ v a, head v a ≠ v) (c : R) :
    (c • (1 : Matrix V V R) - outLaplacian R head).det =
      ∑ φ ∈ univ.filter (IsForest head),
        (-1) ^ numChosen φ * c ^ (Fintype.card V - numChosen φ) := by
  rw [det_eq_sum_choiceMatrix, ← Finset.sum_filter_add_sum_filter_not univ (IsForest head)]
  rw [Finset.sum_eq_zero (s := univ.filter fun φ => ¬ IsForest head φ)
    (fun φ hφ => det_choiceMatrix_of_not_isForest (mem_filter.mp hφ).2), add_zero]
  exact Finset.sum_congr rfl fun φ hφ => det_choiceMatrix_of_isForest hhead (mem_filter.mp hφ).2

section ArcSet

/-! ### Sets of arcs

A set of arcs `F : Finset (V × V)` is the multigraph without parallel arcs whose arcs leaving `v` are the `w` with
`(v, w) ∈ F`. Its forests are the subsets `Φ ⊆ F` with at most one arc leaving each vertex and no directed
cycle. -/

variable (F : Finset (V × V))

/-- The head map of a set of arcs `F`: the arcs leaving `v` are the vertices `w` with `(v, w) ∈ F`. -/
def arcSetHead : (v : V) → {w // (v, w) ∈ F} → V := fun _ a => a.1

/-- A set of arcs `Φ` is a forest if at most one arc of `Φ` leaves each vertex and `Φ` contains no directed
cycle. -/
def IsArcForest (Φ : Finset (V × V)) : Prop :=
  (∀ e ∈ Φ, ∀ e' ∈ Φ, e.1 = e'.1 → e = e') ∧
    ∀ v, ¬ Relation.TransGen (fun u w => (u, w) ∈ Φ) v v

/-- The adjacency matrix of a set of arcs `F` is its indicator matrix. -/
lemma adjMatrix_arcSetHead_apply (v w : V) :
    adjMatrix R (arcSetHead F) v w = if (v, w) ∈ F then 1 else 0 := by
  simp only [adjMatrix, Matrix.of_apply]
  split_ifs with h
  · rw [Finset.card_eq_one.mpr ⟨⟨w, h⟩, ?_⟩, Nat.cast_one]
    ext a
    rw [Finset.mem_filter, Finset.mem_singleton, Subtype.ext_iff]
    simp [arcSetHead]
  · rw [Finset.card_eq_zero.mpr ?_, Nat.cast_zero]
    exact filter_eq_empty_iff.mpr fun a _ ha => h (by simp only [arcSetHead] at ha; exact ha ▸ a.2)

variable {F}

/-- The set of arcs chosen by a choice of out-arcs of `F`. -/
def choiceArcs (φ : ArcChoice fun v => {w // (v, w) ∈ F}) : Finset (V × V) :=
  F.filter fun e => (φ e.1).map Subtype.val = some e.2

omit [Fintype V] in
lemma mem_choiceArcs {φ : ArcChoice fun v => {w // (v, w) ∈ F}} {v w : V} :
    (v, w) ∈ choiceArcs φ ↔ ∃ a, φ v = some a ∧ a.1 = w := by
  constructor
  · intro h
    simp only [choiceArcs, mem_filter, Option.map_eq_some_iff] at h
    obtain ⟨_, a, ha, rfl⟩ := h
    exact ⟨a, ha, rfl⟩
  · rintro ⟨a, ha, rfl⟩
    simp [choiceArcs, ha, a.2]

omit [Fintype V] in
lemma mem_choiceArcs_iff_next {φ : ArcChoice fun v => {w // (v, w) ∈ F}} {v w : V} :
    (v, w) ∈ choiceArcs φ ↔ φ v ≠ none ∧ choiceNext (arcSetHead F) φ v = w := by
  rw [mem_choiceArcs]
  cases h : φ v <;> simp [choiceNext, arcSetHead, h]

omit [Fintype V] in
lemma reflTransGen_iterate_next (φ : ArcChoice fun v => {w // (v, w) ∈ F}) (u : V) (j : ℕ) :
    Relation.ReflTransGen (fun a b => (a, b) ∈ choiceArcs φ) u ((choiceNext (arcSetHead F) φ)^[j] u) := by
  induction j with
  | zero => exact Relation.ReflTransGen.refl
  | succ j ih =>
    rw [Function.iterate_succ_apply']
    by_cases h : φ ((choiceNext (arcSetHead F) φ)^[j] u) = none
    · rwa [show choiceNext (arcSetHead F) φ ((choiceNext (arcSetHead F) φ)^[j] u) =
        (choiceNext (arcSetHead F) φ)^[j] u by
        simp [choiceNext, h]]
    · exact ih.tail (mem_choiceArcs_iff_next.mpr ⟨h, rfl⟩)

omit [Fintype V] in
lemma isForest_arcSetHead_iff (φ : ArcChoice fun v => {w // (v, w) ∈ F}) :
    IsForest (arcSetHead F) φ ↔ ∀ v, ¬ Relation.TransGen (fun a b => (a, b) ∈ choiceArcs φ) v v := by
  constructor
  · intro hφ v hv
    have key : ∀ b, Relation.TransGen (fun a b => (a, b) ∈ choiceArcs φ) v b →
        φ v ≠ none ∧ ∃ k, (choiceNext (arcSetHead F) φ)^[k + 1] v = b := by
      intro b hb
      induction hb with
      | single h => exact ⟨(mem_choiceArcs_iff_next.mp h).1, 0, (mem_choiceArcs_iff_next.mp h).2⟩
      | tail _ h ih =>
        obtain ⟨hne, k, hk⟩ := ih
        exact ⟨hne, k + 1, by rw [Function.iterate_succ_apply', hk]; exact (mem_choiceArcs_iff_next.mp h).2⟩
    obtain ⟨hne, k, hk⟩ := key v hv
    exact hne (hφ v k hk)
  · intro h v k hk
    by_contra hne
    apply h v
    have h1 : (v, choiceNext (arcSetHead F) φ v) ∈ choiceArcs φ := mem_choiceArcs_iff_next.mpr ⟨hne, rfl⟩
    have h2 := reflTransGen_iterate_next φ (choiceNext (arcSetHead F) φ v) k
    rw [← Function.iterate_succ_apply, hk] at h2
    exact Relation.TransGen.head' h1 h2

lemma card_choiceArcs (φ : ArcChoice fun v => {w // (v, w) ∈ F}) : #(choiceArcs φ) = numChosen φ := by
  unfold numChosen
  refine Finset.card_bij (fun e _ => e.1) ?_ ?_ ?_
  · rintro ⟨v, w⟩ he
    obtain ⟨a, ha, -⟩ := mem_choiceArcs.mp he
    simp [ha]
  · rintro ⟨v, w⟩ he ⟨v', w'⟩ he' hvv
    simp only at hvv
    subst hvv
    obtain ⟨a, ha, rfl⟩ := mem_choiceArcs.mp he
    obtain ⟨a', ha', rfl⟩ := mem_choiceArcs.mp he'
    rw [ha] at ha'
    cases ha'
    rfl
  · intro v hv
    simp only [mem_filter, mem_univ, true_and, Option.isSome_iff_exists] at hv
    obtain ⟨a, ha⟩ := hv
    exact ⟨(v, a.1), mem_choiceArcs.mpr ⟨a, ha, rfl⟩, rfl⟩

omit [Fintype V] in
lemma choiceArcs_injective : Function.Injective (choiceArcs (F := F)) := by
  have key : ∀ φ ψ : ArcChoice (fun v => {w // (v, w) ∈ F}), choiceArcs φ ⊆ choiceArcs ψ →
      ∀ v a, φ v = some a → ψ v = some a := by
    intro φ ψ h v a ha
    obtain ⟨b, hb, hab⟩ := mem_choiceArcs.mp (h (mem_choiceArcs.mpr ⟨a, ha, rfl⟩))
    rw [hb, Subtype.ext hab]
  intro φ ψ h
  funext v
  cases hφ : φ v with
  | some a => exact (key φ ψ h.le v a hφ).symm
  | none =>
    cases hψ : ψ v with
    | none => rfl
    | some b => rw [key ψ φ h.ge v b hψ] at hφ; cases hφ

omit [Fintype V] in
lemma exists_choiceArcs_eq {Φ : Finset (V × V)} (hΦ : Φ ⊆ F)
    (hone : ∀ e ∈ Φ, ∀ e' ∈ Φ, e.1 = e'.1 → e = e') :
    ∃ φ : ArcChoice (fun v => {w // (v, w) ∈ F}), choiceArcs φ = Φ := by
  classical
  refine ⟨fun v => if h : ∃ w, (v, w) ∈ Φ then some ⟨h.choose, hΦ h.choose_spec⟩ else none, ?_⟩
  ext ⟨v, w⟩
  rw [mem_choiceArcs]
  constructor
  · rintro ⟨a, ha, rfl⟩
    split_ifs at ha with h
    cases ha
    exact h.choose_spec
  · intro hvw
    have h : ∃ w, (v, w) ∈ Φ := ⟨w, hvw⟩
    refine ⟨⟨h.choose, hΦ h.choose_spec⟩, by simp [h], ?_⟩
    exact congrArg Prod.snd (hone _ h.choose_spec _ hvw rfl)

end ArcSet

open scoped Classical in
/-- **Forest expansion for a set of arcs** (Lemma 5.3 of the paper, for a digraph without parallel arcs). Let
`F` be a set of arcs without loops on the finite vertex set `V`, and `L_F = D_F - A_F` its out-degree Laplacian. Then
`det (c I - L_F) = ∑_Φ (-1)^{|Φ|} c^{|V| - |Φ|}`, where `Φ` runs over the forests contained in `F`. -/
theorem det_smul_one_sub_outLaplacian_arcSet (F : Finset (V × V)) (hF : ∀ e ∈ F, e.1 ≠ e.2) (c : R) :
    (c • (1 : Matrix V V R) - outLaplacian R (arcSetHead F)).det =
      ∑ Φ ∈ F.powerset.filter IsArcForest, (-1) ^ #Φ * c ^ (Fintype.card V - #Φ) := by
  rw [det_smul_one_sub_outLaplacian (arcSetHead F) (fun v a => (hF (v, a.1) a.2).symm) c]
  refine Finset.sum_bij (fun φ _ => choiceArcs φ) ?_ ?_ ?_ ?_
  · intro φ hφ
    have hφ' := (isForest_arcSetHead_iff φ).mp (mem_filter.mp hφ).2
    refine mem_filter.mpr ⟨mem_powerset.mpr (filter_subset _ _), ?_, hφ'⟩
    rintro ⟨v, w⟩ he ⟨v', w'⟩ he' hvv
    simp only at hvv
    subst hvv
    obtain ⟨a, ha, rfl⟩ := mem_choiceArcs.mp he
    obtain ⟨a', ha', rfl⟩ := mem_choiceArcs.mp he'
    rw [ha] at ha'
    cases ha'
    rfl
  · intro φ _ ψ _ h
    exact choiceArcs_injective h
  · intro Φ hΦ
    obtain ⟨hsub, hone, hacyc⟩ := mem_filter.mp hΦ
    obtain ⟨φ, rfl⟩ := exists_choiceArcs_eq (mem_powerset.mp hsub) hone
    exact ⟨φ, mem_filter.mpr ⟨mem_univ _, (isForest_arcSetHead_iff φ).mpr hacyc⟩, rfl⟩
  · intro φ _
    rw [card_choiceArcs]

open scoped Classical in
/-- **Forest expansion at `c = n`** (Lemma 5.3 of the paper, in the form used there). For a set `F` of arcs
without loops on `Fin n`, `det (n I - L_F) = ∑_Φ (-1)^{|Φ|} n^{n - |Φ|}`, where `Φ` runs over the forests
contained in `F`. -/
theorem det_natCast_smul_one_sub_outLaplacian_arcSet {n : ℕ} (F : Finset (Fin n × Fin n))
    (hF : ∀ e ∈ F, e.1 ≠ e.2) :
    ((n : R) • (1 : Matrix (Fin n) (Fin n) R) - outLaplacian R (arcSetHead F)).det =
      ∑ Φ ∈ F.powerset.filter IsArcForest, (-1) ^ #Φ * (n : R) ^ (n - #Φ) := by
  simpa using det_smul_one_sub_outLaplacian_arcSet F hF (n : R)


end AlonTarsiOrders
