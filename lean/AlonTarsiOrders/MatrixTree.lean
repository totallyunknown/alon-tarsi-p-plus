/-
Copyright (c) 2026 Nils Juenemann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Nils Juenemann
-/
import AlonTarsiOrders.ForestExpansion

/-!
# The matrix-tree theorem for digraphs and Lemma 5.2

This file proves the matrix-tree theorem for directed multigraphs (Tutte) and Lemma 5.2 of the paper: for an
Eulerian set of arcs `F` in the complete digraph `K_n^*`, the number `t(K_n^* - F)` of spanning arborescences of
the complement oriented towards any vertex satisfies `n^2 t(K_n^* - F) = det (n I - L_F)`.

## Representation

Multigraphs are represented as in `AlonTarsiOrders.ForestExpansion`: the arcs leaving `v` form a finite type
`arc v`, with heads `head v a`. A spanning arborescence oriented towards `r` (`IsArborescence head r φ`) is an
`ArcChoice` `φ` choosing exactly one out-arc at every vertex `v ≠ r` and none at `r`, such that following the chosen
arcs from any vertex reaches `r`; equivalently (`isArborescence_iff_isForest`) the chosen arcs contain no directed
cycle. The number of spanning arborescences towards `r` is `#(univ.filter (IsArborescence head r))`.

## Main results

* `AlonTarsiOrders.det_submatrix_outLaplacian`: the **matrix-tree theorem for digraphs**: the `(r, r)` minor of the
  out-degree Laplacian `L = D_out - A` of a multigraph without loops is the number of spanning arborescences
  oriented towards `r`. Equivalent forms: `det_updateRow_outLaplacian` (row `r` replaced by `e_r`) and
  `adjugate_outLaplacian_apply_self` (the diagonal entry `(r, r)` of the adjugate).
* `AlonTarsiOrders.adjugate_apply_eq_of_rowSum_colSum`: if all row sums and column sums of a square matrix over a
  commutative ring vanish, then all entries of its adjugate are equal.
* `AlonTarsiOrders.card_isArborescence_eq_of_isBalanced`: in a balanced multigraph without loops the number of
  spanning arborescences towards `r` does not depend on `r`.
* `AlonTarsiOrders.natCast_sq_mul_card_isArborescence_eq_det_fin`: **Lemma 5.2**: for an Eulerian set of arcs `F`
  without loops on `Fin n` and every vertex `r`, `n^2 t(K_n^* - F) = det (n I - L_F)`, where `t(K_n^* - F)` counts
  the spanning arborescences of `K_n^* - F` oriented towards `r`. The version for a general finite vertex set is
  `natCast_sq_mul_card_isArborescence_eq_det`.

## Proofs

*Matrix-tree theorem.* Replace row `r` of `L` by `e_r`; this does not change the `(r, r)` minor. Row `v ≠ r` is
`∑_{arcs (v, w)} (e_v - e_w)`, so expanding the determinant multilinearly in the rows gives a sum over the choices
of one out-arc at every `v ≠ r`. Each such matrix is the negative of the matrix of the forest expansion at `c = -1`
(`AlonTarsiOrders.ForestExpansion`): if the chosen arcs contain a directed cycle, its rows sum to zero; otherwise
only the identity permutation contributes and the determinant is `1`.

*All cofactors equal.* If the rows of `A` sum to zero, then `adj(A)_{ij} - adj(A)_{i'j}` is the determinant of `A`
with row `j` replaced by `e_i - e_{i'}`, a matrix whose rows still sum to zero, hence it vanishes. Column sums are
handled by transposition.

*Lemma 5.2.* With `G = K_n^* - F`, `L_G = n I - J - L_F` (`J` the all-ones matrix) has zero row sums and, since `F`
is Eulerian, zero column sums. So all entries of `adj(L_G)` equal `t(G)`. The matrix determinant lemma for `J`,
`det (L_G + J) = n ∑_j adj(L_G)_{jr}` for `L_G` with zero column sums, gives `det (n I - L_F) = n^2 t(G)`.
-/

namespace AlonTarsiOrders

open Finset Matrix

variable {V : Type*} [Fintype V] [DecidableEq V] {arc : V → Type*} [∀ v, Fintype (arc v)]
  {R : Type*} [CommRing R]

section Arborescence

/-- A spanning arborescence oriented towards `r`: a choice of exactly one out-arc at every vertex `v ≠ r` and of
no arc at `r`, such that following the chosen arcs from any vertex reaches `r`. -/
def IsArborescence (head : (v : V) → arc v → V) (r : V) (φ : ArcChoice arc) : Prop :=
  φ r = none ∧ (∀ v, v ≠ r → φ v ≠ none) ∧ ∀ v, ∃ k, (choiceNext head φ)^[k] v = r

omit [∀ v, Fintype (arc v)] in
/-- A choice of one out-arc at every vertex other than `r` (and none at `r`) is an arborescence towards `r` if and
only if the chosen arcs contain no directed cycle. -/
lemma isArborescence_iff_isForest (head : (v : V) → arc v → V) (r : V) (φ : ArcChoice arc) :
    IsArborescence head r φ ↔ φ r = none ∧ (∀ v, v ≠ r → φ v ≠ none) ∧ IsForest head φ := by
  have hfix : ∀ u, φ u = none → choiceNext head φ u = u := fun u hu => by simp [choiceNext, hu]
  constructor
  · rintro ⟨hr, hne, hreach⟩
    refine ⟨hr, hne, fun v k hk => ?_⟩
    by_contra hv
    obtain ⟨j, hj⟩ := hreach v
    have hper : Function.IsPeriodicPt (choiceNext head φ) (k + 1) v := hk
    have h1 : (choiceNext head φ)^[(k + 1) * (j + 1)] v = v := (hper.mul_const (j + 1)).eq
    have h2 : (k + 1) * (j + 1) = ((k + 1) * (j + 1) - j) + j := by
      have : j ≤ (k + 1) * (j + 1) := by nlinarith
      omega
    rw [h2, Function.iterate_add_apply, hj, Function.iterate_fixed (hfix r hr)] at h1
    exact hv (h1 ▸ hr)
  · rintro ⟨hr, hne, hfor⟩
    refine ⟨hr, hne, fun v => ?_⟩
    obtain ⟨a, b, hab, h⟩ := Finite.exists_ne_map_eq_of_infinite fun k : ℕ => (choiceNext head φ)^[k] v
    have key : ∀ a b, a < b → (choiceNext head φ)^[a] v = (choiceNext head φ)^[b] v →
        ∃ k, (choiceNext head φ)^[k] v = r := by
      intro a b hab h
      refine ⟨a, ?_⟩
      by_contra hu
      apply hne _ hu
      apply hfor _ (b - a - 1)
      rw [← Function.iterate_add_apply, show b - a - 1 + 1 + a = b by omega]
      exact h.symm
    rcases lt_or_gt_of_ne hab with hlt | hlt
    · exact key a b hlt h
    · exact key b a hlt h.symm

end Arborescence

section MatrixTree

variable (head : (v : V) → arc v → V) (r : V)

variable (R) in
/-- The row of the reduced Laplacian (row `r` replaced by `e_r`) at `v` contributed by the option `o`: `e_r` for
`v = r` and `o = none`, `e_v - e_w` for `v ≠ r` and an arc from `v` to `w`, and `0` otherwise. -/
def treeRow (v : V) : Option (arc v) → V → R
  | none => if v = r then Pi.single r 1 else 0
  | some a => if v = r then 0 else Pi.single v 1 - Pi.single (head v a) 1

variable (R) in
/-- The matrix whose row `v` is `treeRow R head r v (φ v)`. -/
def treeMatrix (φ : ArcChoice arc) : Matrix V V R :=
  Matrix.of fun v => treeRow R head r v (φ v)

omit [Fintype V] in
lemma updateRow_outLaplacian_eq_sum_treeRow (v : V) :
    ((outLaplacian R head).updateRow r (Pi.single r 1)) v = ∑ o, treeRow R head r v o := by
  by_cases hv : v = r
  · subst hv
    simp [Fintype.sum_option, treeRow]
  · rw [updateRow_ne hv]
    ext w
    simp [Fintype.sum_option, treeRow, hv, outLaplacian, adjMatrix, diagonal_apply, Pi.single_apply,
      Finset.sum_sub_distrib, Finset.sum_boole, eq_comm]

/-- Multilinear expansion of the reduced Laplacian in the rows. -/
lemma det_updateRow_outLaplacian_eq_sum :
    ((outLaplacian R head).updateRow r (Pi.single r 1)).det =
      ∑ φ : ArcChoice arc, (treeMatrix R head r φ).det := by
  have h : (outLaplacian R head).updateRow r (Pi.single r 1) = fun v => ∑ o, treeRow R head r v o :=
    funext (updateRow_outLaplacian_eq_sum_treeRow head r)
  unfold Matrix.det
  rw [h]
  exact (detRowAlternating : (V → R) [⋀^V]→ₗ[R] R).toMultilinearMap.map_sum
    fun v o => treeRow R head r v o

omit [Fintype V] [∀ v, Fintype (arc v)] in
lemma treeMatrix_eq_neg_choiceMatrix {φ : ArcChoice arc} (hr : φ r = none)
    (hne : ∀ v, v ≠ r → φ v ≠ none) :
    treeMatrix R head r φ = -choiceMatrix head (-1 : R) φ := by
  ext v w
  by_cases hv : v = r
  · subst hv
    show treeRow R head v v (φ v) w = -(choiceRow head (-1) v (φ v) w)
    rw [hr]
    simp only [treeRow, choiceRow, Pi.single_apply, ite_true]
    split_ifs <;> simp
  · obtain ⟨a, ha⟩ := Option.ne_none_iff_exists'.mp (hne v hv)
    simp [treeMatrix, choiceMatrix, treeRow, choiceRow, ha, hv]

omit [∀ v, Fintype (arc v)] in
lemma det_treeMatrix_of_not_shape {φ : ArcChoice arc}
    (h : ¬ (φ r = none ∧ ∀ v, v ≠ r → φ v ≠ none)) :
    (treeMatrix R head r φ).det = 0 := by
  rw [not_and_or] at h
  rcases h with h | h
  · obtain ⟨a, ha⟩ := Option.ne_none_iff_exists'.mp h
    exact det_eq_zero_of_row_eq_zero r fun w => by simp [treeMatrix, treeRow, ha]
  · push Not at h
    obtain ⟨v, hv, hφ⟩ := h
    exact det_eq_zero_of_row_eq_zero v fun w => by simp [treeMatrix, treeRow, hφ, hv]

omit [∀ v, Fintype (arc v)] in
lemma det_treeMatrix (hhead : ∀ v a, head v a ≠ v) (φ : ArcChoice arc) [Decidable (IsArborescence head r φ)] :
    (treeMatrix R head r φ).det = if IsArborescence head r φ then 1 else 0 := by
  by_cases hs : φ r = none ∧ ∀ v, v ≠ r → φ v ≠ none
  · rw [treeMatrix_eq_neg_choiceMatrix head r hs.1 hs.2, det_neg]
    by_cases hf : IsForest head φ
    · have harb : IsArborescence head r φ :=
        (isArborescence_iff_isForest head r φ).mpr ⟨hs.1, hs.2, hf⟩
      rw [ite_eq_left harb, det_choiceMatrix_of_isForest hhead hf, ← mul_assoc, ← pow_add, ← pow_add]
      have hle : numChosen φ ≤ Fintype.card V := (card_filter_le _ _).trans (card_univ (α := V)).le
      rw [show Fintype.card V + numChosen φ + (Fintype.card V - numChosen φ) = 2 * Fintype.card V by omega,
        pow_mul]
      simp
    · have harb : ¬ IsArborescence head r φ := fun h =>
        hf ((isArborescence_iff_isForest head r φ).mp h).2.2
      rw [ite_eq_right harb, det_choiceMatrix_of_not_isForest hf, mul_zero]
  · have harb : ¬ IsArborescence head r φ := fun h => hs ⟨h.1, h.2.1⟩
    rw [ite_eq_right harb, det_treeMatrix_of_not_shape head r hs]

open scoped Classical in
/-- **Matrix-tree theorem for digraphs** (Tutte), in the form with row `r` of the Laplacian replaced by `e_r`.
For a directed multigraph without loops and a vertex `r`, the determinant of the out-degree Laplacian with row
`r` replaced by the unit vector `e_r` is the number of spanning arborescences oriented towards `r`. -/
theorem det_updateRow_outLaplacian (hhead : ∀ v a, head v a ≠ v) :
    ((outLaplacian R head).updateRow r (Pi.single r 1)).det =
      (#(univ.filter (IsArborescence head r)) : R) := by
  rw [det_updateRow_outLaplacian_eq_sum, Finset.natCast_card_filter]
  exact Finset.sum_congr rfl fun φ _ => det_treeMatrix head r hhead φ

open scoped Classical in
/-- **Matrix-tree theorem for digraphs** (Tutte), adjugate form: the diagonal entry `(r, r)` of the adjugate of
the out-degree Laplacian is the number of spanning arborescences oriented towards `r`. -/
theorem adjugate_outLaplacian_apply_self (hhead : ∀ v a, head v a ≠ v) :
    adjugate (outLaplacian R head) r r = (#(univ.filter (IsArborescence head r)) : R) := by
  rw [adjugate_apply, det_updateRow_outLaplacian head r hhead]

open scoped Classical in
/-- **Matrix-tree theorem for digraphs** (Tutte). For a directed multigraph without loops on a finite vertex set
`V` and a vertex `r`, the `(r, r)` minor of the out-degree Laplacian `L = D_out - A`, i.e. the determinant of `L`
restricted to the vertices `v ≠ r`, is the number of spanning arborescences oriented towards `r`. -/
theorem det_submatrix_outLaplacian (hhead : ∀ v a, head v a ≠ v) :
    ((outLaplacian R head).submatrix (Subtype.val : {v // v ≠ r} → V) Subtype.val).det =
      (#(univ.filter (IsArborescence head r)) : R) := by
  rw [← det_updateRow_outLaplacian head r hhead,
    twoBlockTriangular_det _ (fun v => v ≠ r) fun i hi j hj => by
      rw [not_not] at hi
      subst hi
      simp [hj]]
  have hU : (((outLaplacian R head).updateRow r (Pi.single r 1)).toSquareBlockProp
      fun i => ¬i ≠ r).det = 1 := by
    have : Unique {v // ¬ v ≠ r} :=
      ⟨⟨⟨r, by simp⟩⟩, fun ⟨v, hv⟩ => Subtype.ext (not_not.mp hv)⟩
    rw [det_unique]
    have h1 : (default : {v // ¬ v ≠ r}).1 = r := not_not.mp (default : {v // ¬ v ≠ r}).2
    simp [toSquareBlockProp, toBlock_apply, h1]
  rw [hU, mul_one]
  congr 1
  ext i j
  simp [toSquareBlockProp, toBlock_apply, updateRow_ne i.2]

/-- The rows of an out-degree Laplacian sum to zero. -/
lemma outLaplacian_mulVec_one : outLaplacian R head *ᵥ 1 = 0 := by
  ext v
  have h := Finset.card_eq_sum_card_fiberwise (s := univ) (t := univ) (f := head v) (by simp)
  rw [Finset.card_univ] at h
  simp [outLaplacian, adjMatrix, mulVec, dotProduct, diagonal_apply, Finset.sum_sub_distrib, h]

/-- A multigraph is balanced (Eulerian in the sense of degrees) if at every vertex the out-degree equals the
in-degree. -/
def IsBalanced : Prop :=
  ∀ w, Fintype.card (arc w) = ∑ v, #(univ.filter fun a : arc v => head v a = w)

variable {head} in
/-- The columns of the out-degree Laplacian of a balanced multigraph sum to zero. -/
lemma one_vecMul_outLaplacian (h : IsBalanced head) : 1 ᵥ* outLaplacian R head = 0 := by
  ext w
  simp [outLaplacian, adjMatrix, vecMul, dotProduct, diagonal_apply, Finset.sum_sub_distrib, h w]

end MatrixTree

section Cofactors

variable {n : Type*} [Fintype n] [DecidableEq n]

/-- A square matrix over a commutative ring whose rows sum to zero has determinant zero. -/
lemma det_eq_zero_of_mulVec_one_eq_zero [Nonempty n] {A : Matrix n n R} (h : A *ᵥ 1 = 0) : A.det = 0 :=
  det_eq_zero_of_mulVec_eq_zero_of_mem_nonZeroDivisors h (i := Classical.arbitrary n)
    (by simp [one_mem])

/-- If all row sums of a square matrix over a commutative ring vanish, then every column of its adjugate is
constant. -/
theorem adjugate_apply_eq_of_mulVec_one_eq_zero {A : Matrix n n R} (h : A *ᵥ 1 = 0) (i i' j : n) :
    adjugate A i j = adjugate A i' j := by
  have : Nonempty n := ⟨i⟩
  rw [adjugate_apply, adjugate_apply]
  have hsplit : (Pi.single i 1 : n → R) = (Pi.single i 1 - Pi.single i' 1) + Pi.single i' 1 := by abel
  rw [hsplit, det_updateRow_add, add_eq_right]
  apply det_eq_zero_of_mulVec_one_eq_zero
  ext k
  by_cases hk : k = j
  · subst hk
    simp [mulVec, dotProduct, Finset.sum_sub_distrib]
  · have := congrFun h k
    simpa [mulVec, updateRow_ne hk] using this

/-- If all column sums of a square matrix over a commutative ring vanish, then every row of its adjugate is
constant. -/
theorem adjugate_apply_eq_of_one_vecMul_eq_zero {A : Matrix n n R} (h : 1 ᵥ* A = 0) (i j j' : n) :
    adjugate A i j = adjugate A i j' := by
  have h' : Aᵀ *ᵥ 1 = 0 := by rw [mulVec_transpose]; exact h
  have := adjugate_apply_eq_of_mulVec_one_eq_zero h' j j' i
  rw [← adjugate_transpose] at this
  simpa using this

/-- **All cofactors are equal.** If all row sums and all column sums of a square matrix over a commutative ring
vanish, then all entries of its adjugate are equal. -/
theorem adjugate_apply_eq_of_rowSum_colSum {A : Matrix n n R} (h₁ : A *ᵥ 1 = 0) (h₂ : 1 ᵥ* A = 0)
    (i j i' j' : n) : adjugate A i j = adjugate A i' j' :=
  (adjugate_apply_eq_of_mulVec_one_eq_zero h₁ i i' j).trans
    (adjugate_apply_eq_of_one_vecMul_eq_zero h₂ i' j j')

/-- The matrix determinant lemma for the all-ones matrix `J`, for a matrix whose columns sum to zero:
`det (A + J) = |n| ∑_j adj(A)_{j r}`. -/
lemma det_add_ones_of_one_vecMul_eq_zero {A : Matrix n n R} (h : 1 ᵥ* A = 0) (r : n) :
    (A + Matrix.of fun _ _ => (1 : R)).det = (Fintype.card n : R) * ∑ j, adjugate A j r := by
  set M := A + Matrix.of fun _ _ => (1 : R)
  have hsum : ∑ k, (fun _ => (1 : R)) k • M k = (Fintype.card n : R) • (1 : n → R) := by
    ext l
    have := congrFun h l
    simp only [vecMul, dotProduct, Pi.one_apply, one_mul, Pi.zero_apply] at this
    rw [Finset.sum_apply]
    simp [M, Finset.sum_add_distrib, this]
  have e1 : M.det = (M.updateRow r ((Fintype.card n : R) • (1 : n → R))).det := by
    rw [← hsum, det_updateRow_sum, smul_eq_mul, one_mul]
  rw [e1, det_updateRow_smul]
  congr 1
  let T : Matrix n n R :=
    1 + replicateCol Unit ((1 : n → R) - Pi.single r 1) * replicateRow Unit (Pi.single r (1 : R))
  have hT : T.det = 1 := by
    rw [det_one_add_replicateCol_mul_replicateRow]
    simp [dotProduct_sub]
  have hTapply : ∀ k m,
      T k m = (if k = m then 1 else 0) + (if k = r then 0 else 1) * (if m = r then 1 else 0) := by
    intro k m
    simp [T, Matrix.mul_apply, Matrix.one_apply, Pi.single_apply]
    split_ifs <;> simp_all
  have e2 : M.updateRow r 1 = T * A.updateRow r 1 := by
    ext k l
    rw [Matrix.mul_apply]
    simp only [hTapply, add_mul, Finset.sum_add_distrib, ite_mul, one_mul, zero_mul,
      Finset.sum_ite_eq, Finset.mem_univ, ite_true]
    by_cases hk : k = r
    · subst hk
      simp [M]
    · simp [M, hk]
  rw [e2, det_mul, hT, one_mul, det_eq_sum_mul_adjugate_row _ r]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [updateRow_self, Pi.one_apply, one_mul, adjugate_apply, adjugate_apply, updateRow_idem]

end Cofactors

open scoped Classical in
/-- In a balanced multigraph without loops the number of spanning arborescences oriented towards `r` does not
depend on `r`. -/
theorem card_isArborescence_eq_of_isBalanced {head : (v : V) → arc v → V} (hhead : ∀ v a, head v a ≠ v)
    (h : IsBalanced head) (r r' : V) :
    #(univ.filter (IsArborescence head r)) = #(univ.filter (IsArborescence head r')) := by
  have := adjugate_apply_eq_of_rowSum_colSum (outLaplacian_mulVec_one (R := ℤ) head)
    (one_vecMul_outLaplacian h) r r r' r'
  rw [adjugate_outLaplacian_apply_self head r hhead, adjugate_outLaplacian_apply_self head r' hhead] at this
  exact_mod_cast this

section CompleteDigraph

/-! ### Complements in the complete digraph -/

variable (V) in
/-- The arcs of the complete digraph `K_V^*` on `V`: all pairs `(v, w)` with `v ≠ w`. -/
def completeArcs : Finset (V × V) := univ.filter fun e => e.1 ≠ e.2

/-- A set of arcs `F` is Eulerian (balanced) if at every vertex the out-degree equals the in-degree. -/
def IsEulerianArcSet (F : Finset (V × V)) : Prop :=
  ∀ v, #(univ.filter fun w => (v, w) ∈ F) = #(univ.filter fun u => (u, v) ∈ F)

/-- The columns of the out-degree Laplacian of an Eulerian set of arcs sum to zero. -/
lemma one_vecMul_outLaplacian_arcSet {F : Finset (V × V)} (hF : IsEulerianArcSet F) :
    1 ᵥ* outLaplacian R (arcSetHead F) = 0 := by
  ext w
  simp [outLaplacian, vecMul, dotProduct, diagonal_apply, adjMatrix_arcSetHead_apply,
    Finset.sum_sub_distrib, Fintype.card_subtype, Finset.sum_boole, hF w]

lemma isBalanced_arcSetHead {F : Finset (V × V)} (hF : IsEulerianArcSet F) : IsBalanced (arcSetHead F) := by
  intro w
  rw [Fintype.card_subtype, hF w, Finset.card_filter]
  refine Finset.sum_congr rfl fun v _ => ?_
  by_cases hvw : (v, w) ∈ F
  · simp only [hvw, ite_true]
    rw [eq_comm, Finset.card_eq_one]
    refine ⟨⟨w, hvw⟩, ?_⟩
    ext a
    rw [Finset.mem_filter, Finset.mem_singleton]
    simp [arcSetHead, Subtype.ext_iff]
  · simp only [hvw, ite_false]
    rw [eq_comm, Finset.card_eq_zero, Finset.filter_eq_empty_iff]
    rintro ⟨x, hx⟩ _ h
    simp only [arcSetHead] at h
    exact hvw (h ▸ hx)

/-- The out-degree Laplacian of the complement `K_V^* - F` of a set of arcs `F` without loops is
`|V| I - J - L_F`, where `J` is the all-ones matrix. -/
lemma outLaplacian_completeArcs_sdiff {F : Finset (V × V)} (hF : ∀ e ∈ F, e.1 ≠ e.2) :
    outLaplacian R (arcSetHead (completeArcs V \ F)) =
      (Fintype.card V : R) • (1 : Matrix V V R) - (Matrix.of fun _ _ => (1 : R)) -
        outLaplacian R (arcSetHead F) := by
  ext v w
  simp only [outLaplacian, Matrix.sub_apply, Matrix.smul_apply, diagonal_apply, adjMatrix_arcSetHead_apply,
    of_apply, one_apply, smul_eq_mul]
  simp only [Fintype.card_subtype]
  by_cases hvw : v = w
  · subst hvw
    have h1 : ∑ x : V, (if x = v then (1 : R) else 0) = 1 := by simp
    have hdeg : (#(univ.filter fun x => (v, x) ∈ completeArcs V \ F) : R) +
        #(univ.filter fun x => (v, x) ∈ F) + 1 = Fintype.card V := by
      rw [Finset.natCast_card_filter, Finset.natCast_card_filter, ← h1, ← Finset.sum_add_distrib,
        ← Finset.sum_add_distrib, ← Finset.card_univ, Finset.cast_card]
      refine Finset.sum_congr rfl fun x _ => ?_
      have := hF (v, x)
      by_cases hx : x = v <;> by_cases hF' : (v, x) ∈ F <;> simp_all [completeArcs, eq_comm]
    have h2 : (v, v) ∉ completeArcs V \ F := by simp [completeArcs]
    have h3 : (v, v) ∉ F := fun h => hF _ h rfl
    simp only [h2, h3, ite_true, ite_false, mul_one]
    linear_combination hdeg
  · have h : (v, w) ∈ completeArcs V \ F ↔ (v, w) ∉ F := by simp [completeArcs, hvw]
    by_cases hF' : (v, w) ∈ F <;> simp [hvw, hF', h]

open scoped Classical in
/-- **Spanning arborescences of `K_V^* - F`** (Lemma 5.2 of the paper, for a general finite vertex set). Let `F` be
an Eulerian set of arcs without loops on `V` and `G = K_V^* - F` the complement of `F` in the complete digraph.
Then for every vertex `r` the number `t(G)` of spanning arborescences of `G` oriented towards `r` satisfies
`|V|^2 t(G) = det (|V| I - L_F)`. -/
theorem natCast_sq_mul_card_isArborescence_eq_det {F : Finset (V × V)} (hF : ∀ e ∈ F, e.1 ≠ e.2)
    (hE : IsEulerianArcSet F) (r : V) :
    (Fintype.card V : R) ^ 2 * #(univ.filter (IsArborescence (arcSetHead (completeArcs V \ F)) r)) =
      ((Fintype.card V : R) • (1 : Matrix V V R) - outLaplacian R (arcSetHead F)).det := by
  set G := completeArcs V \ F
  set L := outLaplacian R (arcSetHead G)
  set t : R := (#(univ.filter (IsArborescence (arcSetHead G) r)) : R)
  have hG : ∀ v (a : {w // (v, w) ∈ G}), arcSetHead G v a ≠ v := fun v a h => by
    have := a.2
    simp only [arcSetHead] at h
    simp [G, completeArcs, h] at this
  have hL : L = (Fintype.card V : R) • (1 : Matrix V V R) - (Matrix.of fun _ _ => (1 : R)) -
      outLaplacian R (arcSetHead F) := outLaplacian_completeArcs_sdiff hF
  have h₁ : L *ᵥ 1 = 0 := outLaplacian_mulVec_one _
  have h₂ : 1 ᵥ* L = 0 := by
    rw [hL, vecMul_sub, vecMul_sub, one_vecMul_outLaplacian_arcSet hE, vecMul_smul, vecMul_one]
    ext w
    simp [vecMul, dotProduct]
  have hadj : ∀ j, adjugate L j r = t := fun j =>
    (adjugate_apply_eq_of_rowSum_colSum h₁ h₂ j r r r).trans
      (adjugate_outLaplacian_apply_self (arcSetHead G) r hG)
  have hM : L + (Matrix.of fun _ _ => (1 : R)) =
      (Fintype.card V : R) • (1 : Matrix V V R) - outLaplacian R (arcSetHead F) := by
    rw [hL]
    abel
  rw [← hM, det_add_ones_of_one_vecMul_eq_zero h₂ r, Finset.sum_congr rfl fun j _ => hadj j,
    Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  ring

open scoped Classical in
/-- **Spanning arborescences of `K_n^* - F`** (Lemma 5.2 of the paper). Let `F` be an Eulerian set of arcs without
loops on `Fin n` and `G = K_n^* - F`. Then for every vertex `r` the number `t(G)` of spanning arborescences of `G`
oriented towards `r` satisfies `n^2 t(G) = det (n I - L_F)`. -/
theorem natCast_sq_mul_card_isArborescence_eq_det_fin {n : ℕ} {F : Finset (Fin n × Fin n)}
    (hF : ∀ e ∈ F, e.1 ≠ e.2) (hE : IsEulerianArcSet F) (r : Fin n) :
    (n : R) ^ 2 * #(univ.filter (IsArborescence (arcSetHead (completeArcs (Fin n) \ F)) r)) =
      ((n : R) • (1 : Matrix (Fin n) (Fin n) R) - outLaplacian R (arcSetHead F)).det := by
  simpa using natCast_sq_mul_card_isArborescence_eq_det (R := R) hF hE r

end CompleteDigraph

end AlonTarsiOrders
