/-
Copyright (c) 2026 Nils Juenemann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Nils Juenemann
-/
import Mathlib
import Common.DeterminantFormula

/-!
# Full layers (Section 7, Lemma 7.2)

For `k, N ≥ 0` let `A_k(N, a) = Σ_σ ∏_i (-1)^c(σ_i) · det(a I + P_{σ_1} + ... + P_{σ_k})`, the sum over the
`k`-tuples `σ = (σ_1, ..., σ_k)` of derangements of `Fin N` that are pairwise arc-disjoint
(`σ_i v ≠ σ_j v` for `i ≠ j`), where `c(σ)` is the number of cycles and `P_σ` the permutation matrix
(`Equiv.Perm.permMatrix`, entry `(v, w)` equal to `1` iff `σ v = w`). It is a polynomial in `a` with integer
coefficients (`fullLayerPoly k N`); `fullLayerPoly_eval` evaluates it at an integer. For `N = 0` there is exactly
one tuple and `A_k(0, a) = 1`; for `k = 0` the only tuple is the empty tuple and `A_0(N, a) = a^N`.

For `k, N ≥ 0` let `S_k(N)` (`symmetricLayerSum k N`) be the sum of `∏_{i=0}^{k+1} sgn π_i` over the tuples
`(π_0, π_1, ..., π_{k+1})` of permutations of `Fin N` such that in every row `v` the values
`π_1(v), ..., π_{k+1}(v)` are pairwise distinct and `π_0(v)` is one of them. Lemma 7.2 of the paper, for even
`k`:

* `fullLayer_eval_one`: `N! A_k(N, 1) = S_k(N)`;
* `fullLayer_derivative`: `(k + 1) ∂_a A_k(N, a)|_{a=1} = N A_k(N, 1)`;
* `fullLayer_latin`: `A_k(k + 2, 1) (k + 2)! = -(k + 1) D_{k+2}`, with `D_n` the signed number of Latin squares
  (`DeterminantFormula.signedLatinCount`).

Proof outline. For a full derangement `(-1)^c(σ) = (-1)^N sgn σ`, so for even `k` the sign is `∏ sgn σ_i`
(`fl_cycleSign`). The matrix `I + Σ P_{σ_i}` is a 0/1 matrix, so its determinant is the signed count of the
`π_0` with `π_0 v ∈ {v, σ_1 v, ..., σ_k v}` (`fl_det_layer`). With `π_1 = id` and `π_{i+1} = σ_i` this is the
part of `S_k(N)` with `π_1 = id`; right multiplication of all `π_i` by a permutation preserves the summands
(`fl_reduce`). The derivative counts the fixed points of `π_0`, i.e. the rows with `π_0 v = π_1 v`; swapping
`π_1` with `π_i` shows that all indices contribute equally, and in every row exactly one index does
(`fullLayer_derivative`). For `N = k + 2` the missing value of each row defines a permutation `μ` completing the
tuple to a Latin square, and the sum over `π_0` is `det(J - P_μ) = -(k + 1) sgn μ` (`fl_inner_latin`).
-/

namespace AlonTarsiOrders

open Finset Matrix Polynomial Equiv WeightedPermanent
open scoped Nat

variable {k m N : ℕ}

/-! ## Definitions -/

/-- A `k`-tuple of full layers: derangements of `Fin N` (no fixed points) that are pairwise arc-disjoint. -/
def IsFullLayerTuple (σ : Fin k → Perm (Fin N)) : Prop :=
  (∀ i v, σ i v ≠ v) ∧ ∀ i j, i ≠ j → ∀ v, σ i v ≠ σ j v

instance (σ : Fin k → Perm (Fin N)) : Decidable (IsFullLayerTuple σ) := by
  unfold IsFullLayerTuple; infer_instance

/-- The matrix `a I + P_{σ_1} + ... + P_{σ_k}`; the permutation matrix `P_σ` has entry `1` at `(v, σ v)`. -/
def layerMatrix {R : Type*} [CommRing R] (a : R) (σ : Fin k → Perm (Fin N)) : Matrix (Fin N) (Fin N) R :=
  a • 1 + ∑ i, (σ i).permMatrix R

/-- The polynomial `A_k(N, a) = Σ_σ ∏_i (-1)^c(σ_i) det(a I + P_{σ_1} + ... + P_{σ_k})` in the variable `a = X`,
summed over the `k`-tuples of pairwise arc-disjoint derangements of `Fin N`; `c(σ)` is the number of cycles. -/
noncomputable def fullLayerPoly (k N : ℕ) : ℤ[X] :=
  ∑ σ ∈ univ.filter (fun σ : Fin k → Perm (Fin N) => IsFullLayerTuple σ),
    C (∏ i, (-1 : ℤ) ^ (σ i).cycleType.card) * (layerMatrix (X : ℤ[X]) σ).det

/-- The row condition of `S_k(N)`: in every row `v` the values `ρ_j v` are pairwise distinct and `π v` is one of
them. -/
def LayerRowCond (π : Perm (Fin N)) (ρ : Fin m → Perm (Fin N)) : Prop :=
  (∀ v, Function.Injective fun j => ρ j v) ∧ ∀ v, ∃ j, ρ j v = π v

instance (π : Perm (Fin N)) (ρ : Fin m → Perm (Fin N)) : Decidable (LayerRowCond π ρ) := by
  unfold LayerRowCond; infer_instance

/-- `S_k(N)`: the sum of `sgn π_0 ∏_{j} sgn ρ_j` over `π_0` and `(k+1)`-tuples `ρ = (π_1, ..., π_{k+1})` of
permutations of `Fin N` such that in every row `v` the values `π_1 v, ..., π_{k+1} v` are pairwise distinct and
`π_0 v` is one of them. -/
noncomputable def symmetricLayerSum (k N : ℕ) : ℤ :=
  ∑ π : Perm (Fin N), ∑ ρ : Fin (k + 1) → Perm (Fin N),
    if LayerRowCond π ρ then sgnW π * ∏ j, sgnW (ρ j) else 0

/-! ## Entries and evaluation -/

/-- Entries of the permutation matrix: `P_σ v w = 1` iff `σ v = w`. -/
lemma fl_permMatrix_apply {R : Type*} [Zero R] [One R] (σ : Perm (Fin N)) (v w : Fin N) :
    σ.permMatrix R v w = if σ v = w then 1 else 0 := by
  simp [Perm.permMatrix, PEquiv.toMatrix_apply]

/-- Entries of `a I + Σ P_{σ_i}`. -/
lemma fl_layerMatrix_apply {R : Type*} [CommRing R] (a : R) (σ : Fin k → Perm (Fin N)) (v w : Fin N) :
    layerMatrix a σ v w = (if v = w then a else 0) + ∑ i, if σ i v = w then 1 else 0 := by
  simp only [layerMatrix, Matrix.add_apply, Matrix.smul_apply, Matrix.sum_apply, fl_permMatrix_apply,
    Matrix.one_apply, smul_eq_mul, mul_ite, mul_one, mul_zero]

/-- Evaluation of `A_k(N, a)` at an integer `a`. -/
theorem fullLayerPoly_eval (k N : ℕ) (a : ℤ) :
    (fullLayerPoly k N).eval a = ∑ σ ∈ univ.filter (fun σ : Fin k → Perm (Fin N) => IsFullLayerTuple σ),
      (∏ i, (-1 : ℤ) ^ (σ i).cycleType.card) * (layerMatrix a σ).det := by
  unfold fullLayerPoly
  rw [eval_finsetSum]
  refine sum_congr rfl fun σ _ => ?_
  rw [eval_mul, eval_C, ← coe_evalRingHom, RingHom.map_det]
  congr 2
  ext v w
  simp only [RingHom.mapMatrix_apply, Matrix.map_apply, fl_layerMatrix_apply, coe_evalRingHom, eval_add,
    eval_finsetSum, apply_ite (eval a), eval_X, eval_zero, eval_one]

/-! ## Determinants of 0/1 matrices and the layer matrix at `a = 1` -/

/-- The determinant of a 0/1 matrix is the signed count of the permutations inside its support. -/
lemma fl_det_indicator (p : Fin N → Fin N → Prop) [∀ v w, Decidable (p v w)] :
    (Matrix.of fun v w => if p v w then (1 : ℤ) else 0).det =
      ∑ π : Perm (Fin N), sgnW π * if ∀ v, p v (π v) then 1 else 0 := by
  rw [← det_transpose, det_apply']
  refine sum_congr rfl fun π _ => ?_
  simp only [transpose_apply, of_apply, sgnW, Int.cast_id]
  rw [Fintype.prod_boole]
  congr

/-- For an injective `f`, the number of `j` with `f j = w` is `1` if `w` is a value of `f` and `0` otherwise. -/
lemma fl_sum_boole_inj {ι α : Type*} [Fintype ι] [DecidableEq α] {f : ι → α} (hf : Function.Injective f)
    (w : α) : (∑ j, if f j = w then (1 : ℤ) else 0) = if ∃ j, f j = w then 1 else 0 := by
  split_ifs with h
  · obtain ⟨j, hj⟩ := h
    rw [sum_eq_single j (fun j' _ hj' => ite_eq_right fun h' => hj' (hf (h'.trans hj.symm))) (by simp)]
    simp [hj]
  · simp only [not_exists] at h
    simp [h]

/-- The tuple `(id, σ_1, ..., σ_k)`. -/
lemma fl_cons_apply_eq (σ : Fin k → Perm (Fin N)) (v : Fin N) :
    (fun j => (Fin.cons 1 σ : Fin (k + 1) → Perm (Fin N)) j v) = Fin.cons v (fun i => σ i v) := by
  funext j
  refine Fin.cases ?_ (fun i => ?_) j <;> simp

/-- `σ` is a tuple of pairwise arc-disjoint derangements iff the rows of `(id, σ_1, ..., σ_k)` are injective. -/
lemma fl_cons_rowInj_iff (σ : Fin k → Perm (Fin N)) :
    (∀ v, Function.Injective fun j => (Fin.cons 1 σ : Fin (k + 1) → Perm (Fin N)) j v) ↔
      IsFullLayerTuple σ := by
  simp only [fl_cons_apply_eq, Fin.cons_injective_iff, Set.mem_range, not_exists]
  constructor
  · intro h
    exact ⟨fun i v => h v |>.1 i, fun i j hij v hv => hij (h v |>.2 hv)⟩
  · rintro ⟨h1, h2⟩ v
    refine ⟨fun i => h1 i v, fun i j hij => ?_⟩
    by_contra hne
    exact h2 i j hne v hij

/-- The sign product of `(id, σ_1, ..., σ_k)`. -/
lemma fl_prod_sgn_cons (σ : Fin k → Perm (Fin N)) :
    ∏ j, sgnW ((Fin.cons 1 σ : Fin (k + 1) → Perm (Fin N)) j) = ∏ i, sgnW (σ i) := by
  rw [Fin.prod_univ_succ]
  simp [sgnW]

/-- For a full derangement, `(-1)^c(σ) = (-1)^N sgn σ`. -/
lemma fl_neg_one_pow_cycleType (σ : Perm (Fin N)) (h : ∀ v, σ v ≠ v) :
    (-1 : ℤ) ^ σ.cycleType.card = (-1) ^ N * sgnW σ := by
  have hsupp : σ.support = univ := eq_univ_of_forall fun v => Perm.mem_support.2 (h v)
  have hs : sgnW σ = (-1) ^ (N + σ.cycleType.card) := by
    simp [sgnW, Perm.sign_of_cycleType, Perm.sum_cycleType, hsupp]
  rw [hs, pow_add, ← mul_assoc, ← pow_add, ← two_mul, pow_mul, neg_one_sq, one_pow, one_mul]

/-- For even `k` the sign of a tuple of full layers is the product of the signs. -/
lemma fl_cycleSign (hk : Even k) {σ : Fin k → Perm (Fin N)} (h : IsFullLayerTuple σ) :
    ∏ i, (-1 : ℤ) ^ (σ i).cycleType.card = ∏ i, sgnW (σ i) := by
  rw [prod_congr rfl fun i _ => fl_neg_one_pow_cycleType (σ i) (h.1 i), prod_mul_distrib, prod_const,
    card_univ, Fintype.card_fin, ← pow_mul, (hk.mul_left N).neg_one_pow, one_mul]

/-- The entries of `I + Σ P_{σ_i}` for a tuple of full layers: `1` iff `w ∈ {v, σ_1 v, ..., σ_k v}`. -/
lemma fl_layerMatrix_one_apply {σ : Fin k → Perm (Fin N)} (h : IsFullLayerTuple σ) (v w : Fin N) :
    layerMatrix (1 : ℤ) σ v w =
      if ∃ j, (Fin.cons 1 σ : Fin (k + 1) → Perm (Fin N)) j v = w then 1 else 0 := by
  have hs := fl_sum_boole_inj ((fl_cons_rowInj_iff σ).2 h v) w
  beta_reduce at hs
  rw [fl_layerMatrix_apply]
  convert hs using 1
  · rw [Fin.sum_univ_succ]
    simp [eq_comm]
  · split_ifs <;> rfl

/-- `det(I + Σ P_{σ_i})` is the signed count of the `π` with `π v ∈ {v, σ_1 v, ..., σ_k v}` for all `v`. -/
lemma fl_det_layer {σ : Fin k → Perm (Fin N)} (h : IsFullLayerTuple σ) :
    (layerMatrix (1 : ℤ) σ).det = ∑ π : Perm (Fin N),
      sgnW π * if ∀ v, ∃ j, (Fin.cons 1 σ : Fin (k + 1) → Perm (Fin N)) j v = π v then 1 else 0 := by
  refine Eq.trans ?_ (fl_det_indicator fun v w => ∃ j, (Fin.cons 1 σ : Fin (k + 1) → Perm (Fin N)) j v = w)
  congr 1
  ext v w
  rw [fl_layerMatrix_one_apply h, of_apply]

/-! ## Right multiplication and the reduction to `π_1 = id` -/

/-- The summand of `S_k(N)` weighted by `g`. -/
noncomputable def layerWeight (g : Perm (Fin N) → (Fin (k + 1) → Perm (Fin N)) → ℤ) (π : Perm (Fin N))
    (ρ : Fin (k + 1) → Perm (Fin N)) : ℤ :=
  if LayerRowCond π ρ then sgnW π * (∏ j, sgnW (ρ j)) * g π ρ else 0

/-- The row condition is invariant under right multiplication of all permutations by `τ`. -/
lemma fl_layerRowCond_mul (π τ : Perm (Fin N)) (ρ : Fin m → Perm (Fin N)) :
    LayerRowCond (π * τ) (fun j => ρ j * τ) ↔ LayerRowCond π ρ := by
  simp only [LayerRowCond, Perm.mul_apply]
  constructor
  · rintro ⟨h1, h2⟩
    refine ⟨fun v => ?_, fun v => ?_⟩
    · simpa using h1 (τ⁻¹ v)
    · simpa using h2 (τ⁻¹ v)
  · rintro ⟨h1, h2⟩
    exact ⟨fun v => h1 (τ v), fun v => h2 (τ v)⟩

/-- Right multiplication by `τ` multiplies the weight by `sgn(τ)^(k+2) = 1` (`k` even). -/
lemma fl_sgnW_mul_pow (hk : Even k) (π τ : Perm (Fin N)) (ρ : Fin (k + 1) → Perm (Fin N)) :
    sgnW (π * τ) * ∏ j, sgnW (ρ j * τ) = sgnW π * ∏ j, sgnW (ρ j) := by
  have ht : sgnW τ ^ (k + 2) = 1 := by
    rcases Int.units_eq_one_or (Perm.sign τ) with h | h <;>
      simp [sgnW, h, (hk.add even_two).neg_one_pow]
  simp only [sgnW, Perm.sign_mul, Units.val_mul, prod_mul_distrib, prod_const, card_univ,
    Fintype.card_fin] at ht ⊢
  calc _ = (↑(Perm.sign π) : ℤ) * (∏ j, (↑(Perm.sign (ρ j)) : ℤ)) * (↑(Perm.sign τ) : ℤ) ^ (k + 2) := by
        ring
    _ = _ := by rw [ht, mul_one]

/-- The weighted summand is invariant under right multiplication when the weight `g` is. -/
lemma fl_layerWeight_mul (hk : Even k) (g : Perm (Fin N) → (Fin (k + 1) → Perm (Fin N)) → ℤ)
    (hg : ∀ π ρ τ, g (π * τ) (fun j => ρ j * τ) = g π ρ) (π τ : Perm (Fin N))
    (ρ : Fin (k + 1) → Perm (Fin N)) :
    layerWeight g (π * τ) (fun j => ρ j * τ) = layerWeight g π ρ := by
  unfold layerWeight
  rw [if_congr (fl_layerRowCond_mul π τ ρ) rfl rfl, hg, fl_sgnW_mul_pow hk]

/-- Normalising `π_1 = id`: for a weight invariant under right multiplication, the weighted sum over all tuples is
`N!` times the sum over the tuples with `π_1 = id`. -/
lemma fl_reduce (hk : Even k) (g : Perm (Fin N) → (Fin (k + 1) → Perm (Fin N)) → ℤ)
    (hg : ∀ π ρ τ, g (π * τ) (fun j => ρ j * τ) = g π ρ) :
    ∑ π : Perm (Fin N), ∑ ρ : Fin (k + 1) → Perm (Fin N), layerWeight g π ρ =
      (N ! : ℤ) * ∑ σ : Fin k → Perm (Fin N), ∑ π : Perm (Fin N), layerWeight g π (Fin.cons 1 σ) := by
  rw [sum_comm, ← (Fin.consEquiv fun _ => Perm (Fin N)).sum_comp, Fintype.sum_prod_type]
  have key : ∀ τ : Perm (Fin N), ∑ σ : Fin k → Perm (Fin N), ∑ π : Perm (Fin N),
      layerWeight g π (Fin.consEquiv (fun _ => Perm (Fin N)) (τ, σ)) =
        ∑ σ : Fin k → Perm (Fin N), ∑ π : Perm (Fin N), layerWeight g π (Fin.cons 1 σ) := by
    intro τ
    rw [← (Equiv.piCongrRight fun _ => Equiv.mulRight τ).sum_comp]
    refine sum_congr rfl fun σ _ => ?_
    rw [← Equiv.sum_comp (Equiv.mulRight τ)]
    refine sum_congr rfl fun π _ => ?_
    have hc : Fin.consEquiv (fun _ => Perm (Fin N))
        (τ, (Equiv.piCongrRight fun _ => Equiv.mulRight τ) σ) =
        fun j => (Fin.cons 1 σ : Fin (k + 1) → Perm (Fin N)) j * τ := by
      funext j
      refine Fin.cases ?_ (fun i => ?_) j <;> simp [Fin.consEquiv]
    rw [hc, coe_mulRight, fl_layerWeight_mul hk g hg]
  simp only [key, sum_const, card_univ, Fintype.card_perm, Fintype.card_fin, nsmul_eq_mul]

/-! ## Lemma 7.2 (1) -/

/-- The part of `S_k(N)` with `π_1 = id` and `(π_2, ..., π_{k+1}) = σ`. -/
lemma fl_slice_one (hk : Even k) (σ : Fin k → Perm (Fin N)) :
    ∑ π : Perm (Fin N), layerWeight (fun _ _ => 1) π (Fin.cons 1 σ) =
      if IsFullLayerTuple σ then
        (∏ i, (-1 : ℤ) ^ (σ i).cycleType.card) * (layerMatrix (1 : ℤ) σ).det else 0 := by
  split_ifs with h
  · rw [fl_cycleSign hk h, fl_det_layer h, mul_sum]
    refine sum_congr rfl fun π _ => ?_
    unfold layerWeight
    by_cases hc : ∀ v, ∃ j, (Fin.cons 1 σ : Fin (k + 1) → Perm (Fin N)) j v = π v
    · rw [ite_eq_left ⟨(fl_cons_rowInj_iff σ).2 h, hc⟩, ite_eq_left hc, fl_prod_sgn_cons]
      ring
    · rw [ite_eq_right fun h' => hc h'.2, ite_eq_right hc]
      ring
  · refine sum_eq_zero fun π _ => ?_
    rw [layerWeight, ite_eq_right]
    exact fun h' => h ((fl_cons_rowInj_iff σ).1 h'.1)

/-- `S_k(N)` as the sum of the summands with weight `1`. -/
lemma fl_symmetricLayerSum_eq : symmetricLayerSum k N =
    ∑ π : Perm (Fin N), ∑ ρ : Fin (k + 1) → Perm (Fin N), layerWeight (fun _ _ => 1) π ρ := by
  simp [symmetricLayerSum, layerWeight]

/-- **Lemma 7.2 (1).** For even `k`, `N! A_k(N, 1) = S_k(N)`. -/
theorem fullLayer_eval_one (hk : Even k) (N : ℕ) :
    (N ! : ℤ) * (fullLayerPoly k N).eval 1 = symmetricLayerSum k N := by
  rw [fl_symmetricLayerSum_eq, fl_reduce hk _ (fun _ _ _ => rfl), fullLayerPoly_eval]
  simp only [fl_slice_one hk, sum_ite, sum_const_zero, add_zero]

/-! ## Lemma 7.2 (2) -/

/-- Evaluating the entries of `X I + Σ P_{σ_i}` at `a`. -/
lemma fl_eval_layerMatrix_apply (a : ℤ) (σ : Fin k → Perm (Fin N)) (v w : Fin N) :
    (layerMatrix (X : ℤ[X]) σ v w).eval a = layerMatrix a σ v w := by
  simp only [fl_layerMatrix_apply, eval_add, eval_finsetSum, apply_ite (eval a), eval_X, eval_zero, eval_one]

/-- The derivative of the entries of `X I + Σ P_{σ_i}` is the identity matrix. -/
lemma fl_derivative_layerMatrix_apply (σ : Fin k → Perm (Fin N)) (v w : Fin N) :
    derivative (layerMatrix (X : ℤ[X]) σ v w) = if v = w then 1 else 0 := by
  simp only [fl_layerMatrix_apply, derivative_add, derivative_sum, apply_ite derivative, derivative_X,
    derivative_zero, derivative_one, ite_self, sum_const_zero, add_zero]

/-- The derivative of `det(a I + Σ P_{σ_i})` at `a = 1`: the signed count of the `π` with
`π v ∈ {v, σ_1 v, ..., σ_k v}` for all `v`, each weighted by its number of fixed points. -/
lemma fl_derivative_det_layer {σ : Fin k → Perm (Fin N)} (h : IsFullLayerTuple σ) :
    (derivative (layerMatrix (X : ℤ[X]) σ).det).eval 1 = ∑ π : Perm (Fin N), sgnW π *
      ((if ∀ v, ∃ j, (Fin.cons 1 σ : Fin (k + 1) → Perm (Fin N)) j v = π v then 1 else 0) *
        ∑ v, if π v = v then 1 else 0) := by
  rw [← det_transpose, det_apply', derivative_sum, eval_finsetSum]
  refine sum_congr rfl fun π _ => ?_
  rw [derivative_intCast_mul, eval_mul, eval_intCast, derivative_prod_finset, eval_finsetSum]
  simp only [transpose_apply, sgnW, Int.cast_id]
  congr 1
  have hI : ∀ v, layerMatrix (1 : ℤ) σ v (π v) =
      if ∃ j, (Fin.cons 1 σ : Fin (k + 1) → Perm (Fin N)) j v = π v then 1 else 0 :=
    fun v => fl_layerMatrix_one_apply h v (π v)
  have hterm : ∀ u, ((∏ v ∈ univ.erase u, layerMatrix (X : ℤ[X]) σ v (π v)) *
      derivative (layerMatrix (X : ℤ[X]) σ u (π u))).eval 1 =
        (∏ v, layerMatrix (1 : ℤ) σ v (π v)) * if π u = u then 1 else 0 := by
    intro u
    rw [eval_mul, eval_prod, fl_derivative_layerMatrix_apply]
    simp only [fl_eval_layerMatrix_apply]
    by_cases hu : π u = u
    · rw [ite_eq_left hu.symm, ite_eq_left hu, ← mul_prod_erase univ _ (mem_univ u), hI u,
        ite_eq_left ⟨0, by simp [hu]⟩]
      simp
    · rw [ite_eq_right (Ne.symm hu), ite_eq_right hu, eval_zero, mul_zero, mul_zero]
  rw [sum_congr rfl fun u _ => hterm u, ← mul_sum, prod_congr rfl fun v _ => hI v, Fintype.prod_boole]
  congr 1
  split_ifs <;> rfl

/-- The derivative of `A_k(N, a)` at `a = 1` as a sum over full layer tuples. -/
lemma fl_derivative_eval (k N : ℕ) :
    (derivative (fullLayerPoly k N)).eval 1 =
      ∑ σ ∈ univ.filter (fun σ : Fin k → Perm (Fin N) => IsFullLayerTuple σ),
        (∏ i, (-1 : ℤ) ^ (σ i).cycleType.card) * (derivative (layerMatrix (X : ℤ[X]) σ).det).eval 1 := by
  unfold fullLayerPoly
  rw [derivative_sum, eval_finsetSum]
  refine sum_congr rfl fun σ _ => ?_
  rw [derivative_C_mul, eval_mul, eval_C]

/-- The number of rows `v` with `π v = ρ_i v`. -/
def layerRowMatches (i : Fin (k + 1)) (π : Perm (Fin N)) (ρ : Fin (k + 1) → Perm (Fin N)) : ℤ :=
  ∑ v, if π v = ρ i v then 1 else 0

lemma fl_layerRowMatches_mul (i : Fin (k + 1)) (π : Perm (Fin N)) (ρ : Fin (k + 1) → Perm (Fin N))
    (τ : Perm (Fin N)) : layerRowMatches i (π * τ) (fun j => ρ j * τ) = layerRowMatches i π ρ := by
  unfold layerRowMatches
  simp only [Perm.mul_apply]
  exact Equiv.sum_comp τ (fun v => if π v = ρ i v then (1 : ℤ) else 0)

/-- The part of `Σ weight · #{v : π_0 v = π_1 v}` with `π_1 = id` and `(π_2, ..., π_{k+1}) = σ`. -/
lemma fl_slice_derivative (hk : Even k) (σ : Fin k → Perm (Fin N)) :
    ∑ π : Perm (Fin N), layerWeight (layerRowMatches 0) π (Fin.cons 1 σ) =
      if IsFullLayerTuple σ then (∏ i, (-1 : ℤ) ^ (σ i).cycleType.card) *
        (derivative (layerMatrix (X : ℤ[X]) σ).det).eval 1 else 0 := by
  split_ifs with h
  · rw [fl_cycleSign hk h, fl_derivative_det_layer h, mul_sum]
    refine sum_congr rfl fun π _ => ?_
    unfold layerWeight layerRowMatches
    simp only [Fin.cons_zero, Perm.one_apply]
    by_cases hc : ∀ v, ∃ j, (Fin.cons 1 σ : Fin (k + 1) → Perm (Fin N)) j v = π v
    · rw [ite_eq_left ⟨(fl_cons_rowInj_iff σ).2 h, hc⟩, ite_eq_left hc, fl_prod_sgn_cons]
      ring
    · rw [ite_eq_right fun h' => hc h'.2, ite_eq_right hc]
      ring
  · refine sum_eq_zero fun π _ => ?_
    rw [layerWeight, ite_eq_right]
    exact fun h' => h ((fl_cons_rowInj_iff σ).1 h'.1)

/-- The row condition is invariant under reordering the tuple `ρ`. -/
lemma fl_layerRowCond_comp (π : Perm (Fin N)) (ρ : Fin m → Perm (Fin N)) (e : Fin m ≃ Fin m) :
    LayerRowCond π (fun j => ρ (e j)) ↔ LayerRowCond π ρ := by
  unfold LayerRowCond
  constructor
  · rintro ⟨h1, h2⟩
    refine ⟨fun v => ?_, fun v => ?_⟩
    · have : (fun j => ρ j v) = (fun j => ρ (e j) v) ∘ e.symm := by funext j; simp
      rw [this]
      exact (h1 v).comp e.symm.injective
    · obtain ⟨j, hj⟩ := h2 v
      exact ⟨e j, hj⟩
  · rintro ⟨h1, h2⟩
    refine ⟨fun v => (h1 v).comp e.injective, fun v => ?_⟩
    obtain ⟨j, hj⟩ := h2 v
    exact ⟨e.symm j, by simpa using hj⟩

/-- Swapping `π_1` and `π_{i+1}`: all indices contribute equally. -/
lemma fl_layerRowMatches_symm (i : Fin (k + 1)) :
    ∑ π : Perm (Fin N), ∑ ρ : Fin (k + 1) → Perm (Fin N), layerWeight (layerRowMatches i) π ρ =
      ∑ π : Perm (Fin N), ∑ ρ : Fin (k + 1) → Perm (Fin N), layerWeight (layerRowMatches 0) π ρ := by
  refine sum_congr rfl fun π _ => ?_
  refine Fintype.sum_equiv ((Equiv.swap 0 i).arrowCongr (Equiv.refl _)) _ _ fun ρ => ?_
  change _ = layerWeight (layerRowMatches 0) π (fun j => ρ (Equiv.swap 0 i j))
  unfold layerWeight
  rw [if_congr (fl_layerRowCond_comp π ρ (Equiv.swap 0 i)).symm rfl rfl]
  have hp : ∏ j, sgnW (ρ (Equiv.swap 0 i j)) = ∏ j, sgnW (ρ j) :=
    Equiv.prod_comp (Equiv.swap 0 i) (fun j => sgnW (ρ j))
  have hr : layerRowMatches 0 π (fun j => ρ (Equiv.swap 0 i j)) = layerRowMatches i π ρ := by
    simp only [layerRowMatches, Equiv.swap_apply_left]
  rw [hp, hr]

/-- In every row exactly one index `i` has `π_0 v = π_i v`. -/
lemma fl_sum_layerRowMatches (π : Perm (Fin N)) (ρ : Fin (k + 1) → Perm (Fin N)) :
    ∑ i, layerWeight (layerRowMatches i) π ρ = (N : ℤ) * layerWeight (fun _ _ => 1) π ρ := by
  unfold layerWeight
  split_ifs with hc
  · rw [← mul_sum]
    have hr : ∑ i, layerRowMatches i π ρ = N := by
      unfold layerRowMatches
      rw [sum_comm]
      have : ∀ v : Fin N, (∑ i, if π v = ρ i v then (1 : ℤ) else 0) = 1 := by
        intro v
        have hs := fl_sum_boole_inj (hc.1 v) (π v)
        beta_reduce at hs
        simp only [eq_comm (a := π v)]
        rw [hs, ite_eq_left (hc.2 v)]
      simp [this]
    rw [hr]
    ring
  · simp

/-- **Lemma 7.2 (2).** For even `k`, `(k + 1) ∂_a A_k(N, a)|_{a=1} = N A_k(N, 1)`. -/
theorem fullLayer_derivative (hk : Even k) (N : ℕ) :
    ((k : ℤ) + 1) * (derivative (fullLayerPoly k N)).eval 1 = (N : ℤ) * (fullLayerPoly k N).eval 1 := by
  have h1 := fullLayer_eval_one hk N
  have h2 : (N ! : ℤ) * (derivative (fullLayerPoly k N)).eval 1 =
      ∑ π : Perm (Fin N), ∑ ρ : Fin (k + 1) → Perm (Fin N), layerWeight (layerRowMatches 0) π ρ := by
    rw [fl_reduce hk _ (fun π ρ τ => fl_layerRowMatches_mul 0 π ρ τ), fl_derivative_eval]
    simp only [fl_slice_derivative hk, sum_ite, sum_const_zero, add_zero]
  have h3 : ((k : ℤ) + 1) *
      ∑ π : Perm (Fin N), ∑ ρ : Fin (k + 1) → Perm (Fin N), layerWeight (layerRowMatches 0) π ρ =
        (N : ℤ) * symmetricLayerSum k N := by
    have hc : ((k : ℤ) + 1) = ∑ _i : Fin (k + 1), (1 : ℤ) := by simp
    rw [hc, sum_mul]
    simp only [one_mul]
    calc ∑ _i : Fin (k + 1), ∑ π : Perm (Fin N), ∑ ρ : Fin (k + 1) → Perm (Fin N),
          layerWeight (layerRowMatches 0) π ρ
        = ∑ i : Fin (k + 1), ∑ π : Perm (Fin N), ∑ ρ : Fin (k + 1) → Perm (Fin N),
          layerWeight (layerRowMatches i) π ρ := sum_congr rfl fun i _ => (fl_layerRowMatches_symm i).symm
      _ = ∑ π : Perm (Fin N), ∑ ρ : Fin (k + 1) → Perm (Fin N), ∑ i : Fin (k + 1),
          layerWeight (layerRowMatches i) π ρ := by
          rw [sum_comm]
          exact sum_congr rfl fun π _ => sum_comm
      _ = _ := by simp only [fl_sum_layerRowMatches, ← mul_sum, fl_symmetricLayerSum_eq]
  have hne : (N ! : ℤ) ≠ 0 := Nat.cast_ne_zero.2 (Nat.factorial_ne_zero N)
  apply mul_left_cancel₀ hne
  calc (N ! : ℤ) * (((k : ℤ) + 1) * (derivative (fullLayerPoly k N)).eval 1)
      = ((k : ℤ) + 1) * ((N ! : ℤ) * (derivative (fullLayerPoly k N)).eval 1) := by ring
    _ = (N : ℤ) * ((N ! : ℤ) * (fullLayerPoly k N).eval 1) := by rw [h2, h3, h1]
    _ = _ := by ring

/-! ## Lemma 7.2 (3) -/

section Latin

open PermanentFormula DeterminantFormula

/-- The signed count of the derangements of `Fin N` is `det(J - I) = (-1)^N (1 - N)`. -/
lemma fl_signed_derangements (N : ℕ) :
    ∑ π : Perm (Fin N), sgnW π * (if ∀ v, π v ≠ v then 1 else 0) = (-1) ^ N * (1 - (N : ℤ)) := by
  have hM : (Matrix.of fun v w : Fin N => if w ≠ v then (1 : ℤ) else 0) =
      -(1 + replicateCol Unit (fun _ : Fin N => (-1 : ℤ)) * replicateRow Unit (fun _ : Fin N => (1 : ℤ))) := by
    ext v w
    simp only [of_apply, Matrix.neg_apply, Matrix.add_apply, Matrix.one_apply, Matrix.mul_apply, replicateCol_apply,
      replicateRow_apply, Finset.univ_unique, sum_singleton, mul_one]
    by_cases h : v = w
    · subst h; simp
    · simp [h, Ne.symm h]
  have h := fl_det_indicator (N := N) (fun v w => w ≠ v)
  rw [hM, det_neg, det_one_add_replicateCol_mul_replicateRow] at h
  rw [← h]
  simp [dotProduct, Fintype.card_fin]
  ring

/-- Shifting by `μ`: the signed count of the `π` with `π v ≠ μ v` for all `v`. -/
lemma fl_signed_avoid (μ : Perm (Fin N)) :
    ∑ π : Perm (Fin N), sgnW π * (if ∀ v, π v ≠ μ v then 1 else 0) =
      sgnW μ * ∑ π : Perm (Fin N), sgnW π * (if ∀ v, π v ≠ v then 1 else 0) := by
  rw [← Equiv.sum_comp (Equiv.mulRight μ), mul_sum]
  refine sum_congr rfl fun π _ => ?_
  have hc : (∀ v, (π * μ) v ≠ μ v) ↔ ∀ v, π v ≠ v := by
    simp only [Perm.mul_apply]
    constructor
    · intro h w
      simpa using h (μ.symm w)
    · intro h v
      exact h (μ v)
  rw [coe_mulRight, if_congr hc rfl rfl]
  simp only [sgnW, Perm.sign_mul, Units.val_mul]
  ring

/-- The tuples of a covering family have injective rows. -/
lemma fl_covers_rowInj {n : ℕ} {f : Fin n → Perm (Fin n)} (hf : Covers f) (v : Fin n) :
    Function.Injective fun j => f j v :=
  Finite.injective_iff_surjective.2 fun i => hf i v

/-- If `(μ, ρ_1, ..., ρ_{k+1})` covers all cells, the values of `ρ` in row `v` are all values except `μ v`. -/
lemma fl_cons_missing {μ : Perm (Fin (k + 2))} {ρ : Fin (k + 1) → Perm (Fin (k + 2))}
    (h : Covers (Fin.cons μ ρ : Fin (k + 2) → Perm (Fin (k + 2)))) (v w : Fin (k + 2)) :
    (∃ j, ρ j v = w) ↔ w ≠ μ v := by
  constructor
  · rintro ⟨j, hj⟩ hw
    have := fl_covers_rowInj h v (a₁ := j.succ) (a₂ := 0) (by simp [hj, hw])
    exact Fin.succ_ne_zero j this
  · intro hw
    obtain ⟨j, hj⟩ := h w v
    induction j using Fin.cases with
    | zero => exact absurd hj.symm (by simpa using hw)
    | succ j => exact ⟨j, by simpa using hj⟩

/-- The completion `μ` of a `(k+1) × (k+2)` Latin rectangle is unique. -/
lemma fl_completion_unique {μ μ' : Perm (Fin (k + 2))} {ρ : Fin (k + 1) → Perm (Fin (k + 2))}
    (h : Covers (Fin.cons μ ρ : Fin (k + 2) → Perm (Fin (k + 2))))
    (h' : Covers (Fin.cons μ' ρ : Fin (k + 2) → Perm (Fin (k + 2)))) : μ' = μ := by
  refine Equiv.ext fun v => ?_
  by_contra hne
  exact (fl_cons_missing h' v (μ' v)).1 ((fl_cons_missing h v (μ' v)).2 hne) rfl

/-- A `(k+1) × (k+2)` Latin rectangle has a completion: the missing value of each row defines a permutation. -/
lemma fl_exists_completion {ρ : Fin (k + 1) → Perm (Fin (k + 2))}
    (hinj : ∀ v, Function.Injective fun j => ρ j v) :
    ∃ μ : Perm (Fin (k + 2)), Covers (Fin.cons μ ρ : Fin (k + 2) → Perm (Fin (k + 2))) := by
  have hcard : ∀ v, (univ \ univ.image fun j => ρ j v).card = 1 := by
    intro v
    rw [card_sdiff_of_subset (subset_univ _), card_image_of_injective _ (hinj v)]
    simp
  choose f hf using fun v => card_eq_one.1 (hcard v)
  have hmem : ∀ v w, (∀ j, ρ j v ≠ w) ↔ w = f v := by
    intro v w
    rw [← mem_singleton, ← hf v]
    simp
  have finj : Function.Injective f := by
    intro v v' hvv'
    by_contra hne
    have hle := card_le_card_of_injOn (fun j => (ρ j).symm (f v)) (s := univ)
      (t := (univ.erase v).erase v') ?_ ?_
    · rw [card_erase_of_mem (by simp [Ne.symm hne]), card_erase_of_mem (mem_univ v)] at hle
      simp at hle
    · intro j _
      simp only [mem_coe, mem_erase, mem_univ, and_true, ne_eq]
      constructor <;> intro h
      all_goals
        have h1 := congrArg (ρ j) h
        rw [Equiv.apply_symm_apply] at h1
        first
        | exact (hmem v (f v)).2 rfl j h1.symm
        | exact (hmem v' (f v')).2 rfl j (h1.symm.trans hvv')
    · intro j _ j' _ h
      apply hinj ((ρ j).symm (f v))
      simp only at h ⊢
      rw [Equiv.apply_symm_apply, h, Equiv.apply_symm_apply]
  refine ⟨Equiv.ofBijective f (Finite.injective_iff_bijective.1 finj), fun w v => ?_⟩
  by_cases hw : w = f v
  · exact ⟨0, by simp [hw]⟩
  · have : ¬ ∀ j, ρ j v ≠ w := fun h => hw ((hmem v w).1 h)
    simp only [ne_eq, not_forall, not_not] at this
    obtain ⟨j, hj⟩ := this
    exact ⟨j.succ, by simpa using hj⟩

/-- For `N = k + 2` and fixed `(π_1, ..., π_{k+1}) = ρ`, the sum over `π_0` is `det(J - P_μ) = -(k + 1) sgn μ`,
`μ` the completion of `ρ` to a Latin square. -/
lemma fl_inner_latin (hk : Even k) (ρ : Fin (k + 1) → Perm (Fin (k + 2))) :
    ∑ π : Perm (Fin (k + 2)), (if LayerRowCond π ρ then sgnW π else 0) =
      -((k : ℤ) + 1) * ∑ μ : Perm (Fin (k + 2)),
        if Covers (Fin.cons μ ρ : Fin (k + 2) → Perm (Fin (k + 2))) then sgnW μ else 0 := by
  by_cases hinj : ∀ v, Function.Injective fun j => ρ j v
  · obtain ⟨μ, hμ⟩ := fl_exists_completion hinj
    rw [sum_eq_single μ (fun μ' _ hne => ite_eq_right fun h => hne (fl_completion_unique hμ h)) (by simp),
      ite_eq_left hμ]
    have hc : ∀ π : Perm (Fin (k + 2)), LayerRowCond π ρ ↔ ∀ v, π v ≠ μ v := by
      intro π
      simp only [LayerRowCond, hinj, implies_true, true_and]
      exact forall_congr' fun v => fl_cons_missing hμ v (π v)
    have h1 : ∑ π : Perm (Fin (k + 2)), (if LayerRowCond π ρ then sgnW π else 0) =
        ∑ π : Perm (Fin (k + 2)), sgnW π * (if ∀ v, π v ≠ μ v then 1 else 0) := by
      refine sum_congr rfl fun π _ => ?_
      rw [if_congr (hc π) rfl rfl]
      split_ifs <;> simp
    rw [h1, fl_signed_avoid, fl_signed_derangements, (hk.add even_two).neg_one_pow]
    push_cast
    ring
  · have hl : ∀ π : Perm (Fin (k + 2)), ¬ LayerRowCond π ρ := fun π h => hinj h.1
    have hr : ∀ μ : Perm (Fin (k + 2)), ¬ Covers (Fin.cons μ ρ : Fin (k + 2) → Perm (Fin (k + 2))) := by
      intro μ h
      refine hinj fun v j j' hjj' => Fin.succ_injective _ (fl_covers_rowInj h v ?_)
      simpa using hjj'
    simp [hl, hr]

/-- `D_n` as a signed sum over the covering tuples. -/
lemma fl_signedLatinCount_eq (n : ℕ) :
    signedLatinCount n = ∑ f : Fin n → Perm (Fin n), if Covers f then ∏ j, sgnW (f j) else 0 := by
  classical
  unfold signedLatinCount
  rw [Fintype.sum_equiv (latinEquiv n) _ (fun f => ∏ j, sgnW (f.1 j)) fun L => by
    simp only [sgnW, symbolRowPerm, Perm.sign_symm]; rfl]
  rw [← sum_filter]
  refine (sum_subtype (univ.filter Covers) (fun f => ?_) (fun f => ∏ j, sgnW (f j))).symm
  simp

/-- **Lemma 7.2 (3).** For even `k`, `A_k(k + 2, 1) (k + 2)! = -(k + 1) D_{k+2}`. -/
theorem fullLayer_latin (hk : Even k) :
    (fullLayerPoly k (k + 2)).eval 1 * ((k + 2)! : ℤ) = -((k : ℤ) + 1) * signedLatinCount (k + 2) := by
  rw [mul_comm, fullLayer_eval_one hk, fl_signedLatinCount_eq,
    ← (Fin.consEquiv fun _ : Fin (k + 2) => Perm (Fin (k + 2))).sum_comp, Fintype.sum_prod_type, sum_comm,
    mul_sum]
  unfold symmetricLayerSum
  rw [sum_comm]
  refine sum_congr rfl fun ρ _ => ?_
  have hp : ∀ μ, ∏ j, sgnW (Fin.consEquiv (fun _ : Fin (k + 2) => Perm (Fin (k + 2))) (μ, ρ) j) =
      sgnW μ * ∏ j, sgnW (ρ j) := by
    intro μ
    rw [Fin.prod_univ_succ]
    rfl
  simp only [hp]
  calc ∑ π : Perm (Fin (k + 2)), (if LayerRowCond π ρ then sgnW π * ∏ j, sgnW (ρ j) else 0)
      = (∑ π : Perm (Fin (k + 2)), if LayerRowCond π ρ then sgnW π else 0) * ∏ j, sgnW (ρ j) := by
        rw [sum_mul]
        exact sum_congr rfl fun π _ => by split_ifs <;> simp
    _ = _ := by
        rw [fl_inner_latin hk ρ, mul_assoc, sum_mul]
        congr 1
        refine sum_congr rfl fun μ _ => ?_
        have hc : Fin.consEquiv (fun _ : Fin (k + 2) => Perm (Fin (k + 2))) (μ, ρ) = Fin.cons μ ρ := rfl
        rw [hc]
        split_ifs <;> ring

end Latin

end AlonTarsiOrders

