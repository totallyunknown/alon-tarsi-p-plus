/-
Copyright (c) 2026 Nils Juenemann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Nils Juenemann
-/
import Mathlib
import AlonTarsiOrders.CircuitDet
import AlonTarsiOrders.BEST

/-!
# Ladder values as sums of determinants (Lemma 5.1)

This file proves Lemma 5.1 of the paper "The Alon-Tarsi conjecture at orders 26, 94 and 118": for
`0 ≤ k ≤ n - 2`,
`g_n(-k) = (-1)^k ((n-2)!)^n / (n^2 k! (n-2-k)!) · S_n^(k)` with
`S_n^(k) = ∑_{(σ_1, ..., σ_k)} ∏_i (-1)^c(σ_i) ∏_v λ(d_v) det(n I - L_F)`,
the sum over the `k`-tuples of pairwise arc-disjoint partial derangements of `Fin n`. Here
`F = σ_1 ∪ ... ∪ σ_k` is the union of their arc sets, `d_v` the number of `i` moving `v` (the out-degree and the
in-degree of `v` in `F`), `L_F` the out-degree Laplacian of `F`, `c(σ)` the number of non-trivial cycles and
`λ(d) = ∏_{i=1}^d 1/(n-1-i)`.

A partial derangement is represented by a permutation `σ` of `Fin n` (its non-trivial cycles), with arc set
`{(v, σ v) : σ v ≠ v}` (`derangementArcs σ` as arcs of `K_n^*`, `tupleArcSet` for the union as a set of pairs).

## Proof

* `derivative_circuitPolyStar_eval_neg_eq`: `-k` is a simple root of `t (t + 1) ... (t + n - 2)`, so
  `j_n'(-k) = g_n(-k) (-1)^k k! (n-2-k)!`.
* `derivative_circuitPolyStar_eval_neg_eq_sum` (in `CircuitDet`) writes `j_n'(-k)` as the signed sum of
  `ec(K_n^* - F)` over the tuples; `eulerCircuitCount_compl_eq` identifies `ec(K_n^* - F)` with the number of
  Eulerian circuits of `complementGraph F` of `BEST`, and `numEulerianCircuits_complement_fin` (BEST theorem with
  Lemma 5.2) gives `ec(K_n^* - F) n^2 = det(n I - L_F) ∏_v (n-2-d_v)!`.
* Finally `∏_v (n-2-d_v)! = ((n-2)!)^n ∏_v λ(d_v)`.

## Main results

* `ladderPoly_eval_neg_mul_eq_sum`: the integer form
  `n^2 (-1)^k k! (n-2-k)! g_n(-k) = ∑_σ ∏_i (-1)^c(σ_i) det(n I - L_F) ∏_v (n-2-d_v)!`.
* `ladderPoly_eval_neg_eq`: Lemma 5.1 over `ℚ`.
* `ladderPoly_eval_neg_two`: the case `k = 2` as a sum over pairs `(σ, τ)` of arc-disjoint partial derangements.
-/

namespace AlonTarsiOrders

open Finset Polynomial Equiv Matrix
open scoped Nat

/-! ### The simple root `-k` -/

/-- The derivative of `t (t + 1) ... (t + n - 2)` at the simple root `-k`, `0 ≤ k ≤ n - 2`, as a factorisation
`(t)_{n-1} = (t + k) Q` with `Q(-k) = (-1)^k k! (n-2-k)!`. -/
theorem ascPochhammer_eq_mul_of_lt {n k : ℕ} (hk : k + 2 ≤ n) :
    ∃ Q : ℤ[X], ascPochhammer ℤ (n - 1) = (X + C (k : ℤ)) * Q ∧
      Q.eval (-(k : ℤ)) = (-1) ^ k * k ! * (n - 2 - k)! := by
  have h1 := ascPochhammer_mul ℤ k (n - 1 - k)
  rw [show k + (n - 1 - k) = n - 1 by omega, show n - 1 - k = (n - 2 - k) + 1 by omega,
    ascPochhammer_succ_left, mul_comp, X_comp, comp_assoc] at h1
  refine ⟨ascPochhammer ℤ k * (ascPochhammer ℤ (n - 2 - k)).comp ((X + 1).comp (X + (k : ℤ[X]))), ?_, ?_⟩
  · rw [← h1]
    simp only [map_natCast]
    ring
  · simp only [eval_mul, eval_comp, eval_add, eval_X, eval_one, eval_natCast]
    rw [ascPochhammer_eval_neg_self, show -(k : ℤ) + k + 1 = 1 by ring, ascPochhammer_eval_one]

/-- **Simple root.** For `0 ≤ k ≤ n - 2`, `j_n'(-k) = g_n(-k) (-1)^k k! (n-2-k)!`, since
`j_n = t (t + 1) ... (t + n - 2) g_n` and `-k` is a simple root of the first factor. -/
theorem derivative_circuitPolyStar_eval_neg_eq {n k : ℕ} (hk : k + 2 ≤ n) :
    (derivative (circuitPolyStar n)).eval (-(k : ℤ)) =
      (ladderPoly n).eval (-(k : ℤ)) * ((-1) ^ k * k ! * (n - 2 - k)!) := by
  obtain ⟨Q, hQ, hQe⟩ := ascPochhammer_eq_mul_of_lt hk
  rw [circuitPolyStar_eq_mul_ladderPoly, hQ, mul_assoc, derivative_mul]
  simp only [derivative_add, derivative_X, derivative_C, add_zero, one_mul, eval_add, eval_mul, eval_X,
    eval_C, neg_add_cancel, zero_mul, add_zero, hQe]
  ring

/-! ### Tuples of pairwise arc-disjoint partial derangements -/

section Tuples

variable {n k : ℕ}

/-- A `k`-tuple `σ` of permutations of `Fin n` (partial derangements, given by their non-trivial cycles) is
pairwise arc-disjoint if no arc `(v, w)`, `v ≠ w`, is of the form `(v, σ_i v)` for two indices `i ≠ j`. -/
def IsArcDisjoint (σ : Fin k → Perm (Fin n)) : Prop :=
  ∀ i j, i ≠ j → ∀ v, σ i v ≠ v → σ i v ≠ σ j v

instance (σ : Fin k → Perm (Fin n)) : Decidable (IsArcDisjoint σ) := by
  unfold IsArcDisjoint; infer_instance

/-- The union `F` of the arc sets of the `σ_i`, as arcs of `K_n^*`. -/
def tupleArcs (σ : Fin k → Perm (Fin n)) : Finset (StarArc n) :=
  univ.filter fun e => ∃ i, σ i e.1.1 = e.1.2

/-- The union `F` of the arc sets `{(v, σ_i v) : σ_i v ≠ v}`, as a set of ordered pairs. -/
def tupleArcSet (σ : Fin k → Perm (Fin n)) : Finset (Fin n × Fin n) :=
  univ.filter fun e => e.1 ≠ e.2 ∧ ∃ i, σ i e.1 = e.2

/-- `d_v`: the number of indices `i` with `v` in the support of `σ_i`. -/
def tupleDeg (σ : Fin k → Perm (Fin n)) (v : Fin n) : ℕ :=
  #(univ.filter fun i => σ i v ≠ v)

theorem mem_tupleArcSet {σ : Fin k → Perm (Fin n)} {e : Fin n × Fin n} :
    e ∈ tupleArcSet σ ↔ e.1 ≠ e.2 ∧ ∃ i, σ i e.1 = e.2 := by
  simp [tupleArcSet]

theorem mem_tupleArcs {σ : Fin k → Perm (Fin n)} {e : StarArc n} :
    e ∈ tupleArcs σ ↔ ∃ i, σ i e.1.1 = e.1.2 := by
  simp [tupleArcs]

/-- A tuple partitions the arc set `F` iff it is pairwise arc-disjoint with union `F`. -/
theorem isArcPartition_iff {F : Finset (StarArc n)} {σ : Fin k → Perm (Fin n)} :
    IsArcPartition F σ ↔ IsArcDisjoint σ ∧ F = tupleArcs σ := by
  constructor
  · intro h
    have hle : ∀ e : StarArc n, #(univ.filter fun c => σ c e.1.1 = e.1.2) ≤ 1 := fun e => by
      rw [h e]; split_ifs <;> omega
    refine ⟨fun i j hij v hv heq => ?_, ?_⟩
    · have h1 : #(univ.filter fun c => σ c v = σ i v) ≤ 1 := hle ⟨(v, σ i v), Ne.symm hv⟩
      have h2 : ({i, j} : Finset (Fin k)) ⊆ univ.filter fun c => σ c v = σ i v := by
        intro c hc
        simp only [mem_insert, mem_singleton] at hc
        rcases hc with rfl | rfl <;> simp [heq]
      have := card_le_card h2
      rw [card_pair hij] at this
      omega
    · ext e
      rw [mem_tupleArcs]
      have he := h e
      constructor
      · intro hF
        simp only [hF, ↓reduceIte] at he
        obtain ⟨c, hc⟩ := card_pos.1 (by omega : 0 < #(univ.filter fun c => σ c e.1.1 = e.1.2))
        exact ⟨c, (mem_filter.1 hc).2⟩
      · rintro ⟨c, hc⟩
        by_contra hF
        simp only [hF, ↓reduceIte, card_eq_zero, filter_eq_empty_iff] at he
        exact he (mem_univ c) hc
  · rintro ⟨hd, rfl⟩ e
    split_ifs with he
    · obtain ⟨c, hc⟩ := mem_tupleArcs.1 he
      refine card_eq_one.2 ⟨c, ?_⟩
      ext j
      simp only [mem_filter, mem_univ, true_and, mem_singleton]
      constructor
      · intro hj
        by_contra hjc
        have hne : σ c e.1.1 ≠ e.1.1 := by rw [hc]; exact Ne.symm e.2
        exact hd c j (Ne.symm hjc) _ hne (by rw [hc, hj])
      · rintro rfl; exact hc
    · rw [card_eq_zero, filter_eq_empty_iff]
      intro c _ hc
      exact he (mem_tupleArcs.2 ⟨c, hc⟩)

/-- Reindexing: a sum over the arc sets `F` and the tuples partitioning `F` is a sum over the pairwise
arc-disjoint tuples. -/
theorem sum_arcPartitions_eq_sum {M : Type*} [AddCommMonoid M]
    (f : Finset (StarArc n) → (Fin k → Perm (Fin n)) → M) :
    ∑ F : Finset (StarArc n), ∑ σ ∈ arcPartitions F k, f F σ =
      ∑ σ ∈ univ.filter (fun σ : Fin k → Perm (Fin n) => IsArcDisjoint σ), f (tupleArcs σ) σ := by
  simp only [arcPartitions, sum_filter]
  rw [sum_comm]
  refine sum_congr rfl fun σ _ => ?_
  simp only [isArcPartition_iff]
  by_cases hσ : IsArcDisjoint σ
  · simp [hσ]
  · simp [hσ]

/-- The out-degree of `v` in `F` is `d_v`. -/
theorem card_out_tupleArcSet {σ : Fin k → Perm (Fin n)} (hσ : IsArcDisjoint σ) (v : Fin n) :
    #(univ.filter fun w => (v, w) ∈ tupleArcSet σ) = tupleDeg σ v := by
  symm
  refine card_bij (fun i _ => σ i v) (fun i hi => ?_) (fun i hi j hj h => ?_) (fun w hw => ?_)
  · simp only [mem_filter, mem_univ, true_and, mem_tupleArcSet] at hi ⊢
    exact ⟨Ne.symm hi, i, rfl⟩
  · simp only [mem_filter, mem_univ, true_and] at hi
    by_contra hij
    exact hσ i j hij v hi h
  · simp only [mem_filter, mem_univ, true_and, mem_tupleArcSet] at hw
    obtain ⟨hne, i, hi⟩ := hw
    exact ⟨i, by simp only [mem_filter, mem_univ, true_and]; rw [hi]; exact Ne.symm hne, hi⟩

/-- The in-degree of `v` in `F` is `d_v`. -/
theorem card_in_tupleArcSet {σ : Fin k → Perm (Fin n)} (hσ : IsArcDisjoint σ) (v : Fin n) :
    #(univ.filter fun u => (u, v) ∈ tupleArcSet σ) = tupleDeg σ v := by
  symm
  refine card_bij (fun i _ => (σ i).symm v) (fun i hi => ?_) (fun i hi j hj h => ?_) (fun u hu => ?_)
  · simp only [mem_filter, mem_univ, true_and, mem_tupleArcSet] at hi ⊢
    refine ⟨fun h => hi ?_, i, by simp⟩
    conv_lhs => rw [← h]
    simp
  · simp only [mem_filter, mem_univ, true_and] at hi
    by_contra hij
    have h1 : σ i ((σ i).symm v) = v := by simp
    have h2 : σ j ((σ i).symm v) = v := by rw [h]; simp
    have hne : σ i ((σ i).symm v) ≠ (σ i).symm v := by
      rw [h1]; intro h3; apply hi; conv_lhs => rw [h3]
      simp
    exact hσ i j hij _ hne (by rw [h1, h2])
  · simp only [mem_filter, mem_univ, true_and, mem_tupleArcSet] at hu
    obtain ⟨hne, i, hi⟩ := hu
    refine ⟨i, ?_, by rw [← hi]; simp⟩
    simp only [mem_filter, mem_univ, true_and]
    intro h
    apply hne
    apply (σ i).injective
    rw [hi, h]

/-- The union of pairwise arc-disjoint partial derangements is Eulerian. -/
theorem isEulerianArcSet_tupleArcSet {σ : Fin k → Perm (Fin n)} (hσ : IsArcDisjoint σ) :
    IsEulerianArcSet (tupleArcSet σ) := fun v => by
  rw [card_out_tupleArcSet hσ, card_in_tupleArcSet hσ]

/-- `d_v ≤ k`. -/
theorem tupleDeg_le (σ : Fin k → Perm (Fin n)) (v : Fin n) : tupleDeg σ v ≤ k :=
  (card_filter_le _ _).trans (by simp)

/-- The number of arcs of a partial derangement is the size of its support. -/
theorem card_derangementArcs (σ : Perm (Fin n)) : #(derangementArcs σ) = #σ.support := by
  refine card_bij (fun e _ => e.1.1) (fun e he => ?_) (fun e he e' he' h => ?_) (fun v hv => ?_)
  · rw [mem_derangementArcs] at he
    rw [Perm.mem_support, he]
    exact Ne.symm e.2
  · rw [mem_derangementArcs] at he he'
    apply Subtype.ext
    apply Prod.ext h
    rw [← he, ← he', h]
  · rw [Perm.mem_support] at hv
    exact ⟨⟨(v, σ v), Ne.symm hv⟩, by simp, rfl⟩

/-- `sgn(σ) (-1)^|σ| = (-1)^c(σ)`, with `|σ|` the number of arcs and `c(σ)` the number of non-trivial cycles. -/
theorem sign_mul_neg_one_pow_card_derangementArcs (σ : Perm (Fin n)) :
    (Perm.sign σ : ℤ) * (-1) ^ #(derangementArcs σ) = (-1) ^ σ.cycleType.card := by
  rw [card_derangementArcs, Perm.sign_of_cycleType, ← Perm.sum_cycleType]
  push_cast
  rw [← pow_add, show σ.cycleType.sum + σ.cycleType.card + σ.cycleType.sum =
    σ.cycleType.card + 2 * σ.cycleType.sum by ring, pow_add, pow_mul]
  simp

end Tuples

/-! ### Eulerian circuits of the complement -/

/-- **Bridge.** The number `ec(K_n^* - F)` of `CircuitDet` (transition systems with one closed trail of the
subdigraph of `K_n^*` with arc set `Fᶜ`) equals the number of Eulerian circuits of `complementGraph F'` of `BEST`,
where `F'` is the same arc set written as a set of ordered pairs. -/
theorem eulerCircuitCount_compl_eq {n : ℕ} {F : Finset (StarArc n)} {F' : Finset (Fin n × Fin n)}
    (hF : ∀ e : StarArc n, e ∈ F ↔ e.1 ∈ F') :
    eulerCircuitCount Fᶜ = (complementGraph F').numEulerianCircuits := by
  have hc : ∀ e : Fin n × Fin n, e ∈ completeArcs (Fin n) \ F' ↔ e.1 ≠ e.2 ∧ e ∉ F' := fun e => by
    simp [completeArcs]
  let ε : {e // e ∈ Fᶜ} ≃ {e : Fin n × Fin n // e ∈ completeArcs (Fin n) \ F'} :=
    { toFun := fun e => ⟨e.1.1, (hc _).2 ⟨e.1.2, fun h => (mem_compl.1 e.2) ((hF _).2 h)⟩⟩
      invFun := fun x => ⟨⟨x.1, ((hc _).1 x.2).1⟩, mem_compl.2 fun h => ((hc _).1 x.2).2 ((hF _).1 h)⟩
      left_inv := fun e => rfl
      right_inv := fun x => rfl }
  have h := Multidigraph.circuitPoly_congr (G := subStar n Fᶜ) (G' := complementGraph F')
    Function.injective_id ε (fun _ => rfl) (fun _ => rfl)
  apply Nat.cast_injective (R := ℤ)
  rw [Multidigraph.numEulerianCircuits_eq_coeff, h, ← Multidigraph.numEulerianCircuits_eq_coeff]
  rfl

/-! ### Lemma 5.1 -/

section Lemma51

variable {n k : ℕ}

/-- **Lemma 5.1, integer form.** For `0 ≤ k ≤ n - 2`,
`n^2 (-1)^k k! (n-2-k)! g_n(-k) = ∑_σ ∏_i (-1)^c(σ_i) det(n I - L_F) ∏_v (n-2-d_v)!`,
the sum over the `k`-tuples `σ` of pairwise arc-disjoint partial derangements of `Fin n`, with `F` the union of
their arc sets, `L_F` its out-degree Laplacian and `d_v` the number of `σ_i` moving `v`. -/
theorem ladderPoly_eval_neg_mul_eq_sum (hk : k + 2 ≤ n) :
    (n : ℤ) ^ 2 * ((-1) ^ k * k ! * (n - 2 - k)!) * (ladderPoly n).eval (-(k : ℤ)) =
      ∑ σ ∈ univ.filter (fun σ : Fin k → Perm (Fin n) => IsArcDisjoint σ),
        (∏ i, (-1 : ℤ) ^ (σ i).cycleType.card) *
          ((n : ℤ) • (1 : Matrix (Fin n) (Fin n) ℤ) - outLaplacian ℤ (arcSetHead (tupleArcSet σ))).det *
          ∏ v, ((n - 2 - tupleDeg σ v)! : ℤ) := by
  rw [mul_assoc, mul_comm _ ((ladderPoly n).eval _), ← derivative_circuitPolyStar_eval_neg_eq hk,
    derivative_circuitPolyStar_eval_neg_eq_sum,
    sum_arcPartitions_eq_sum (f := fun F σ => (∏ c, (Perm.sign (σ c) : ℤ) * (-1) ^ #(derangementArcs (σ c))) *
      (eulerCircuitCount Fᶜ : ℤ)), mul_sum]
  refine sum_congr rfl fun σ hσ => ?_
  have hσ' : IsArcDisjoint σ := (mem_filter.1 hσ).2
  rw [eulerCircuitCount_compl_eq (F' := tupleArcSet σ) (fun e => by
    rw [mem_tupleArcs, mem_tupleArcSet]; exact ⟨fun h => ⟨e.2, h⟩, fun h => h.2⟩)]
  have hB := numEulerianCircuits_complement_fin (R := ℤ) (by omega) (F := tupleArcSet σ)
    (fun e he => (mem_tupleArcSet.1 he).1) (isEulerianArcSet_tupleArcSet hσ')
    (fun v => by
      classical
      convert (tupleDeg_le σ v).trans (by omega : k ≤ n - 2) using 2
      convert card_out_tupleArcSet hσ' v)
  have hd : ∀ v, #(univ.filter fun w => (v, w) ∈ tupleArcSet σ) = tupleDeg σ v := card_out_tupleArcSet hσ'
  simp only [sign_mul_neg_one_pow_card_derangementArcs]
  rw [mul_comm ((n : ℤ) ^ 2), mul_assoc, hB]
  simp only [hd]
  ring

/-- `λ(d) = ∏_{i=1}^d 1/(n-1-i)`: `λ(0) = 1`, `λ(1) = 1/(n-2)`, `λ(2) = 1/((n-2)(n-3))`. -/
noncomputable def ladderLambda (n d : ℕ) : ℚ :=
  ∏ i ∈ Icc 1 d, 1 / ((n : ℚ) - 1 - i)

/-- `(n-2-d)! = (n-2)! λ(d)` for `d ≤ n - 2`. -/
theorem factorial_eq_mul_ladderLambda {d : ℕ} (hd : d + 2 ≤ n) :
    ((n - 2 - d)! : ℚ) = (n - 2)! * ladderLambda n d := by
  induction d with
  | zero => simp [ladderLambda]
  | succ d ih =>
    have ih := ih (by omega)
    rw [ladderLambda, prod_Icc_succ_top (by omega), ← ladderLambda, ← mul_assoc, ← ih,
      show n - 2 - d = (n - 2 - (d + 1)) + 1 by omega, Nat.factorial_succ]
    have hne : ((n - 2 - (d + 1) : ℕ) : ℚ) + 1 ≠ 0 := by positivity
    have hcast : (n : ℚ) - 1 - ((d + 1 : ℕ) : ℚ) = ((n - 2 - (d + 1) : ℕ) : ℚ) + 1 := by
      rw [Nat.cast_sub (by omega), Nat.cast_sub (by omega)]; push_cast; ring
    rw [hcast]
    push_cast
    field_simp

/-- The determinant `det(n I - L_F)` computed over `ℤ` and over `ℚ`. -/
theorem cast_det_smul_one_sub_outLaplacian (F : Finset (Fin n × Fin n)) :
    ((((n : ℤ) • (1 : Matrix (Fin n) (Fin n) ℤ) - outLaplacian ℤ (arcSetHead F)).det : ℤ) : ℚ) =
      ((n : ℚ) • (1 : Matrix (Fin n) (Fin n) ℚ) - outLaplacian ℚ (arcSetHead F)).det := by
  rw [show ∀ x : ℤ, (x : ℚ) = Int.castRingHom ℚ x from fun _ => rfl, RingHom.map_det]
  congr 1
  ext v w
  simp only [RingHom.mapMatrix_apply, Matrix.map_apply, outLaplacian, adjMatrix, Matrix.sub_apply,
    Matrix.smul_apply, Matrix.one_apply, Matrix.diagonal_apply, Matrix.of_apply]
  split_ifs <;> simp

/-- The sum `S_n^(k) = ∑_σ ∏_i (-1)^c(σ_i) ∏_v λ(d_v) det(n I - L_F)` of Lemma 5.1, over the `k`-tuples `σ` of
pairwise arc-disjoint partial derangements of `Fin n`. -/
noncomputable def ladderSum (n k : ℕ) : ℚ :=
  ∑ σ ∈ univ.filter (fun σ : Fin k → Perm (Fin n) => IsArcDisjoint σ),
    (∏ i, (-1 : ℚ) ^ (σ i).cycleType.card) * (∏ v, ladderLambda n (tupleDeg σ v)) *
      ((n : ℚ) • (1 : Matrix (Fin n) (Fin n) ℚ) - outLaplacian ℚ (arcSetHead (tupleArcSet σ))).det

/-- **Lemma 5.1.** For `0 ≤ k ≤ n - 2`,
`g_n(-k) = (-1)^k ((n-2)!)^n / (n^2 k! (n-2-k)!) · S_n^(k)`. -/
theorem ladderPoly_eval_neg_eq (hk : k + 2 ≤ n) :
    (((ladderPoly n).eval (-(k : ℤ)) : ℤ) : ℚ) =
      (-1) ^ k * ((n - 2)! : ℚ) ^ n / ((n : ℚ) ^ 2 * k ! * (n - 2 - k)!) * ladderSum n k := by
  have h := congrArg (fun x : ℤ => (x : ℚ)) (ladderPoly_eval_neg_mul_eq_sum hk)
  simp only [Int.cast_mul, Int.cast_pow, Int.cast_natCast, Int.cast_neg, Int.cast_one, Int.cast_sum,
    Int.cast_prod, cast_det_smul_one_sub_outLaplacian] at h
  have hsum : ∑ σ ∈ univ.filter (fun σ : Fin k → Perm (Fin n) => IsArcDisjoint σ),
      (∏ i, (-1 : ℚ) ^ (σ i).cycleType.card) *
        ((n : ℚ) • (1 : Matrix (Fin n) (Fin n) ℚ) - outLaplacian ℚ (arcSetHead (tupleArcSet σ))).det *
        ∏ v, ((n - 2 - tupleDeg σ v)! : ℚ) = ((n - 2)! : ℚ) ^ n * ladderSum n k := by
    rw [ladderSum, mul_sum]
    refine sum_congr rfl fun σ _ => ?_
    rw [prod_congr rfl fun v _ => factorial_eq_mul_ladderLambda (n := n)
      (by have := tupleDeg_le σ v; omega), prod_mul_distrib,
      prod_const, card_univ, Fintype.card_fin]
    ring
  rw [hsum] at h
  have hn : (n : ℚ) ≠ 0 := by have : 0 < n := by omega
                              positivity
  have hf1 : (k ! : ℚ) ≠ 0 := by positivity
  have hf2 : ((n - 2 - k)! : ℚ) ≠ 0 := by positivity
  have hsq : ((-1 : ℚ) ^ k) ^ 2 = 1 := by rw [← pow_mul, mul_comm, pow_mul]; simp
  field_simp
  linear_combination (-1 : ℚ) ^ k * h - ((((ladderPoly n).eval (-(k : ℤ)) : ℤ) : ℚ) * (n : ℚ) ^ 2 * k ! *
    (n - 2 - k)!) * hsq

/-! ### The case `k = 2` as a sum over pairs -/

/-- `λ(d) = ∏_{i=0}^{d-1} 1/(n-2-i)`. -/
theorem ladderLambda_eq_prod_range (n d : ℕ) :
    ladderLambda n d = ∏ i ∈ range d, 1 / ((n : ℚ) - 2 - i) := by
  induction d with
  | zero => simp [ladderLambda]
  | succ d ih =>
    rw [ladderLambda, prod_Icc_succ_top (by omega), ← ladderLambda, ih, prod_range_succ]
    congr 2
    push_cast
    ring

/-- A pair `(σ, τ)` written as a `2`-tuple is arc-disjoint iff no vertex has `σ v = τ v ≠ v`. -/
theorem isArcDisjoint_fin_two_iff (x : Fin 2 → Perm (Fin n)) :
    IsArcDisjoint x ↔ ∀ v, x 0 v = x 1 v → x 0 v = v := by
  constructor
  · intro h v hv
    by_contra h0
    exact h 0 1 (by decide) v h0 hv
  · intro h i j hij v hi hv
    fin_cases i <;> fin_cases j
    · exact hij rfl
    · exact hi (h v hv)
    · exact hi (hv.trans (h v hv.symm))
    · exact hij rfl

/-- **Lemma 5.1 for `k = 2`**, as a sum over pairs `(σ, τ)` of arc-disjoint partial derangements:
`g_n(-2) = ((n-2)!)^n / (2 n^2 (n-4)!) · S_n` with
`S_n = ∑_{(σ,τ)} (-1)^(c(σ)+c(τ)) ∏_v λ(d_v) det(n I - L_{σ ∪ τ})`, `d_v = [v ∈ S_σ] + [v ∈ S_τ]` and
`λ(d) = ∏_{i<d} 1/(n-2-i)`. -/
theorem ladderPoly_eval_neg_two (hn : 4 ≤ n) :
    (((ladderPoly n).eval (-2 : ℤ) : ℤ) : ℚ) = ((n - 2)! : ℚ) ^ n / (2 * (n : ℚ) ^ 2 * (n - 4)!) *
      ∑ σ : Perm (Fin n), ∑ τ : Perm (Fin n),
        if ∀ v, σ v = τ v → σ v = v then
          (-1) ^ (σ.cycleType.card + τ.cycleType.card) *
            (∏ v, ∏ i ∈ range ((if v ∈ σ.support then 1 else 0) + (if v ∈ τ.support then 1 else 0)),
              1 / ((n : ℚ) - 2 - i)) *
            ((n : ℚ) • (1 : Matrix (Fin n) (Fin n) ℚ) - outLaplacian ℚ (arcSetHead
              (univ.filter (fun e : Fin n × Fin n => e.1 ≠ e.2 ∧ σ e.1 = e.2) ∪
                univ.filter (fun e : Fin n × Fin n => e.1 ≠ e.2 ∧ τ e.1 = e.2)))).det
        else 0 := by
  have h := ladderPoly_eval_neg_eq (n := n) (k := 2) (by omega)
  rw [show n - 2 - 2 = n - 4 by omega] at h
  push_cast at h
  rw [h, ladderSum, sum_filter, ← Fintype.sum_prod_type']
  congr 1
  · norm_num
    ring
  refine Fintype.sum_equiv (piFinTwoEquiv fun _ => Perm (Fin n)) _ _ fun x => ?_
  simp only [piFinTwoEquiv_apply]
  rw [if_congr (isArcDisjoint_fin_two_iff x) rfl rfl]
  split_ifs with hx
  · have harcs : tupleArcSet x = univ.filter (fun e : Fin n × Fin n => e.1 ≠ e.2 ∧ x 0 e.1 = e.2) ∪
        univ.filter (fun e : Fin n × Fin n => e.1 ≠ e.2 ∧ x 1 e.1 = e.2) := by
      ext e
      simp only [mem_tupleArcSet, Fin.exists_fin_two, mem_union, mem_filter, mem_univ, true_and]
      tauto
    have hdeg : ∀ v, tupleDeg x v = (if v ∈ (x 0).support then 1 else 0) + (if v ∈ (x 1).support then 1 else 0) :=
      fun v => by
        simp only [tupleDeg, card_filter, Fin.sum_univ_two, Perm.mem_support]
    simp only [hdeg, ladderLambda_eq_prod_range, Fin.prod_univ_two, pow_add]
    rw [harcs]
    rfl
  · rfl

end Lemma51

end AlonTarsiOrders
