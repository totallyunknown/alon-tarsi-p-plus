/-
Copyright (c) 2026 Nils Juenemann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Nils Juenemann
-/
import Mathlib
import AlonTarsiOrders.LadderSum
import AlonTarsiOrders.FullLayers

/-!
# Reduction to full layers (Lemma 7.1)

This file proves Lemma 7.1 of the paper "The Alon-Tarsi conjecture at orders 26, 94 and 118": for a prime `p`,
`1 ≤ m < p`, `n = p + m` and `k = m - 1`,
`g_n(-k) ≡ (-1)^k ((p-1)!)^(n-1) / (n^2 k!) · A_k(n, p+1) (mod p^2)`,
where `A_k(N, a)` is the full layer polynomial (`fullLayerPoly k N` of `FullLayers`). Since `n^2 k!` is prime to
`p`, this is stated over `ℤ` as `n^2 k! g_n(-k) ≡ (-1)^k ((p-1)!)^(n-1) A_k(n, p+1) (mod p^2)`.

## Proof

By the integer form of Lemma 5.1 (`ladderPoly_eval_neg_mul_eq_sum`), with `n - 2 - k = p - 1`,
`n^2 (-1)^k k! (p-1)! g_n(-k) = ∑_σ w(σ)`, `w(σ) = ∏_i (-1)^c(σ_i) det(n I - L_F) ∏_v (n-2-d_v)!`.
Call `v` full if `d_v = k`. For `d_v < k` one has `p ≤ n - 2 - d_v`, so `p ∣ (n-2-d_v)!`.

* Tuples with two or more non-full vertices give `w ≡ 0 (mod p^2)`.
* For a vertex `u`, the tuples in which `u` is the only non-full vertex have `p ∣ w`, and their sum is
  `≡ 0 (mod p^2)`: conjugation by a permutation `ρ` of order `p` fixing `u` and moving `p` vertices preserves
  `w` (`tupleWeight_conj`) and has no fixed tuples (`not_commute_of_nonFull`), so the orbits have length `p`
  (`dvd_sum_of_iterate`).
* The tuples with all vertices full are the full layer tuples of `FullLayers`; for them
  `n I - L_F = (p+1) I + P_{σ_1} + ... + P_{σ_k}` and `∏_v (n-2-d_v)! = ((p-1)!)^n`.

## Main results

* `ladderPoly_fullLayer_modEq`: Lemma 7.1 over `ℤ` (`n = p + m`, `k = m - 1`);
  `ladderPoly_fullLayer_modEq_of_eq`: the same for `n = p + k + 1` and every `k`.
* `ladderPoly_fullLayer_zmod`: Lemma 7.1 as stated in the paper, in `ZMod (p^2)` with the unit `n^2 k!` inverted.
-/

namespace AlonTarsiOrders

open Finset Polynomial Equiv Matrix
open scoped Nat

/-! ### Orbits of length `p` -/

/-- If a map `Φ` with `Φ^[p] = id` (`p` prime) preserves a finite set `S` without fixed points in `S`, then the
size of `S` is divisible by `p`. -/
theorem dvd_card_of_iterate {α : Type*} [DecidableEq α] {p : ℕ} [Fact p.Prime] (Φ : α → α)
    (hΦ : ∀ x, Φ^[p] x = x) (S : Finset α) (hS : ∀ x ∈ S, Φ x ∈ S) (hfix : ∀ x ∈ S, Φ x ≠ x) :
    p ∣ #S := by
  let g : Function.End S := fun x => ⟨Φ x.1, hS x.1 x.2⟩
  have hg : ∀ (j : ℕ) (x : S), ((g ^ j) x).1 = Φ^[j] x.1 := by
    intro j
    induction j with
    | zero => intro x; rfl
    | succ j ih =>
      intro x
      rw [pow_succ, Function.End.mul_def]
      change ((g ^ j) (g x)).1 = _
      rw [ih, Function.iterate_succ_apply]
  have hgp : g ^ p ^ 1 = 1 := by
    funext x
    apply Subtype.ext
    rw [pow_one, hg, hΦ]
    rfl
  have key := Equiv.Perm.card_fixedPoints_modEq (p := p) (n := 1) hgp
  have h0 : Fintype.card (Function.fixedPoints g) = 0 := by
    rw [Fintype.card_eq_zero_iff]
    refine ⟨fun x => ?_⟩
    have hx : g x.1 = x.1 := x.2
    exact hfix x.1.1 x.1.2 (congrArg Subtype.val hx)
  rw [h0, Fintype.card_coe] at key
  exact Nat.modEq_zero_iff_dvd.1 key

/-- If a map `Φ` with `Φ^[p] = id` (`p` prime) preserves a finite set `S` without fixed points in `S`, then for
every `Φ`-invariant function `f`, the sum of `f` over `S` is divisible by `p`. -/
theorem dvd_sum_of_iterate {α : Type*} [DecidableEq α] {p : ℕ} [Fact p.Prime] (Φ : α → α)
    (hΦ : ∀ x, Φ^[p] x = x) (S : Finset α) (hS : ∀ x ∈ S, Φ x ∈ S) (hfix : ∀ x ∈ S, Φ x ≠ x)
    (f : α → ℤ) (hf : ∀ x ∈ S, f (Φ x) = f x) : (p : ℤ) ∣ ∑ x ∈ S, f x := by
  have h := Finset.sum_comp (s := S) (fun b : ℤ => b) f
  rw [h]
  refine dvd_sum fun b _ => ?_
  rw [nsmul_eq_mul]
  refine dvd_mul_of_dvd_left (Int.natCast_dvd_natCast.2 ?_) _
  refine dvd_card_of_iterate Φ hΦ _ (fun x hx => ?_) (fun x hx => hfix x (mem_filter.1 hx).1)
  rw [mem_filter] at hx ⊢
  exact ⟨hS x hx.1, by rw [hf x hx.1, hx.2]⟩

/-! ### The weight of a tuple and its invariance under relabelling -/

section Weight

variable {n k : ℕ}

/-- The weight `w(σ) = ∏_i (-1)^c(σ_i) det(n I - L_F) ∏_v (n-2-d_v)!` of a tuple of partial derangements in the
integer form of Lemma 5.1 (`ladderPoly_eval_neg_mul_eq_sum`). -/
noncomputable def tupleWeight (n : ℕ) (σ : Fin k → Perm (Fin n)) : ℤ :=
  (∏ i, (-1 : ℤ) ^ (σ i).cycleType.card) *
    ((n : ℤ) • (1 : Matrix (Fin n) (Fin n) ℤ) - outLaplacian ℤ (arcSetHead (tupleArcSet σ))).det *
    ∏ v, ((n - 2 - tupleDeg σ v)! : ℤ)

/-- `ρ⁻¹ (ρ v) = v`. -/
private theorem inv_apply_apply (ρ : Perm (Fin n)) (v : Fin n) : ρ⁻¹ (ρ v) = v :=
  Perm.inv_eq_iff_eq.mpr rfl

/-- Relabelling the vertices of a tuple by `ρ`: `σ_i ↦ ρ σ_i ρ⁻¹`. -/
def conjTuple (ρ : Perm (Fin n)) (σ : Fin k → Perm (Fin n)) : Fin k → Perm (Fin n) :=
  fun i => ρ * σ i * ρ⁻¹

theorem conjTuple_apply (ρ : Perm (Fin n)) (σ : Fin k → Perm (Fin n)) (i : Fin k) (v : Fin n) :
    conjTuple ρ σ i v = ρ (σ i (ρ⁻¹ v)) := rfl

theorem isArcDisjoint_conjTuple (ρ : Perm (Fin n)) {σ : Fin k → Perm (Fin n)} (hσ : IsArcDisjoint σ) :
    IsArcDisjoint (conjTuple ρ σ) := by
  intro i j hij v hv h
  simp only [conjTuple_apply] at hv h
  refine hσ i j hij (ρ⁻¹ v) (fun h' => hv ?_) (ρ.injective h)
  rw [h']
  simp

theorem tupleDeg_conjTuple (ρ : Perm (Fin n)) (σ : Fin k → Perm (Fin n)) (v : Fin n) :
    tupleDeg (conjTuple ρ σ) (ρ v) = tupleDeg σ v := by
  simp only [tupleDeg, conjTuple_apply, inv_apply_apply, ne_eq, EmbeddingLike.apply_eq_iff_eq]

/-- The entries of `n I - L_F` for a pairwise arc-disjoint tuple. -/
theorem smul_one_sub_outLaplacian_apply {σ : Fin k → Perm (Fin n)} (hσ : IsArcDisjoint σ) (v w : Fin n) :
    ((n : ℤ) • (1 : Matrix (Fin n) (Fin n) ℤ) - outLaplacian ℤ (arcSetHead (tupleArcSet σ))) v w =
      if v = w then (n : ℤ) - tupleDeg σ v else if ∃ i, σ i v = w then 1 else 0 := by
  have hcard : Fintype.card {x // (v, x) ∈ tupleArcSet σ} = tupleDeg σ v := by
    rw [Fintype.card_subtype, card_out_tupleArcSet hσ]
  simp only [outLaplacian, Matrix.sub_apply, Matrix.smul_apply, Matrix.one_apply, Matrix.diagonal_apply,
    adjMatrix_arcSetHead_apply]
  rw [hcard]
  simp only [mem_tupleArcSet]
  by_cases hvw : v = w
  · subst hvw; simp
  · simp [hvw]

/-- `det(n I - L_F)` is invariant under relabelling. -/
theorem det_conjTuple (ρ : Perm (Fin n)) {σ : Fin k → Perm (Fin n)} (hσ : IsArcDisjoint σ) :
    ((n : ℤ) • (1 : Matrix (Fin n) (Fin n) ℤ) - outLaplacian ℤ (arcSetHead (tupleArcSet (conjTuple ρ σ)))).det =
      ((n : ℤ) • (1 : Matrix (Fin n) (Fin n) ℤ) - outLaplacian ℤ (arcSetHead (tupleArcSet σ))).det := by
  rw [← det_submatrix_equiv_self ρ]
  congr 1
  ext v w
  rw [submatrix_apply, smul_one_sub_outLaplacian_apply (isArcDisjoint_conjTuple ρ hσ),
    smul_one_sub_outLaplacian_apply hσ, tupleDeg_conjTuple]
  simp only [conjTuple_apply, inv_apply_apply, EmbeddingLike.apply_eq_iff_eq]

/-- The weight `w(σ)` is invariant under relabelling. -/
theorem tupleWeight_conj (ρ : Perm (Fin n)) {σ : Fin k → Perm (Fin n)} (hσ : IsArcDisjoint σ) :
    tupleWeight n (conjTuple ρ σ) = tupleWeight n σ := by
  have h1 : ∏ i, (-1 : ℤ) ^ (conjTuple ρ σ i).cycleType.card = ∏ i, (-1 : ℤ) ^ (σ i).cycleType.card :=
    prod_congr rfl fun i _ => by rw [conjTuple, Perm.cycleType_conj]
  have h2 : ∏ v, ((n - 2 - tupleDeg (conjTuple ρ σ) v)! : ℤ) = ∏ v, ((n - 2 - tupleDeg σ v)! : ℤ) :=
    (Fintype.prod_equiv ρ (fun v => ((n - 2 - tupleDeg σ v)! : ℤ)) _ fun v => by
      rw [tupleDeg_conjTuple]).symm
  rw [tupleWeight, tupleWeight, det_conjTuple ρ hσ, h1, h2]

end Weight

/-! ### Tuples with exactly one non-full vertex -/

section OneVertex

variable {n k : ℕ}

/-- The vertices that are not full, `d_v ≠ k`. -/
def nonFull (σ : Fin k → Perm (Fin n)) : Finset (Fin n) :=
  univ.filter fun v => tupleDeg σ v ≠ k

/-- A full vertex lies in the support of every `σ_i`. -/
theorem apply_ne_of_tupleDeg_eq {σ : Fin k → Perm (Fin n)} {v : Fin n} (hv : tupleDeg σ v = k) (i : Fin k) :
    σ i v ≠ v := by
  have h : univ.filter (fun i => σ i v ≠ v) = univ :=
    eq_of_subset_of_card_le (subset_univ _) (by rw [card_univ, Fintype.card_fin]; exact hv.ge)
  have hi : i ∈ univ.filter (fun i => σ i v ≠ v) := by rw [h]; exact mem_univ i
  exact (mem_filter.1 hi).2

/-- If every `σ_i` moves `v`, then `v` is full. -/
theorem tupleDeg_eq_of_forall {σ : Fin k → Perm (Fin n)} {v : Fin n} (h : ∀ i, σ i v ≠ v) : tupleDeg σ v = k := by
  rw [tupleDeg, filter_true_of_mem fun i _ => h i, card_univ, Fintype.card_fin]

/-- **No fixed tuples.** Let `ρ` fix `u` and exactly `k + 1` vertices. If `u` is the only non-full vertex of a
pairwise arc-disjoint tuple `σ`, then `σ` is not fixed by conjugation with `ρ`. -/
theorem conjTuple_ne_of_nonFull {ρ : Perm (Fin n)} {u : Fin n} (hu : ρ u = u)
    (hcard : #(univ.filter fun x => ρ x = x) = k + 1) {σ : Fin k → Perm (Fin n)} (hσ : IsArcDisjoint σ)
    (hnf : nonFull σ = {u}) : conjTuple ρ σ ≠ σ := by
  intro hc
  set Fix := univ.filter fun x => ρ x = x with hFix
  have hcomm : ∀ i v, v ∈ Fix → σ i v ∈ Fix := by
    intro i v hv
    rw [hFix, mem_filter] at hv ⊢
    refine ⟨mem_univ _, ?_⟩
    have h := congrArg (fun τ : Fin k → Perm (Fin n) => τ i (ρ v)) hc
    simp only [conjTuple_apply, inv_apply_apply] at h
    rw [hv.2] at h
    exact h
  have hfull : ∀ v, v ≠ u → tupleDeg σ v = k := by
    intro v hv
    by_contra h
    have : v ∈ nonFull σ := mem_filter.2 ⟨mem_univ _, h⟩
    rw [hnf, mem_singleton] at this
    exact hv this
  have huF : u ∈ Fix := mem_filter.2 ⟨mem_univ _, hu⟩
  have hcard' : ∀ v ∈ Fix, #(Fix.erase v) = k := fun v hv => by
    rw [card_erase_of_mem hv, hcard]; rfl
  -- every full fixed vertex `v` is mapped to `u` by some `σ_i`
  have step1 : ∀ v, v ∈ Fix.erase u → ∃ i, σ i v = u := by
    intro v hv
    have hvu := ne_of_mem_erase hv
    have hvF := mem_of_mem_erase hv
    obtain ⟨i, _, hi⟩ := surj_on_of_inj_on_of_card_le (s := (univ : Finset (Fin k))) (t := Fix.erase v)
      (fun i _ => σ i v)
      (fun i _ => mem_erase.2 ⟨apply_ne_of_tupleDeg_eq (hfull v hvu) i, hcomm i v hvF⟩)
      (fun i j _ _ h => by
        by_contra hij
        exact hσ i j hij v (apply_ne_of_tupleDeg_eq (hfull v hvu) i) h)
      (by rw [hcard' v hvF, card_univ, Fintype.card_fin]) u (mem_erase.2 ⟨Ne.symm hvu, huF⟩)
    exact ⟨i, hi.symm⟩
  choose idx hidx using step1
  -- the indices `idx v` are distinct, hence all indices occur
  have hall : ∀ i, σ i u ≠ u := by
    intro i
    obtain ⟨v, hv, hi⟩ := surj_on_of_inj_on_of_card_le (s := Fix.erase u) (t := (univ : Finset (Fin k)))
      idx (fun _ _ => mem_univ _)
      (fun v w hv hw h => by
        have h1 := hidx v hv
        have h2 := hidx w hw
        rw [h] at h1
        exact (σ (idx w hw)).injective (h1.trans h2.symm))
      (by rw [hcard' u huF, card_univ, Fintype.card_fin]) i (mem_univ _)
    intro h
    have h1 := hidx v hv
    rw [← hi] at h1
    exact ne_of_mem_erase hv ((σ i).injective (h1.trans h.symm))
  have : u ∈ nonFull σ := by rw [hnf]; exact mem_singleton_self u
  exact (mem_filter.1 this).2 (tupleDeg_eq_of_forall hall)

/-- A permutation of order `p` fixing `u` and exactly `n - p` vertices. -/
theorem exists_perm_pow_prime {p : ℕ} (hp : p.Prime) (hn : n = p + k + 1) (u : Fin n) :
    ∃ ρ : Perm (Fin n), ρ u = u ∧ ρ ^ p = 1 ∧ #(univ.filter fun x => ρ x = x) = k + 1 := by
  obtain ⟨g, hg⟩ := (Perm.exists_with_cycleType_iff {x : Fin n // x ≠ u} (m := {p})).2
    ⟨by rw [Multiset.sum_singleton, card_subtype_ne_eq]; omega,
     fun a ha => by rw [Multiset.mem_singleton] at ha; rw [ha]; exact hp.two_le⟩
  refine ⟨Perm.ofSubtype g, Perm.ofSubtype_apply_of_not_mem g (by simp), ?_, ?_⟩
  · have h := Perm.lcm_cycleType (Perm.ofSubtype g)
    rw [Perm.cycleType_ofSubtype, hg, Multiset.lcm_singleton, normalize_eq] at h
    rw [h]
    exact pow_orderOf_eq_one _
  · have h1 : univ.filter (fun x => Perm.ofSubtype g x = x) = (Perm.ofSubtype g).supportᶜ := by
      ext x; simp [Perm.mem_support]
    have h2 := Perm.sum_cycleType (Perm.ofSubtype g)
    rw [Perm.cycleType_ofSubtype, hg, Multiset.sum_singleton] at h2
    rw [h1, card_compl, ← h2, Fintype.card_fin]
    omega

/-- Iterated relabelling. -/
theorem iterate_conjTuple (ρ : Perm (Fin n)) (σ : Fin k → Perm (Fin n)) (j : ℕ) :
    (conjTuple ρ)^[j] σ = conjTuple (ρ ^ j) σ := by
  induction j with
  | zero => funext i; simp [conjTuple]
  | succ j ih =>
    rw [Function.iterate_succ_apply', ih]
    funext i
    simp only [conjTuple, pow_succ', _root_.mul_inv_rev]
    group

/-- **Exactly one non-full vertex.** If `n = p + k + 1` with `p` prime, then for every vertex `u`, the sum of the
weights `w(σ)` over the pairwise arc-disjoint tuples in which `u` is the only non-full vertex is divisible by
`p^2`. -/
theorem dvd_sum_tupleWeight_nonFull_eq_singleton {p : ℕ} (hp : p.Prime) (hn : n = p + k + 1) (u : Fin n) :
    (p : ℤ) ^ 2 ∣ ∑ σ ∈ (univ.filter fun σ : Fin k → Perm (Fin n) => IsArcDisjoint σ).filter
      (fun σ => nonFull σ = {u}), tupleWeight n σ := by
  have := Fact.mk hp
  obtain ⟨ρ, hu, hρp, hcard⟩ := exists_perm_pow_prime hp hn u
  set S := (univ.filter fun σ : Fin k → Perm (Fin n) => IsArcDisjoint σ).filter (fun σ => nonFull σ = {u})
  have hmem : ∀ σ ∈ S, IsArcDisjoint σ ∧ nonFull σ = {u} := fun σ hσ => by
    simp only [S, mem_filter, mem_univ, true_and] at hσ; exact hσ
  have hdiv : ∀ σ ∈ S, (p : ℤ) ∣ tupleWeight n σ := by
    intro σ hσ
    have hu' : u ∈ nonFull σ := by rw [(hmem σ hσ).2]; exact mem_singleton_self u
    have hlt : tupleDeg σ u < k := lt_of_le_of_ne (tupleDeg_le σ u) (mem_filter.1 hu').2
    refine dvd_mul_of_dvd_right ((?_ : (p : ℤ) ∣ ((n - 2 - tupleDeg σ u)! : ℤ)).trans
      (dvd_prod_of_mem (fun v => ((n - 2 - tupleDeg σ v)! : ℤ)) (mem_univ u))) _
    exact Int.natCast_dvd_natCast.2 (Nat.dvd_factorial hp.pos (by omega))
  rw [← sum_congr rfl fun σ hσ => Int.mul_ediv_cancel' (hdiv σ hσ), ← mul_sum, pow_two]
  refine mul_dvd_mul_left _ (dvd_sum_of_iterate (conjTuple ρ) (fun σ => ?_) S (fun σ hσ => ?_)
    (fun σ hσ => conjTuple_ne_of_nonFull hu hcard (hmem σ hσ).1 (hmem σ hσ).2)
    (fun σ => tupleWeight n σ / p) (fun σ hσ => by simp only [tupleWeight_conj ρ (hmem σ hσ).1]))
  · rw [iterate_conjTuple, hρp]
    funext i; simp [conjTuple]
  · obtain ⟨h1, h2⟩ := hmem σ hσ
    simp only [S, mem_filter, mem_univ, true_and]
    refine ⟨isArcDisjoint_conjTuple ρ h1, ?_⟩
    ext v
    have hv : v = ρ (ρ⁻¹ v) := by simp
    simp only [nonFull, mem_filter, mem_univ, true_and, mem_singleton]
    rw [hv, tupleDeg_conjTuple]
    have : ρ⁻¹ v ∈ nonFull σ ↔ ρ⁻¹ v = u := by rw [h2, mem_singleton]
    simp only [nonFull, mem_filter, mem_univ, true_and] at this
    rw [this]
    constructor
    · intro h; rw [h, hu]
    · intro h; rw [← hv] at h; rw [h, Perm.inv_eq_iff_eq]; exact hu.symm

end OneVertex

/-! ### Full tuples -/

section Full

variable {n k : ℕ}

/-- The pairwise arc-disjoint tuples in which every vertex is full are the full layer tuples of `FullLayers`:
`k`-tuples of pairwise arc-disjoint derangements. -/
theorem isArcDisjoint_and_nonFull_eq_empty_iff (σ : Fin k → Perm (Fin n)) :
    IsArcDisjoint σ ∧ nonFull σ = ∅ ↔ IsFullLayerTuple σ := by
  have hfull : nonFull σ = ∅ ↔ ∀ v, tupleDeg σ v = k := by
    simp [nonFull, filter_eq_empty_iff]
  rw [hfull]
  constructor
  · rintro ⟨h, he⟩
    exact ⟨fun i v => apply_ne_of_tupleDeg_eq (he v) i,
      fun i j hij v => h i j hij v (apply_ne_of_tupleDeg_eq (he v) i)⟩
  · rintro ⟨hd, hdis⟩
    exact ⟨fun i j hij v _ => hdis i j hij v, fun v => tupleDeg_eq_of_forall fun i => hd i v⟩

/-- For a full layer tuple, `n I - L_F = (n - k) I + P_{σ_1} + ... + P_{σ_k}`. -/
theorem smul_one_sub_outLaplacian_eq_layerMatrix {σ : Fin k → Perm (Fin n)} (h : IsFullLayerTuple σ) :
    (n : ℤ) • (1 : Matrix (Fin n) (Fin n) ℤ) - outLaplacian ℤ (arcSetHead (tupleArcSet σ)) =
      layerMatrix ((n : ℤ) - k) σ := by
  have h' := (isArcDisjoint_and_nonFull_eq_empty_iff σ).2 h
  ext v w
  rw [smul_one_sub_outLaplacian_apply h'.1, fl_layerMatrix_apply]
  by_cases hvw : v = w
  · subst hvw
    have : ∑ i, (if σ i v = v then (1 : ℤ) else 0) = 0 :=
      sum_eq_zero fun i _ => by simp [h.1 i v]
    rw [this, tupleDeg_eq_of_forall fun i => h.1 i v]
    simp
  · simp only [hvw, ↓reduceIte, zero_add]
    rw [sum_boole]
    by_cases hex : ∃ i, σ i v = w
    · obtain ⟨i, hi⟩ := hex
      have hex' : ∃ i, σ i v = w := ⟨i, hi⟩
      simp only [hex', ↓reduceIte]
      have : univ.filter (fun j => σ j v = w) = {i} := by
        ext j
        simp only [mem_filter, mem_univ, true_and, mem_singleton]
        constructor
        · intro hj
          by_contra hji
          exact h.2 j i hji v (hj.trans hi.symm)
        · rintro rfl; exact hi
      rw [this, card_singleton, Nat.cast_one]
    · simp only [hex, ↓reduceIte]
      have : univ.filter (fun j => σ j v = w) = ∅ :=
        filter_eq_empty_iff.2 fun j _ hj => hex ⟨j, hj⟩
      rw [this, card_empty, Nat.cast_zero]

/-- The weight of a full layer tuple for `n = p + k + 1`:
`w(σ) = ((p-1)!)^n ∏_i (-1)^c(σ_i) det((p+1) I + P_{σ_1} + ... + P_{σ_k})`. -/
theorem tupleWeight_of_isFullLayerTuple {p : ℕ} (hn : n = p + k + 1) {σ : Fin k → Perm (Fin n)}
    (h : IsFullLayerTuple σ) :
    tupleWeight n σ = ((p - 1)! : ℤ) ^ n *
      ((∏ i, (-1 : ℤ) ^ (σ i).cycleType.card) * (layerMatrix ((p : ℤ) + 1) σ).det) := by
  rw [tupleWeight, smul_one_sub_outLaplacian_eq_layerMatrix h,
    show (n : ℤ) - k = (p : ℤ) + 1 by rw [hn]; push_cast; ring]
  have hd : ∀ v, tupleDeg σ v = k := fun v => tupleDeg_eq_of_forall fun i => h.1 i v
  simp only [hd, show n - 2 - k = p - 1 by omega, prod_const, card_univ, Fintype.card_fin]
  ring

end Full

/-! ### Lemma 7.1 -/

section Lemma71

/-- **Lemma 7.1, integer form, for every `k`.** Let `p` be a prime and `n = p + k + 1`. Then
`n^2 k! g_n(-k) ≡ (-1)^k ((p-1)!)^(n-1) A_k(n, p+1) (mod p^2)`. -/
theorem ladderPoly_fullLayer_modEq_of_eq {p n k : ℕ} (hp : p.Prime) (hn : n = p + k + 1) :
    (n : ℤ) ^ 2 * k ! * (ladderPoly n).eval (-(k : ℤ)) ≡
      (-1) ^ k * ((p - 1)! : ℤ) ^ (n - 1) * (fullLayerPoly k n).eval ((p : ℤ) + 1) [ZMOD (p : ℤ) ^ 2] := by
  have hp2 := hp.two_le
  have h51 := ladderPoly_eval_neg_mul_eq_sum (n := n) (k := k) (by omega)
  rw [show n - 2 - k = p - 1 by omega] at h51
  change _ = ∑ σ ∈ univ.filter (fun σ : Fin k → Perm (Fin n) => IsArcDisjoint σ), tupleWeight n σ at h51
  set D := univ.filter (fun σ : Fin k → Perm (Fin n) => IsArcDisjoint σ) with hD
  -- the full tuples
  have hfull : ∑ σ ∈ D.filter (fun σ => nonFull σ = ∅), tupleWeight n σ =
      ((p - 1)! : ℤ) ^ n * (fullLayerPoly k n).eval ((p : ℤ) + 1) := by
    have hset : D.filter (fun σ => nonFull σ = ∅) = univ.filter (fun σ => IsFullLayerTuple σ) := by
      ext σ
      simp only [hD, mem_filter, mem_univ, true_and]
      exact isArcDisjoint_and_nonFull_eq_empty_iff σ
    rw [hset, fullLayerPoly_eval, mul_sum]
    exact sum_congr rfl fun σ hσ => tupleWeight_of_isFullLayerTuple hn (mem_filter.1 hσ).2
  -- tuples with at least two non-full vertices
  have hfac : ∀ σ : Fin k → Perm (Fin n), ∀ v ∈ nonFull σ, (p : ℤ) ∣ ((n - 2 - tupleDeg σ v)! : ℤ) := by
    intro σ v hv
    have hlt : tupleDeg σ v < k := lt_of_le_of_ne (tupleDeg_le σ v) (mem_filter.1 hv).2
    exact Int.natCast_dvd_natCast.2 (Nat.dvd_factorial hp.pos (by omega))
  have htwo : (p : ℤ) ^ 2 ∣ ∑ σ ∈ (D.filter (fun σ => nonFull σ ≠ ∅)).filter (fun σ => 1 < #(nonFull σ)),
      tupleWeight n σ := by
    refine dvd_sum fun σ hσ => ?_
    obtain ⟨a, ha, b, hb, hab⟩ := one_lt_card.1 (mem_filter.1 hσ).2
    have h2 : (p : ℤ) ^ 2 ∣ ∏ v, ((n - 2 - tupleDeg σ v)! : ℤ) := by
      refine dvd_trans ?_ (prod_dvd_prod_of_subset {a, b} univ _ (subset_univ _))
      rw [prod_pair hab, pow_two]
      exact mul_dvd_mul (hfac σ a ha) (hfac σ b hb)
    exact dvd_mul_of_dvd_right h2 _
  -- tuples with exactly one non-full vertex
  have hone : (p : ℤ) ^ 2 ∣ ∑ σ ∈ (D.filter (fun σ => nonFull σ ≠ ∅)).filter (fun σ => ¬ 1 < #(nonFull σ)),
      tupleWeight n σ := by
    set X := (D.filter (fun σ => nonFull σ ≠ ∅)).filter (fun σ => ¬ 1 < #(nonFull σ))
    have hpt : ∀ σ ∈ X, tupleWeight n σ = ∑ u, if nonFull σ = {u} then tupleWeight n σ else 0 := by
      intro σ hσ
      simp only [X, mem_filter] at hσ
      have h1 : #(nonFull σ) = 1 := by
        have := card_pos.2 (nonempty_iff_ne_empty.2 hσ.1.2)
        omega
      obtain ⟨a, ha⟩ := card_eq_one.1 h1
      simp only [ha, singleton_inj, sum_ite_eq, mem_univ, ↓reduceIte]
    rw [sum_congr rfl hpt, sum_comm]
    refine dvd_sum fun u _ => ?_
    rw [← sum_filter]
    have hset : X.filter (fun σ => nonFull σ = {u}) = D.filter (fun σ => nonFull σ = {u}) := by
      ext σ
      simp only [X, mem_filter]
      constructor
      · rintro ⟨⟨⟨h1, _⟩, _⟩, h2⟩; exact ⟨h1, h2⟩
      · rintro ⟨h1, h2⟩
        refine ⟨⟨⟨h1, by rw [h2]; exact singleton_ne_empty u⟩, by rw [h2, card_singleton]; omega⟩, h2⟩
    rw [hset]
    exact dvd_sum_tupleWeight_nonFull_eq_singleton hp hn u
  have hsplit : ∑ σ ∈ D, tupleWeight n σ = ∑ σ ∈ D.filter (fun σ => nonFull σ = ∅), tupleWeight n σ +
      (∑ σ ∈ (D.filter (fun σ => nonFull σ ≠ ∅)).filter (fun σ => 1 < #(nonFull σ)), tupleWeight n σ +
        ∑ σ ∈ (D.filter (fun σ => nonFull σ ≠ ∅)).filter (fun σ => ¬ 1 < #(nonFull σ)), tupleWeight n σ) := by
    rw [sum_filter_add_sum_filter_not, sum_filter_add_sum_filter_not]
  have hmod : ∑ σ ∈ D, tupleWeight n σ ≡ ((p - 1)! : ℤ) ^ n * (fullLayerPoly k n).eval ((p : ℤ) + 1)
      [ZMOD (p : ℤ) ^ 2] := by
    rw [hsplit, hfull]
    conv_rhs => rw [← add_zero (((p - 1)! : ℤ) ^ n * _)]
    exact Int.ModEq.add_left _ ((Int.modEq_zero_iff_dvd.2 (dvd_add htwo hone)))
  -- cancel the unit `(p-1)!` and the sign
  rw [← h51] at hmod
  have hn1 : n = (n - 1) + 1 := by omega
  have hmod' : ((p - 1)! : ℤ) * ((-1) ^ k * ((n : ℤ) ^ 2 * k ! * (ladderPoly n).eval (-(k : ℤ)))) ≡
      ((p - 1)! : ℤ) * (((p - 1)! : ℤ) ^ (n - 1) * (fullLayerPoly k n).eval ((p : ℤ) + 1)) [ZMOD (p : ℤ) ^ 2] := by
    convert hmod using 1
    · ring
    · rw [← mul_assoc, ← pow_succ', ← hn1]
  have hcop : Nat.Coprime (p ^ 2) (p - 1)! :=
    Nat.Coprime.pow_left 2 ((Nat.Prime.coprime_iff_not_dvd hp).2 (by rw [hp.dvd_factorial]; omega))
  have hc := Int.ModEq.cancel_left_div_gcd (by positivity) hmod'
  rw [show ((p : ℤ) ^ 2).gcd ((p - 1)! : ℤ) = 1 by
    rw [show ((p : ℤ) ^ 2) = ((p ^ 2 : ℕ) : ℤ) by push_cast; rfl, Int.gcd_natCast_natCast]; exact hcop,
    Nat.cast_one, Int.ediv_one] at hc
  have hsq : ((-1 : ℤ) ^ k) * (-1) ^ k = 1 := by rw [← pow_add, ← two_mul, pow_mul]; simp
  have := hc.mul_left ((-1 : ℤ) ^ k)
  rw [← mul_assoc, hsq, one_mul] at this
  convert this using 1
  ring

/-- **Lemma 7.1** (integer form). Let `p` be a prime, `1 ≤ m`, `n = p + m` and `k = m - 1`. Then
`n^2 k! g_n(-k) ≡ (-1)^k ((p-1)!)^(n-1) A_k(n, p+1) (mod p^2)`. Since `n^2 k!` is prime to `p`, this is the
congruence `g_n(-k) ≡ (-1)^k ((p-1)!)^(n-1) / (n^2 k!) · A_k(n, p+1)` of the paper
(`ladderPoly_fullLayer_zmod`, which uses `m < p`). The hypothesis `m < p` is not needed for the integer form. -/
theorem ladderPoly_fullLayer_modEq {p m n k : ℕ} (hp : p.Prime) (hn : n = p + m) (hk : k = m - 1)
    (hm : 1 ≤ m) :
    (n : ℤ) ^ 2 * k ! * (ladderPoly n).eval (-(k : ℤ)) ≡
      (-1) ^ k * ((p - 1)! : ℤ) ^ (n - 1) * (fullLayerPoly k n).eval ((p : ℤ) + 1) [ZMOD (p : ℤ) ^ 2] :=
  ladderPoly_fullLayer_modEq_of_eq hp (by omega)

/-- **Lemma 7.1** (as stated in the paper, in `ZMod (p^2)`). Let `p` be a prime, `1 ≤ m < p`,
`n = p + m` and `k = m - 1`. Then `n^2 k!` is a unit modulo `p^2` and
`g_n(-k) ≡ (-1)^k ((p-1)!)^(n-1) / (n^2 k!) · A_k(n, p+1) (mod p^2)`. -/
theorem ladderPoly_fullLayer_zmod {p m n k : ℕ} (hp : p.Prime) (hn : n = p + m) (hk : k = m - 1)
    (hm : 1 ≤ m) (hmp : m < p) :
    IsUnit ((n : ZMod (p ^ 2)) ^ 2 * k !) ∧
    (((ladderPoly n).eval (-(k : ℤ)) : ℤ) : ZMod (p ^ 2)) =
      (-1) ^ k * ((p - 1)! : ZMod (p ^ 2)) ^ (n - 1) * ((n : ZMod (p ^ 2)) ^ 2 * k !)⁻¹ *
        (((fullLayerPoly k n).eval ((p : ℤ) + 1) : ℤ) : ZMod (p ^ 2)) := by
  have hcopn : Nat.Coprime n p := by
    rw [Nat.coprime_comm, Nat.Prime.coprime_iff_not_dvd hp, hn]
    intro h
    have := (Nat.dvd_add_right (dvd_refl p)).1 h
    exact absurd (Nat.le_of_dvd (by omega) this) (by omega)
  have hcopk : Nat.Coprime k ! p := by
    rw [Nat.coprime_comm, Nat.Prime.coprime_iff_not_dvd hp, hp.dvd_factorial]
    omega
  have hunit : IsUnit ((n : ZMod (p ^ 2)) ^ 2 * k !) := by
    have h := (ZMod.isUnit_iff_coprime (n ^ 2 * k !) (p ^ 2)).2
      (Nat.Coprime.pow_right 2 (Nat.coprime_mul_iff_left.2 ⟨Nat.Coprime.pow_left 2 hcopn, hcopk⟩))
    simpa using h
  refine ⟨hunit, ?_⟩
  have hcong := ladderPoly_fullLayer_modEq hp hn hk hm
  have h := (ZMod.intCast_eq_intCast_iff _ _ (p ^ 2)).2 (by push_cast; exact hcong)
  push_cast at h
  calc (((ladderPoly n).eval (-(k : ℤ)) : ℤ) : ZMod (p ^ 2))
      = ((n : ZMod (p ^ 2)) ^ 2 * k !)⁻¹ * ((n : ZMod (p ^ 2)) ^ 2 * k ! *
          (((ladderPoly n).eval (-(k : ℤ)) : ℤ) : ZMod (p ^ 2))) := by
        rw [← mul_assoc, ZMod.inv_mul_of_unit _ hunit, one_mul]
    _ = _ := by rw [h]; ring

end Lemma71

end AlonTarsiOrders
