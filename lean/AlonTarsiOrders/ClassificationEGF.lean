/-
Copyright (c) 2026 Nils Juenemann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Nils Juenemann
-/
import Mathlib

/-!
# Exponential generating functions for weighted permutation sums

Generic exponential-generating-function tools for the proof of Theorem 5.5 of the paper
(Section 5.4).

For a commutative ring `A` and a cycle weight `w : ℕ → A`, the weight of a permutation is the
product of `w l` over its cycles of length `l`, fixed points counting as cycles of length `1`
(`permWeight`), and `permSum w N` is the sum of these weights over all permutations of `Fin N`.

## Main results

* `permSum_succ`: splitting off the cycle through a distinguished point,
  `permSum w (N + 1) = ∑ k ≤ N, N.descFactorial k * w (k + 1) * permSum w (N - k)`.
* `derivative_egf_permSum`, `constantCoeff_egf_permSum`: the exponential formula in
  differential form, `F' = (∑ w (k + 1) X ^ k) * F` and `F (0) = 1` for `F = egf (permSum w)`.
* `sum_perm_eq_permSum`: transport of the weighted sum along `V ≃ Fin N`.
* `eq_of_derivative_eq_mul`: uniqueness for the linear differential equation `F' = G * F`.
* `egf_mul`, `sum_powerset_eq_coeff_egf_mul`, `egf_sum_powerset`: products of exponential
  generating functions are binomial (subset) convolutions.
* `egf_pow`, `sum_support_eq_univ_one`, `sum_support_eq_univ_neg_one_pow`: the exponential
  generating function of `c ^ N`, and the (signed) counts of fixed-point-free permutations.

## Method

The recursion is proved through `Equiv.Perm.decomposeFin`, which inserts the new point `0` in
front of a point `p` of a permutation of `Fin N` (`insert_point`): this lengthens the cycle
through `p` by one. To keep track of the lengthened cycle, one sums over permutations with a
marked point whose cycle carries a second weight `v` (`markedWeight`, `markedSum`); the marked
sum satisfies a first-order recursion in `N` (`markedSum_succ`), solved in `markedSum_eq`.
-/

open Finset Equiv PowerSeries

namespace AlonTarsiOrders

namespace ClassificationEGF

variable {α : Type*} [Fintype α] [DecidableEq α]

/-- The length of the cycle of `σ` through `x` (equal to `1` if `x` is a fixed point). -/
def cycleLen (σ : Perm α) (x : α) : ℕ := #{y | σ.SameCycle x y}

/-- A fixed point lies on a cycle of length `1`. -/
theorem cycleLen_of_fixed {σ : Perm α} {x : α} (h : σ x = x) : cycleLen σ x = 1 := by
  rw [cycleLen, Finset.card_eq_one]
  refine ⟨x, ?_⟩
  ext y
  simp only [mem_filter, mem_univ, true_and, mem_singleton]
  exact ⟨fun hy => (hy.eq_of_left h).symm, fun hy => hy ▸ Perm.SameCycle.refl _ _⟩

/-- For a moved point, the cycle length is the size of the support of its cycle. -/
theorem cycleLen_of_not_fixed {σ : Perm α} {x : α} (h : σ x ≠ x) :
    cycleLen σ x = #(σ.cycleOf x).support := by
  rw [cycleLen]
  congr 1
  ext y
  simp only [mem_filter, mem_univ, true_and]
  rw [Perm.mem_support_cycleOf_iff, and_iff_left (Perm.mem_support.2 h)]

/-- Cycle lengths are invariant under conjugation. -/
theorem cycleLen_conj (σ τ : Perm α) (x : α) :
    cycleLen (τ * σ * τ⁻¹) (τ x) = cycleLen σ x := by
  rw [cycleLen, cycleLen]
  refine Finset.card_bij (fun y _ => τ⁻¹ y) ?_ ?_ ?_
  · intro y hy
    simp only [mem_filter, mem_univ, true_and, Perm.sameCycle_conj] at hy ⊢
    simpa using hy
  · intro a _ b _ h
    simpa using h
  · intro y hy
    refine ⟨τ y, ?_, by simp⟩
    simp only [mem_filter, mem_univ, true_and, Perm.sameCycle_conj] at hy ⊢
    simpa using hy

/-- The length of the cycle through `x` is a part of the cycle partition of `σ`. -/
theorem cycleLen_mem_parts (σ : Perm α) (x : α) : cycleLen σ x ∈ σ.partition.parts := by
  rw [Perm.parts_partition]
  by_cases h : σ x = x
  · rw [cycleLen_of_fixed h]
    refine Multiset.mem_add.2 (Or.inr (Multiset.mem_replicate.2 ⟨?_, rfl⟩))
    have : #σ.support < Fintype.card α :=
      Finset.card_lt_univ_of_notMem (Perm.notMem_support.2 h)
    omega
  · rw [cycleLen_of_not_fixed h, Perm.cycleType_def]
    exact Multiset.mem_add.2 (Or.inl (Multiset.mem_map.2
      ⟨σ.cycleOf x, Perm.cycleOf_mem_cycleFactorsFinset_iff.2 (Perm.mem_support.2 h), rfl⟩))

variable {A : Type*} [CommRing A]

/-- The weight of a permutation: the product of `w l` over its cycles of length `l`, where fixed
points count as cycles of length `1`. -/
def permWeight (w : ℕ → A) (σ : Perm α) : A :=
  (σ.cycleType.map w).prod * w 1 ^ (Fintype.card α - #σ.support)

/-- The weight is the product of `w` over the cycle partition. -/
theorem permWeight_eq_prod_parts (w : ℕ → A) (σ : Perm α) :
    permWeight w σ = (σ.partition.parts.map w).prod := by
  rw [permWeight, Perm.parts_partition, Multiset.map_add, Multiset.prod_add,
    Multiset.map_replicate, Multiset.prod_replicate]

/-- The weight of a permutation with a marked point `x`: the cycle through `x` gets the weight
`v`, all other cycles the weight `w`. -/
def markedWeight (w v : ℕ → A) (σ : Perm α) (x : α) : A :=
  v (cycleLen σ x) * ((σ.partition.parts.erase (cycleLen σ x)).map w).prod

/-- Marking a point with the same weight `v = w` gives back the weight. -/
theorem permWeight_eq_markedWeight (w : ℕ → A) (σ : Perm α) (x : α) :
    permWeight w σ = markedWeight w w σ x := by
  rw [permWeight_eq_prod_parts, markedWeight, ← Multiset.prod_cons, ← Multiset.map_cons,
    Multiset.cons_erase (cycleLen_mem_parts σ x)]

/-- The marked sum does not depend on the marked point. -/
theorem sum_markedWeight_eq (w v : ℕ → A) (x y : α) :
    ∑ σ : Perm α, markedWeight w v σ x = ∑ σ : Perm α, markedWeight w v σ y := by
  refine Fintype.sum_equiv (MulAut.conj (swap x y)).toEquiv _ _ fun σ => ?_
  have hpart : (swap x y * σ * (swap x y)⁻¹).partition = σ.partition :=
    ((Perm.partition_eq_of_isConj).1 (isConj_iff.2 ⟨swap x y, rfl⟩)).symm
  have hlen : cycleLen (swap x y * σ * (swap x y)⁻¹) y = cycleLen σ x := by
    have := cycleLen_conj σ (swap x y) x
    rwa [swap_apply_left] at this
  simp only [MulEquiv.toEquiv_eq_coe, MulEquiv.coe_toEquiv, MulAut.conj_apply, markedWeight,
    hpart, hlen]

/-- Inserting a fixed point `a` of `σ` into the cycle through `p` (in front of `p`) by
`swap a p * σ` lengthens that cycle by one. -/
theorem insert_point {σ : Perm α} {a p : α} (ha : σ a = a) (hp : p ≠ a) :
    cycleLen (swap a p * σ) a = cycleLen σ p + 1 ∧
      1 ::ₘ cycleLen σ p ::ₘ (swap a p * σ).partition.parts =
        (cycleLen σ p + 1) ::ₘ σ.partition.parts := by
  have hπa : (swap a p * σ) a = p := by simp [ha]
  by_cases hfix : σ p = p
  · have hd : Perm.Disjoint (swap a p) σ := by
      intro x
      by_cases hx : x = a
      · exact Or.inr (hx ▸ ha)
      by_cases hx' : x = p
      · exact Or.inr (hx' ▸ hfix)
      exact Or.inl (swap_apply_of_ne_of_ne hx hx')
    have hsw : (swap a p).IsCycle := Perm.isCycle_swap hp.symm
    have hct : (swap a p * σ).cycleType = {2} + σ.cycleType := by
      rw [hd.cycleType_mul, hsw.cycleType, Perm.card_support_swap hp.symm]
    have hsupp : #(swap a p * σ).support = 2 + #σ.support := by
      rw [hd.card_support_mul, Perm.card_support_swap hp.symm]
    have hle : #(swap a p * σ).support ≤ Fintype.card α := Finset.card_le_univ _
    have hlen : cycleLen (swap a p * σ) a = 2 := by
      rw [cycleLen_of_not_fixed (by rw [hπa]; exact hp), hd.cycleOf_mul_distrib,
        hsw.cycleOf_eq (by simpa using hp), (Perm.cycleOf_eq_one_iff σ).2 ha, mul_one,
        Perm.card_support_swap hp.symm]
    rw [cycleLen_of_fixed hfix, hlen]
    refine ⟨rfl, ?_⟩
    rw [Perm.parts_partition, Perm.parts_partition, hct, hsupp]
    obtain ⟨m, hm⟩ : ∃ m, Fintype.card α - #σ.support = m + 2 :=
      ⟨Fintype.card α - #σ.support - 2, by omega⟩
    have hm' : Fintype.card α - (2 + #σ.support) = m := by omega
    rw [hm, hm', Multiset.replicate_succ, Multiset.replicate_succ]
    simp only [← Multiset.singleton_add]
    abel
  · set π := swap a p * σ with hπ
    have hσpa : σ p ≠ a := fun h => hp (σ.injective (h.trans ha.symm))
    have hπp : π p = σ p := by
      rw [hπ, Perm.mul_apply, swap_apply_of_ne_of_ne hσpa hfix]
    have haπ : a ∈ π.support := Perm.mem_support.2 (by rw [hπa]; exact hp)
    set c := π.cycleOf a with hc
    have hcyc : c.IsCycle := Perm.isCycle_cycleOf π (by rw [hπa]; exact hp)
    have hca : c a = p := by rw [hc, Perm.cycleOf_apply_self, hπa]
    have hcp : c p = σ p := by
      rw [hc, ← hπa, Perm.SameCycle.cycleOf_apply (Perm.SameCycle.refl _ _).apply_right, hπa,
        hπp]
    have hg : (swap a p * c).IsCycle := by
      have := hcyc.swap_mul (x := a) (by rw [hca]; exact hp) (by rw [hca, hcp]; exact hσpa)
      rwa [hca] at this
    have hgsupp : (swap a p * c).support = c.support \ {a} := by
      have := Perm.support_swap_mul_eq c a (by rw [hca, hcp]; exact hσpa)
      rwa [hca] at this
    have hac : a ∈ c.support := Perm.mem_support.2 (by rw [hca]; exact hp)
    have hpc : p ∈ c.support := Perm.mem_support.2 (by rw [hcp]; exact hfix)
    set ρ := π * c⁻¹ with hρ
    have hdρc : Perm.Disjoint ρ c :=
      Perm.disjoint_mul_inv_of_mem_cycleFactorsFinset
        (Perm.cycleOf_mem_cycleFactorsFinset_iff.2 haπ)
    have hπρ : π = ρ * c := by rw [hρ, inv_mul_cancel_right]
    have hρa : ρ a = a := (hdρc a).resolve_right (Perm.mem_support.1 hac)
    have hρp : ρ p = p := (hdρc p).resolve_right (Perm.mem_support.1 hpc)
    have hσρ : σ = ρ * (swap a p * c) := by
      have h1 : σ = swap a p * π := by rw [hπ, ← mul_assoc, swap_mul_self, one_mul]
      have h2 : swap a p * ρ = ρ * swap a p := by
        rw [swap_mul_eq_mul_swap, Perm.inv_eq_iff_eq.2 hρa.symm,
          Perm.inv_eq_iff_eq.2 hρp.symm]
      rw [h1, hπρ, ← mul_assoc, h2, mul_assoc]
    have hdρg : Perm.Disjoint ρ (swap a p * c) :=
      hdρc.mono le_rfl (by rw [hgsupp]; exact Finset.sdiff_subset)
    have hgcard : #(swap a p * c).support + 1 = #c.support := by
      rw [hgsupp, Finset.card_sdiff_of_subset (Finset.singleton_subset_iff.2 hac),
        Finset.card_singleton]
      have := Finset.card_pos.2 ⟨a, hac⟩
      omega
    have hlenσ : cycleLen σ p = #(swap a p * c).support := by
      rw [cycleLen_of_not_fixed hfix]
      conv_lhs => rw [hσρ]
      rw [hdρg.cycleOf_mul_distrib, (Perm.cycleOf_eq_one_iff ρ).2 hρp, one_mul,
        hg.cycleOf_eq]
      rw [← Perm.mem_support, hgsupp]
      simp [hpc, hp]
    have hlenπ : cycleLen π a = #c.support := by
      rw [cycleLen_of_not_fixed (Perm.mem_support.1 haπ)]
    rw [hlenσ, hlenπ, ← hgcard]
    refine ⟨rfl, ?_⟩
    have hctσ : σ.cycleType = ρ.cycleType + {#(swap a p * c).support} := by
      conv_lhs => rw [hσρ]
      rw [hdρg.cycleType_mul, hg.cycleType]
    have hctπ : π.cycleType = ρ.cycleType + {#c.support} := by
      rw [hπρ, hdρc.cycleType_mul, hcyc.cycleType]
    have hsσ : #σ.support = #ρ.support + #(swap a p * c).support := by
      conv_lhs => rw [hσρ]
      rw [hdρg.card_support_mul]
    have hsπ : #π.support = #ρ.support + #c.support := by
      rw [hπρ, hdρc.card_support_mul]
    have hle : #π.support ≤ Fintype.card α := Finset.card_le_univ _
    rw [Perm.parts_partition, Perm.parts_partition, hctσ, hctπ, hsσ, hsπ, ← hgcard]
    obtain ⟨m, hm⟩ : ∃ m, Fintype.card α - (#ρ.support + #(swap a p * c).support) = m + 1 :=
      ⟨Fintype.card α - (#ρ.support + #(swap a p * c).support) - 1, by omega⟩
    have hm' : Fintype.card α - (#ρ.support + (#(swap a p * c).support + 1)) = m := by omega
    rw [hm, hm', Multiset.replicate_succ]
    simp only [← Multiset.singleton_add]
    abel

/-- Cycle lengths are invariant under `Equiv.Perm.extendDomain`. -/
theorem cycleLen_extendDomain {β : Type*} [Fintype β] [DecidableEq β] {q : β → Prop}
    [DecidablePred q] (f : α ≃ Subtype q) (g : Perm α) (x : α) :
    cycleLen (g.extendDomain f) (f x) = cycleLen g x := by
  rw [cycleLen, cycleLen]
  symm
  refine Finset.card_bij (fun y _ => (f y : β)) ?_ ?_ ?_
  · intro y hy
    simp only [mem_filter, mem_univ, true_and] at hy ⊢
    exact Perm.sameCycle_extendDomain.2 hy
  · intro a _ b _ h
    exact f.injective (Subtype.ext h)
  · intro b hb
    simp only [mem_filter, mem_univ, true_and] at hb
    by_cases hqb : q b
    · refine ⟨f.symm ⟨b, hqb⟩, ?_, by simp⟩
      simp only [mem_filter, mem_univ, true_and]
      have hb' : (f (f.symm ⟨b, hqb⟩) : β) = b := by simp
      rw [← hb'] at hb
      exact Perm.sameCycle_extendDomain.1 hb
    · have hfix : g.extendDomain f b = b := Perm.extendDomain_apply_not_subtype _ _ hqb
      have := (hb.symm.eq_of_left hfix)
      exact absurd (this ▸ (f x).2) hqb

/-- `Equiv.Perm.decomposeFin.symm (0, σ)` is the extension of `σ` fixing `0`. -/
theorem decomposeFin_symm_zero {N : ℕ} (σ : Perm (Fin N)) :
    Perm.decomposeFin.symm (0, σ) = σ.extendDomain (finSuccAboveEquiv 0) := by
  ext x
  refine Fin.cases ?_ (fun i => ?_) x
  · rw [Perm.decomposeFin_symm_apply_zero, Perm.extendDomain_apply_not_subtype]
    simp
  · have : i.succ = ((finSuccAboveEquiv (0 : Fin (N + 1)) i : Fin (N + 1))) := by
      simp [finSuccAboveEquiv_apply]
    rw [Perm.decomposeFin_symm_apply_succ, swap_self, refl_apply, this,
      Perm.extendDomain_apply_image]
    simp [finSuccAboveEquiv_apply]

/-- `Equiv.Perm.decomposeFin.symm (p, σ)` inserts `0` in front of `p` into the extension of
`σ`. -/
theorem decomposeFin_symm_eq_swap_mul {N : ℕ} (p : Fin (N + 1)) (σ : Perm (Fin N)) :
    Perm.decomposeFin.symm (p, σ) = swap 0 p * Perm.decomposeFin.symm (0, σ) := by
  ext x
  refine Fin.cases ?_ (fun i => ?_) x <;> simp

/-- Extending by the fixed point `0` adds a part `1` to the cycle partition. -/
theorem parts_decomposeFin_symm_zero {N : ℕ} (σ : Perm (Fin N)) :
    (Perm.decomposeFin.symm (0, σ)).partition.parts = 1 ::ₘ σ.partition.parts := by
  rw [decomposeFin_symm_zero, Perm.parts_partition, Perm.parts_partition,
    Perm.cycleType_extendDomain, Perm.card_support_extend_domain, Fintype.card_fin,
    Fintype.card_fin]
  have : #σ.support ≤ N := (Finset.card_le_univ _).trans (Fintype.card_fin N).le
  rw [show N + 1 - #σ.support = (N - #σ.support) + 1 by omega, Multiset.replicate_succ,
    Multiset.add_cons]

/-- Extending by the fixed point `0` keeps the cycle lengths of the old points. -/
theorem cycleLen_decomposeFin_symm_zero_succ {N : ℕ} (σ : Perm (Fin N)) (i : Fin N) :
    cycleLen (Perm.decomposeFin.symm (0, σ)) i.succ = cycleLen σ i := by
  have : i.succ = ((finSuccAboveEquiv (0 : Fin (N + 1)) i : Fin (N + 1))) := by
    simp [finSuccAboveEquiv_apply]
  rw [decomposeFin_symm_zero, this, cycleLen_extendDomain]

/-- The marked weight after inserting the new point `0` into the cycle through `i.succ`. -/
theorem markedWeight_decomposeFin_symm_succ (w v : ℕ → A) {N : ℕ} (σ : Perm (Fin N))
    (i : Fin N) :
    markedWeight w v (Perm.decomposeFin.symm (i.succ, σ)) 0 =
      markedWeight w (fun l => v (l + 1)) σ i := by
  have h0 : Perm.decomposeFin.symm (0, σ) 0 = 0 := by simp
  obtain ⟨hlen, hparts⟩ := insert_point h0 (Fin.succ_ne_zero i)
  rw [← decomposeFin_symm_eq_swap_mul, cycleLen_decomposeFin_symm_zero_succ] at hlen hparts
  rw [parts_decomposeFin_symm_zero, Multiset.cons_swap (cycleLen σ i + 1),
    Multiset.cons_inj_right] at hparts
  set L := cycleLen σ i
  have h1 := congrArg (fun m => Multiset.erase m (L + 1)) hparts
  simp only [Multiset.erase_cons_head] at h1
  rw [Multiset.erase_cons_tail _ (by omega)] at h1
  rw [markedWeight, markedWeight, hlen, ← h1, Multiset.erase_cons_head]

/-- The marked weight when the new point `0` is a fixed point. -/
theorem markedWeight_decomposeFin_symm_zero (w v : ℕ → A) {N : ℕ} (σ : Perm (Fin N)) :
    markedWeight w v (Perm.decomposeFin.symm (0, σ)) 0 = v 1 * permWeight w σ := by
  rw [markedWeight, cycleLen_of_fixed (by simp), parts_decomposeFin_symm_zero,
    Multiset.erase_cons_head, permWeight_eq_prod_parts]

/-- The weighted permutation sum `∑ π : Perm (Fin N), permWeight w π`. -/
def permSum (w : ℕ → A) (N : ℕ) : A := ∑ π : Perm (Fin N), permWeight w π

/-- The marked sum over permutations of `Fin (N + 1)`, with the point `0` marked. -/
def markedSum (w v : ℕ → A) (N : ℕ) : A :=
  ∑ π : Perm (Fin (N + 1)), markedWeight w v π 0

/-- Recursion for the marked sum, by the position of the new point `0`. -/
theorem markedSum_succ (w v : ℕ → A) (N : ℕ) :
    markedSum w v N = v 1 * permSum w N +
      N * markedSum w (fun l => v (l + 1)) (N - 1) := by
  rw [markedSum, ← Perm.decomposeFin.symm.sum_comp, Fintype.sum_prod_type, Fin.sum_univ_succ]
  simp only [markedWeight_decomposeFin_symm_zero, markedWeight_decomposeFin_symm_succ]
  rw [← Finset.mul_sum, permSum]
  congr 1
  rcases N with _ | M
  · simp
  · rw [Finset.sum_congr rfl fun i _ => sum_markedWeight_eq w (fun l => v (l + 1)) i 0,
      Finset.sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]
    rfl

/-- Closed form of the marked sum: the marked cycle has length `k + 1`. -/
theorem markedSum_eq (w v : ℕ → A) (N : ℕ) :
    markedSum w v N =
      ∑ k ∈ range (N + 1), (N.descFactorial k : A) * v (k + 1) * permSum w (N - k) := by
  induction N generalizing v with
  | zero =>
    rw [markedSum_succ]
    simp
  | succ M ih =>
    rw [markedSum_succ, Nat.add_sub_cancel, ih, Finset.sum_range_succ' _ (M + 1), Finset.mul_sum]
    simp only [Nat.succ_descFactorial_succ, Nat.descFactorial_zero, Nat.cast_mul, Nat.cast_one,
      Nat.sub_zero, Nat.add_sub_add_right, zero_add]
    rw [add_comm]
    congr 1
    · refine Finset.sum_congr rfl fun k _ => ?_
      push_cast
      ring_nf
    · ring

/-- The weighted sum on `N + 1` points is the marked sum with `v = w`. -/
theorem permSum_succ_eq_markedSum (w : ℕ → A) (N : ℕ) : permSum w (N + 1) = markedSum w w N :=
  Finset.sum_congr rfl fun σ _ => permWeight_eq_markedWeight w σ 0

/-- **Recursion for weighted permutation sums.** Splitting off the cycle through a distinguished
point, of length `k + 1`, gives
`permSum w (N + 1) = ∑ k ≤ N, N.descFactorial k * w (k + 1) * permSum w (N - k)`. -/
theorem permSum_succ (w : ℕ → A) (N : ℕ) :
    permSum w (N + 1) =
      ∑ k ∈ range (N + 1), (N.descFactorial k : A) * w (k + 1) * permSum w (N - k) := by
  rw [permSum_succ_eq_markedSum, markedSum_eq]

/-- The empty permutation has weight `1`. -/
theorem permSum_zero (w : ℕ → A) : permSum w 0 = 1 := by
  simp [permSum, permWeight]

/-- The weight of a permutation of `Fin N` in the form used in the paper. -/
theorem permWeight_fin (w : ℕ → A) {N : ℕ} (π : Perm (Fin N)) :
    permWeight w π = (π.cycleType.map w).prod * w 1 ^ (N - #π.support) := by
  rw [permWeight, Fintype.card_fin]

/-- Cycle type and support size are invariant under relabelling by an equivalence. -/
theorem cycleType_permCongr {β : Type*} [Fintype β] [DecidableEq β] (e : α ≃ β)
    (π : Perm α) :
    (e.permCongr π).cycleType = π.cycleType ∧ #(e.permCongr π).support = #π.support := by
  let f : α ≃ {_b : β // True} := e.trans (Equiv.subtypeUnivEquiv fun _ => trivial).symm
  have h : e.permCongr π = π.extendDomain f := by
    ext x
    rw [Perm.extendDomain_apply_subtype _ _ trivial]
    simp [f, Equiv.permCongr_apply]
  rw [h]
  exact ⟨Perm.cycleType_extendDomain f, Perm.card_support_extend_domain f⟩

/-- **Transport.** For a finite type `V` with an equivalence `V ≃ Fin N`, the weighted sum over
the permutations of `V` equals `permSum w N` (cycle types are invariant under relabelling). -/
theorem sum_perm_eq_permSum {V : Type*} [Fintype V] [DecidableEq V] {N : ℕ} (e : V ≃ Fin N)
    (w : ℕ → A) :
    ∑ π : Perm V, (π.cycleType.map w).prod * w 1 ^ (N - #π.support) = permSum w N := by
  rw [permSum]
  refine Fintype.sum_equiv e.permCongr _ _ fun π => ?_
  obtain ⟨h1, h2⟩ := cycleType_permCongr e π
  rw [permWeight_fin, h1, h2]

section EGF

variable [Algebra ℚ A]

/-- The exponential generating function `∑ a N * X ^ N / N!` of a sequence `a : ℕ → A`. -/
noncomputable def egf (a : ℕ → A) : A⟦X⟧ :=
  PowerSeries.mk fun N => (N.factorial : ℚ)⁻¹ • a N

/-- Coefficients of `egf a`. -/
theorem coeff_egf (a : ℕ → A) (N : ℕ) : coeff N (egf a) = (N.factorial : ℚ)⁻¹ • a N :=
  coeff_mk _ _

/-- Multiplication by a natural number is scalar multiplication by its rational cast. -/
theorem natCast_mul_eq_smul (n : ℕ) (x : A) : (n : A) * x = (n : ℚ) • x := by
  rw [Nat.cast_smul_eq_nsmul, nsmul_eq_mul]

/-- `N.descFactorial k / N! = 1 / (N - k)!`. -/
theorem inv_factorial_smul_descFactorial {N k : ℕ} (hk : k ≤ N) (x : A) :
    (N.factorial : ℚ)⁻¹ • ((N.descFactorial k : A) * x) =
      ((N - k).factorial : ℚ)⁻¹ • x := by
  rw [natCast_mul_eq_smul, smul_smul]
  congr 1
  have h := Nat.factorial_mul_descFactorial hk
  have h1 : ((N - k).factorial : ℚ) ≠ 0 := by positivity
  have h2 : (N.factorial : ℚ) ≠ 0 := by positivity
  field_simp
  rw [mul_comm]
  exact_mod_cast h

/-- **Exponential formula, differential form.** The exponential generating function `F` of
`permSum w` satisfies `F' = (∑ w (k + 1) X ^ k) * F`. -/
theorem derivative_egf_permSum (w : ℕ → A) :
    d⁄dX (egf (permSum w)) = PowerSeries.mk (fun k => w (k + 1)) * egf (permSum w) := by
  ext N
  rw [coeff_derivative, coeff_egf, coeff_mul, permSum_succ,
    Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk, mul_comm, ← Nat.cast_succ,
    natCast_mul_eq_smul, smul_smul]
  have hN : ((N + 1 : ℕ) : ℚ) * ((N + 1).factorial : ℚ)⁻¹ = (N.factorial : ℚ)⁻¹ := by
    rw [Nat.factorial_succ, Nat.cast_mul]
    have : ((N + 1 : ℕ) : ℚ) ≠ 0 := by positivity
    field_simp
  rw [hN, Finset.smul_sum]
  refine Finset.sum_congr rfl fun k hk => ?_
  have hk' : k ≤ N := Nat.lt_succ_iff.1 (Finset.mem_range.1 hk)
  rw [coeff_mk, coeff_egf, mul_comm (N.descFactorial k : A), mul_assoc, mul_left_comm,
    mul_smul_comm, inv_factorial_smul_descFactorial hk']

theorem constantCoeff_egf_permSum (w : ℕ → A) : constantCoeff (egf (permSum w)) = 1 := by
  rw [← coeff_zero_eq_constantCoeff_apply, coeff_egf, permSum_zero]
  simp

/-- **Uniqueness for the linear differential equation `F' = G * F`.** Over a commutative
`ℚ`-algebra, two solutions with the same constant coefficient coincide. -/
theorem eq_of_derivative_eq_mul {F H G : A⟦X⟧} (hF : d⁄dX F = G * F) (hH : d⁄dX H = G * H)
    (h0 : constantCoeff F = constantCoeff H) : F = H := by
  have hD : d⁄dX (F - H) = G * (F - H) := by rw [map_sub, hF, hH, mul_sub]
  have key : ∀ n, coeff n (F - H) = 0 := by
    intro n
    induction n using Nat.strong_induction_on with
    | _ n ih =>
      rcases n with _ | m
      · rw [coeff_zero_eq_constantCoeff_apply, map_sub, h0, sub_self]
      · have h := congrArg (coeff m) hD
        rw [coeff_derivative, coeff_mul] at h
        have hsum : ∑ p ∈ antidiagonal m, coeff p.1 G * coeff p.2 (F - H) = 0 := by
          refine Finset.sum_eq_zero fun q hq => ?_
          have : q.2 < m + 1 := by
            have := Finset.HasAntidiagonal.mem_antidiagonal.1 hq
            omega
          rw [ih q.2 this, mul_zero]
        rw [hsum, mul_comm, ← Nat.cast_succ, natCast_mul_eq_smul] at h
        have hm : ((m + 1 : ℕ) : ℚ) ≠ 0 := by positivity
        calc coeff (m + 1) (F - H)
            = ((m + 1 : ℕ) : ℚ)⁻¹ • (((m + 1 : ℕ) : ℚ) • coeff (m + 1) (F - H)) := by
              rw [smul_smul, inv_mul_cancel₀ hm, one_smul]
          _ = 0 := by rw [h, smul_zero]
  ext n
  have := key n
  rwa [map_sub, sub_eq_zero] at this

/-- **Products of exponential generating functions** are binomial convolutions. -/
theorem egf_mul (f g : ℕ → A) :
    egf f * egf g =
      egf (fun N => ∑ m ∈ range (N + 1), (N.choose m : A) * f m * g (N - m)) := by
  ext N
  rw [coeff_egf, coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk, Finset.smul_sum]
  refine Finset.sum_congr rfl fun m hm => ?_
  have hm' : m ≤ N := Nat.lt_succ_iff.1 (Finset.mem_range.1 hm)
  rw [coeff_egf, coeff_egf, smul_mul_smul_comm, mul_assoc, natCast_mul_eq_smul, smul_smul]
  congr 1
  have h := Nat.choose_mul_factorial_mul_factorial hm'
  have h1 : (m.factorial : ℚ) ≠ 0 := by positivity
  have h2 : ((N - m).factorial : ℚ) ≠ 0 := by positivity
  have h3 : (N.factorial : ℚ) ≠ 0 := by positivity
  field_simp
  rw [← h]
  push_cast
  ring

/-- The `N`-th coefficient of a product of exponential generating functions, times `N!`. -/
theorem coeff_egf_mul (f g : ℕ → A) (N : ℕ) :
    (N.factorial : ℚ) • coeff N (egf f * egf g) =
      ∑ m ∈ range (N + 1), (N.choose m : A) * f m * g (N - m) := by
  rw [egf_mul, coeff_egf, smul_smul, mul_inv_cancel₀ (by positivity), one_smul]

/-- **Binomial convolution over subsets.** For a finite set `s` with `N = #s` elements,
`∑ U ⊆ s, f #U * g #(s \ U) = N! • [X ^ N] (egf f * egf g)`. -/
theorem sum_powerset_eq_coeff_egf_mul {V : Type*} [DecidableEq V] (s : Finset V)
    (f g : ℕ → A) :
    ∑ U ∈ s.powerset, f #U * g #(s \ U) =
      ((#s).factorial : ℚ) • coeff (#s) (egf f * egf g) := by
  rw [coeff_egf_mul]
  rw [Finset.sum_congr rfl fun U hU => by
    rw [Finset.card_sdiff_of_subset (Finset.mem_powerset.1 hU)]]
  rw [Finset.sum_powerset_apply_card (fun m => f m * g (#s - m))]
  refine Finset.sum_congr rfl fun m _ => ?_
  rw [nsmul_eq_mul, mul_assoc]

/-- The binomial convolution over all subsets of a finite type `V` with `N` elements. -/
theorem sum_powerset_univ_eq_coeff_egf_mul {V : Type*} [Fintype V] [DecidableEq V]
    (f g : ℕ → A) :
    ∑ U ∈ (univ : Finset V).powerset, f #U * g #(univ \ U) =
      ((Fintype.card V).factorial : ℚ) • coeff (Fintype.card V) (egf f * egf g) := by
  rw [sum_powerset_eq_coeff_egf_mul, card_univ]

/-- The exponential generating function of the subset convolution
`N ↦ ∑ U ⊆ Fin N, f #U * g #Uᶜ` is `egf f * egf g`. -/
theorem egf_sum_powerset (f g : ℕ → A) :
    egf (fun N => ∑ U ∈ (univ : Finset (Fin N)).powerset, f #U * g #(univ \ U)) =
      egf f * egf g := by
  ext N
  rw [coeff_egf, sum_powerset_univ_eq_coeff_egf_mul, Fintype.card_fin, smul_smul,
    inv_mul_cancel₀ (by positivity), one_smul]

/-- The exponential generating function of `c ^ N` is `exp (c X)`. -/
theorem egf_pow (c : A) : egf (fun N => c ^ N) = rescale c (exp A) := by
  ext N
  rw [coeff_egf, coeff_rescale, coeff_exp, Algebra.smul_def, one_div, mul_comm]

end EGF

/-- The number of fixed-point-free permutations of `Fin N` is the derangement number. -/
theorem sum_support_eq_univ_one (N : ℕ) :
    ∑ π : Perm (Fin N) with π.support = univ, (1 : ℚ) = numDerangements N := by
  rw [Finset.sum_const, nsmul_eq_mul, mul_one, ← card_derangements_fin_eq_numDerangements,
    ← Fintype.card_coe]
  congr 1
  refine Fintype.card_congr (Equiv.subtypeEquivRight fun π => ?_)
  simp only [mem_filter, mem_univ, true_and, Finset.eq_univ_iff_forall, Perm.mem_support]
  rfl

/-- The cycle weight `0` for fixed points and `-1` for longer cycles. -/
def derangementWeight (l : ℕ) : ℚ := if l = 1 then 0 else -1

/-- With `derangementWeight`, only fixed-point-free permutations survive, with the sign
`(-1) ^ (number of cycles)`. -/
theorem permWeight_derangementWeight {N : ℕ} (π : Perm (Fin N)) :
    permWeight derangementWeight π =
      if π.support = univ then (-1) ^ Multiset.card π.cycleType else 0 := by
  rw [permWeight_fin]
  have hmap : π.cycleType.map derangementWeight = π.cycleType.map fun _ => (-1 : ℚ) :=
    Multiset.map_congr rfl fun l hl => by
      have := Perm.two_le_of_mem_cycleType hl
      simp only [derangementWeight]
      rw [ite_eq_right_iff.2 (fun h => by omega)]
  rw [hmap, Multiset.map_const', Multiset.prod_replicate]
  split_ifs with h
  · rw [h, card_univ, Fintype.card_fin, Nat.sub_self, pow_zero, mul_one]
  · have : #π.support < N := by
      have := Finset.card_lt_card (Finset.ssubset_iff_subset_ne.2 ⟨Finset.subset_univ _, h⟩)
      rwa [card_univ, Fintype.card_fin] at this
    rw [show derangementWeight 1 = 0 from rfl, zero_pow (by omega), mul_zero]

/-- The telescoping sum `∑ k < n, (1 - k) / k! = n / n!`. -/
theorem sum_range_inv_factorial_mul (n : ℕ) :
    ∑ k ∈ range n, ((k.factorial : ℚ))⁻¹ * (1 - k) = n * (n.factorial : ℚ)⁻¹ := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_range_succ, ih, Nat.factorial_succ]
    push_cast
    have : (n.factorial : ℚ) ≠ 0 := by positivity
    field_simp
    ring

/-- `permSum derangementWeight N = 1 - N`, from the exponential formula: the exponential
generating function is `(1 - X) exp X`. -/
theorem permSum_derangementWeight (N : ℕ) : permSum derangementWeight N = 1 - N := by
  have hode : d⁄dX (egf fun n => (1 - n : ℚ)) =
      PowerSeries.mk (fun k => derangementWeight (k + 1)) * egf fun n => (1 - n : ℚ) := by
    ext n
    rw [coeff_derivative, coeff_egf, coeff_mul, ← Finset.Nat.sum_antidiagonal_swap]
    simp only [Prod.fst_swap, Prod.snd_swap]
    rw [Finset.Nat.sum_antidiagonal_eq_sum_range_succ (fun i j =>
        coeff j (PowerSeries.mk fun k => derangementWeight (k + 1)) *
          coeff i (egf fun n => (1 - n : ℚ))), Finset.sum_range_succ]
    simp only [coeff_mk, coeff_egf, Nat.sub_self, zero_add, smul_eq_mul]
    rw [show derangementWeight 1 = 0 from rfl, zero_mul, add_zero]
    rw [Finset.sum_congr rfl fun k hk => by
      rw [show derangementWeight (n - k + 1) = -1 by
        have := Finset.mem_range.1 hk
        simp only [derangementWeight, ite_eq_right_iff]
        omega]]
    simp only [neg_one_mul, Finset.sum_neg_distrib]
    rw [sum_range_inv_factorial_mul, Nat.factorial_succ]
    push_cast
    have : (n.factorial : ℚ) ≠ 0 := by positivity
    field_simp
    ring
  have h := eq_of_derivative_eq_mul (derivative_egf_permSum derangementWeight) hode
    (by rw [constantCoeff_egf_permSum, ← coeff_zero_eq_constantCoeff_apply, coeff_egf]; simp)
  have h' := congrArg (coeff N) h
  rw [coeff_egf, coeff_egf, smul_eq_mul, smul_eq_mul] at h'
  have : (N.factorial : ℚ)⁻¹ ≠ 0 := by positivity
  exact mul_left_cancel₀ this h'

/-- Signed count of fixed-point-free permutations: `∑ (-1) ^ (number of cycles) = 1 - N`. -/
theorem sum_support_eq_univ_neg_one_pow (N : ℕ) :
    ∑ π : Perm (Fin N) with π.support = univ, (-1 : ℚ) ^ Multiset.card π.cycleType =
      1 - N := by
  rw [← permSum_derangementWeight, permSum, Finset.sum_filter]
  exact Finset.sum_congr rfl fun π _ => (permWeight_derangementWeight π).symm

end ClassificationEGF

end AlonTarsiOrders
