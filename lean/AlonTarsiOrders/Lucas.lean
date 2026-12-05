/-
Copyright (c) 2026 Nils Juenemann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Nils Juenemann
-/
import AlonTarsiOrders.CircuitPolynomial

/-!
# The Lucas congruence modulo `p`

This file proves Theorem 3.1 of the paper "The Alon-Tarsi conjecture at orders 26, 94 and 118":
for a prime `p` and `m ≥ 0`, coefficientwise modulo `p`,
`J_{p+m}(t) ≡ J_p(t + m) J_m(t) (t ^ p - t) ^ m`, and `J_p(t) ≡ Z(t) = ∑_τ ∏_C f(V_C)`, where `τ`
runs over the permutations of `ZMod p`, `C` over the cycles of `τ`, `V_C` is the sum of the
elements of `C`, and `f(V) = t ^ p` if `V = 0` and `f(V) = t` otherwise. Congruences of integer
polynomials are stated as equalities in `(ZMod p)[X]` after `Polynomial.map (Int.castRingHom _)`.

## Proof

The vertex set is `ZMod p ⊕ M` with `|M| = m`, and the arcs are written in coordinates
(`LucasArc`) in which the rotation `b ↦ b + 1` of `ZMod p` acts by translation.

1. The rotation has order `p` and acts on transition systems by conjugation, preserving the number
   of cycles, so modulo `p` only the transition systems commuting with it count
   (`map_circuitPoly_eq_sum_commute`, via `Equiv.Perm.card_fixedPoints_modEq`).
2. A transition system commuting with the rotation is a `lucasSystem p M Φ κ π`, built from a
   transition system `Φ` of `K°_m`, shifts `κ : M → ZMod p` and a permutation `π` of the classes
   `ZMod p ⊕ M` (`exists_eq_lucasSystem`, `sum_commute_lucasGraph`).
3. Its part outside `M × M` is a skew product over `ZMod p`. A cycle of the base permutation with
   total displacement `V` lifts to `p` cycles if `V = 0` and to one cycle otherwise
   (`numCycles_skew`); passages through `M` are contracted by `sum_cycleSets_insertOut`.
4. Summing over `κ`, a cycle of `π` with `k ≥ 1` points of `M` contributes `p ^ (k - 1) (t ^ p - t)`
   (`sum_shifts_prod_cycleSets`, `sum_shifts_prod_cycleSets_charP`).
5. The surviving permutations, in which the points of `M` lie in different cycles, are compared
   with `Z(t + m)` by splitting cycle sums along subsets (`sum_prod_cycleSets_add`) and the rising
   factorial identity `∑_σ m ^ c(σ) = m (m + 1) ⋯ (m + n - 1)` together with its marked version
   (`sum_prod_markWeight`, `sum_prod_markedWeight`); finally `(t + m) ^ p ≡ t ^ p + m`
   (`lucasWeight_comp`).

Cycles of a permutation are handled as finsets (`cycleSet`, `cycleSets`), with
`numCycles_eq_card_cycleSets` linking them to `numCycles`.

## Main results

* `AlonTarsiOrders.circuitPolyLoops_add_modEq`: Theorem 3.1,
  `J_{p+m} ≡ J_p(t + m) J_m(t) (t ^ p - t) ^ m (mod p)`.
* `AlonTarsiOrders.map_circuitPolyLoops_prime`: Theorem 3.1, second statement, `J_p ≡ Z (mod p)`,
  with `Z = lucasZ p`.
* `AlonTarsiOrders.map_circuitPolyLoops_add_card`: the intermediate form
  `J_{p+m} ≡ J_m (t ^ p - t) ^ m ∑_τ ∏_C (f(V_C) + m)`.
-/

namespace AlonTarsiOrders

open Finset Polynomial Equiv

/-! ### Cycles of a permutation as finsets -/

section CycleSets

variable {α : Type*} [Fintype α] [DecidableEq α]

/-- The cycle of `σ` through `x`, as a finset. -/
def cycleSet (σ : Perm α) (x : α) : Finset α := {y | σ.SameCycle x y}

/-- The cycles of `σ` (fixed points included), as a finset of finsets. -/
def cycleSets (σ : Perm α) : Finset (Finset α) := univ.image (cycleSet σ)

variable {σ : Perm α} {x y : α} {C : Finset α}

/-- Membership in a cycle set. -/
@[simp]
theorem mem_cycleSet : y ∈ cycleSet σ x ↔ σ.SameCycle x y := by simp [cycleSet]

/-- Every point lies in its own cycle. -/
theorem self_mem_cycleSet (σ : Perm α) (x : α) : x ∈ cycleSet σ x :=
  mem_cycleSet.2 (Perm.SameCycle.refl _ _)

/-- Two points have the same cycle set if and only if they lie in the same cycle. -/
theorem cycleSet_eq_iff : cycleSet σ x = cycleSet σ y ↔ σ.SameCycle x y := by
  constructor
  · intro h
    have := self_mem_cycleSet σ y
    rw [← h, mem_cycleSet] at this
    exact this
  · intro h
    ext z
    simp only [mem_cycleSet]
    exact ⟨fun h' => h.symm.trans h', fun h' => h.trans h'⟩

/-- The cycle through `x` is one of the cycles. -/
theorem cycleSet_mem_cycleSets (σ : Perm α) (x : α) : cycleSet σ x ∈ cycleSets σ :=
  mem_image_of_mem _ (mem_univ x)

/-- The cycles are the cycle sets of the points. -/
theorem mem_cycleSets : C ∈ cycleSets σ ↔ ∃ x, cycleSet σ x = C := by simp [cycleSets]

/-- A cycle is the cycle set of each of its points. -/
theorem eq_cycleSet_of_mem (hC : C ∈ cycleSets σ) (hx : x ∈ C) : C = cycleSet σ x := by
  obtain ⟨y, rfl⟩ := mem_cycleSets.1 hC
  exact cycleSet_eq_iff.2 (mem_cycleSet.1 hx)

/-- Cycles are nonempty. -/
theorem nonempty_of_mem_cycleSets (hC : C ∈ cycleSets σ) : C.Nonempty := by
  obtain ⟨y, rfl⟩ := mem_cycleSets.1 hC
  exact ⟨y, self_mem_cycleSet σ y⟩

/-- The number of cycles is the number of cycle sets. -/
theorem numCycles_eq_card_cycleSets (σ : Perm α) : numCycles σ = #(cycleSets σ) := by
  let F : Quotient (Perm.SameCycle.setoid σ) → cycleSets σ :=
    Quotient.lift (fun x => ⟨cycleSet σ x, cycleSet_mem_cycleSets σ x⟩)
      (fun x y h => Subtype.ext (cycleSet_eq_iff.2 h))
  have hF : Function.Bijective F := by
    constructor
    · intro a b h
      induction a using Quotient.inductionOn
      induction b using Quotient.inductionOn
      exact Quotient.sound (cycleSet_eq_iff.1 (congrArg Subtype.val h))
    · rintro ⟨C, hC⟩
      obtain ⟨x, rfl⟩ := mem_cycleSets.1 hC
      exact ⟨Quotient.mk _ x, rfl⟩
  rw [numCycles, Nat.card_congr (Equiv.ofBijective F hF), Nat.card_eq_fintype_card,
    Fintype.card_coe]

/-- The cycles of a permutation are pairwise disjoint. -/
theorem pairwiseDisjoint_cycleSets (σ : Perm α) :
    (cycleSets σ : Set (Finset α)).PairwiseDisjoint id := by
  intro C hC D hD hCD
  rw [Function.onFun, id, id, Finset.disjoint_left]
  intro x hxC hxD
  exact hCD ((eq_cycleSet_of_mem hC hxC).trans (eq_cycleSet_of_mem hD hxD).symm)

/-- The cycles of a permutation cover everything. -/
theorem biUnion_cycleSets (σ : Perm α) : (cycleSets σ).biUnion id = univ := by
  ext x
  simp only [mem_biUnion, id, mem_univ, iff_true]
  exact ⟨_, cycleSet_mem_cycleSets σ x, self_mem_cycleSet σ x⟩

/-- Summing over the cycles and then over their elements is summing over everything. -/
theorem sum_cycleSets_sum {M : Type*} [AddCommMonoid M] (σ : Perm α) (g : α → M) :
    ∑ C ∈ cycleSets σ, ∑ x ∈ C, g x = ∑ x, g x := by
  have := sum_biUnion (f := g) (pairwiseDisjoint_cycleSets σ)
  rw [biUnion_cycleSets] at this
  exact this.symm

end CycleSets

/-! ### Transport and splitting of cycle sums -/

section Split

variable {β β' : Type*} [Fintype β] [DecidableEq β] [Fintype β'] [DecidableEq β']

/-- Transporting a permutation along a bijection transports its cycles. -/
theorem cycleSet_permCongr (e : β ≃ β') (σ : Perm β) (x : β) :
    cycleSet (e.permCongr σ) (e x) = (cycleSet σ x).map e.toEmbedding := by
  ext y
  obtain ⟨z, rfl⟩ := e.surjective y
  simp only [mem_cycleSet, mem_map_equiv, Equiv.symm_apply_apply, sameCycle_permCongr]

/-- The cycles of a transported permutation are the transported cycles. -/
theorem cycleSets_permCongr (e : β ≃ β') (σ : Perm β) :
    cycleSets (e.permCongr σ) = (cycleSets σ).image (Finset.map e.toEmbedding) := by
  ext D
  simp only [mem_cycleSets, mem_image]
  constructor
  · rintro ⟨y, rfl⟩
    obtain ⟨x, rfl⟩ := e.surjective y
    exact ⟨_, ⟨x, rfl⟩, (cycleSet_permCongr e σ x).symm⟩
  · rintro ⟨C, ⟨x, rfl⟩, rfl⟩
    exact ⟨e x, cycleSet_permCongr e σ x⟩

/-- Cycle sums are invariant under relabelling the points. -/
theorem sum_prod_cycleSets_equiv {R : Type*} [CommSemiring R] (e : β ≃ β') (F : Finset β' → R) :
    ∑ σ : Perm β', ∏ C ∈ cycleSets σ, F C =
      ∑ σ : Perm β, ∏ C ∈ cycleSets σ, F (C.map e.toEmbedding) := by
  refine (Fintype.sum_equiv e.permCongr _ _ fun σ => ?_).symm
  rw [cycleSets_permCongr, prod_image fun C _ D _ h => map_injective _ h]

omit [Fintype β] [DecidableEq β] in
/-- A predicate preserved by `σ` takes the same value on each cycle of `σ`. -/
theorem iff_of_sameCycle [Finite β] {σ : Perm β} {P : β → Prop} (h : ∀ x, P (σ x) ↔ P x)
    {x y : β} (hxy : σ.SameCycle x y) : P x ↔ P y := by
  obtain ⟨n, rfl⟩ := hxy.exists_nat_pow_eq
  clear hxy
  induction n with
  | zero => rfl
  | succ n ih => rw [pow_succ', Perm.mul_apply, h, ih]

/-- The cycles of the restriction of `σ` to an invariant subtype are cycles of `σ`. -/
theorem map_cycleSet_subtypePerm {σ : Perm β} {P : β → Prop} [DecidablePred P]
    (h : ∀ x, P (σ x) ↔ P x) (y : {x // P x}) :
    (cycleSet (σ.subtypePerm h) y).map (Function.Embedding.subtype P) = cycleSet σ y := by
  ext z
  simp only [mem_map, mem_cycleSet, Function.Embedding.coe_subtype]
  constructor
  · rintro ⟨z', hz', rfl⟩
    exact Perm.sameCycle_subtypePerm.1 hz'
  · intro hz
    exact ⟨⟨z, (iff_of_sameCycle h hz).1 y.2⟩, Perm.sameCycle_subtypePerm.2 hz, rfl⟩

/-- The cycles of the restriction of `σ` to an invariant subtype are the cycles of `σ` inside
the subtype. -/
theorem image_cycleSets_subtypePerm {σ : Perm β} {P : β → Prop} [DecidablePred P]
    (h : ∀ x, P (σ x) ↔ P x) :
    (cycleSets (σ.subtypePerm h)).image (Finset.map (Function.Embedding.subtype P)) =
      (cycleSets σ).filter fun C => ∀ x ∈ C, P x := by
  ext D
  simp only [mem_image, mem_filter, mem_cycleSets]
  constructor
  · rintro ⟨C, ⟨y, rfl⟩, rfl⟩
    rw [map_cycleSet_subtypePerm h y]
    refine ⟨⟨y, rfl⟩, fun x hx => (iff_of_sameCycle h (mem_cycleSet.1 hx)).1 y.2⟩
  · rintro ⟨⟨y, rfl⟩, hy⟩
    exact ⟨_, ⟨⟨y, hy y (self_mem_cycleSet σ y)⟩, rfl⟩, map_cycleSet_subtypePerm h _⟩

/-- **Splitting a cycle sum.** Expanding a product of `F C + G C` over the cycles amounts to
splitting the points into the union `T` of the cycles weighted by `F` and its complement. -/
theorem sum_prod_cycleSets_add {R : Type*} [CommSemiring R] (F G : Finset β → R) :
    ∑ σ : Perm β, ∏ C ∈ cycleSets σ, (F C + G C) =
      ∑ T : Finset β,
        (∑ σ : Perm {x // x ∈ T}, ∏ C ∈ cycleSets σ, F (C.map (Function.Embedding.subtype _))) *
        (∑ σ : Perm {x // x ∉ T}, ∏ C ∈ cycleSets σ, G (C.map (Function.Embedding.subtype _))) := by
  -- the sets stabilised by `σ`
  let Stab : Perm β → Finset β → Prop := fun σ T => ∀ x, σ x ∈ T ↔ x ∈ T
  have hmemC : ∀ σ : Perm β, ∀ C ∈ cycleSets σ, ∀ x, σ x ∈ C ↔ x ∈ C := by
    intro σ C hC x
    obtain ⟨y, rfl⟩ := mem_cycleSets.1 hC
    simp only [mem_cycleSet]
    exact Perm.sameCycle_apply_right
  -- step (a): expand each product
  have ha : ∀ σ : Perm β, ∏ C ∈ cycleSets σ, (F C + G C) =
      ∑ T ∈ univ.filter (Stab σ), (∏ C ∈ cycleSets σ with C ⊆ T, F C) *
        ∏ C ∈ cycleSets σ with ¬C ⊆ T, G C := by
    intro σ
    rw [prod_add]
    have hj : ∀ A ∈ (cycleSets σ).powerset,
        (cycleSets σ).filter (· ⊆ A.biUnion id) = A := by
      intro A hA
      rw [mem_powerset] at hA
      ext C
      simp only [mem_filter]
      constructor
      · rintro ⟨hC, hCA⟩
        obtain ⟨x, hx⟩ := nonempty_of_mem_cycleSets hC
        obtain ⟨D, hDA, hxD⟩ := mem_biUnion.1 (hCA hx)
        rwa [eq_cycleSet_of_mem hC hx, ← eq_cycleSet_of_mem (hA hDA) hxD]
      · intro hCA
        exact ⟨hA hCA, subset_biUnion_of_mem id hCA⟩
    refine sum_nbij' (fun A => A.biUnion id) (fun T => (cycleSets σ).filter (· ⊆ T)) ?_ ?_ ?_ ?_ ?_
    · intro A hA
      rw [mem_powerset] at hA
      refine mem_filter.2 ⟨mem_univ _, fun x => ?_⟩
      simp only [mem_biUnion, id]
      exact exists_congr fun C => and_congr_right fun hC => hmemC σ C (hA hC) x
    · intro T _
      exact mem_powerset.2 (filter_subset _ _)
    · intro A hA
      exact hj A hA
    · intro T hT
      rw [mem_filter] at hT
      ext x
      simp only [mem_biUnion, mem_filter, id]
      constructor
      · rintro ⟨C, ⟨_, hCT⟩, hxC⟩
        exact hCT hxC
      · intro hx
        refine ⟨cycleSet σ x, ⟨cycleSet_mem_cycleSets σ x, fun y hy => ?_⟩, self_mem_cycleSet σ x⟩
        exact (iff_of_sameCycle hT.2 (mem_cycleSet.1 hy)).1 hx
    · intro A hA
      rw [hj A hA, filter_not, hj A hA]
  simp_rw [ha]
  rw [sum_comm' (t' := univ) (s' := fun T => univ.filter fun σ => Stab σ T)
    (h := fun σ T => by simp)]
  refine sum_congr rfl fun T _ => ?_
  rw [sum_mul_sum, ← Fintype.sum_prod_type']
  -- step (c): split a permutation stabilising `T`
  have hT' : ∀ σ : Perm β, Stab σ T → ∀ x, σ x ∉ T ↔ x ∉ T := fun σ h x => not_congr (h x)
  refine sum_bij' (fun σ hσ => (σ.subtypePerm (mem_filter.1 hσ).2,
      σ.subtypePerm (hT' σ (mem_filter.1 hσ).2)))
    (fun q _ => Perm.subtypeCongr q.1 q.2) ?_ ?_ ?_ ?_ ?_
  · intro σ _; exact mem_univ _
  · intro q _
    refine mem_filter.2 ⟨mem_univ _, fun x => ?_⟩
    by_cases hx : x ∈ T
    · rw [Perm.subtypeCongr.left_apply _ _ hx]
      simp [hx]
    · rw [Perm.subtypeCongr.right_apply _ _ hx]
      simp only [hx, iff_false]
      exact (q.2 ⟨x, hx⟩).2
  · intro σ _
    ext x
    by_cases hx : x ∈ T
    · rw [Perm.subtypeCongr.left_apply _ _ hx]; rfl
    · rw [Perm.subtypeCongr.right_apply _ _ hx]; rfl
  · intro q _
    refine Prod.ext ?_ ?_
    · ext x
      simp [Perm.subtypeCongr.left_apply _ _ x.2]
    · ext x
      simp [Perm.subtypeCongr.right_apply _ _ x.2]
  · intro σ hσ
    have hS := (mem_filter.1 hσ).2
    have h1 : (cycleSets σ).filter (· ⊆ T) = (cycleSets σ).filter fun C => ∀ x ∈ C, x ∈ T :=
      filter_congr fun C _ => Iff.rfl
    have h2 : (cycleSets σ).filter (fun C => ¬C ⊆ T) =
        (cycleSets σ).filter fun C => ∀ x ∈ C, x ∉ T := by
      refine filter_congr fun C hC => ?_
      obtain ⟨y, rfl⟩ := mem_cycleSets.1 hC
      constructor
      · intro hsub x hx hxT
        exact hsub fun z hz => (iff_of_sameCycle hS
          ((mem_cycleSet.1 hx).symm.trans (mem_cycleSet.1 hz))).1 hxT
      · intro hall hsub
        exact hall y (self_mem_cycleSet σ y) (hsub (self_mem_cycleSet σ y))
    rw [h1, h2, ← image_cycleSets_subtypePerm hS, ← image_cycleSets_subtypePerm (hT' σ hS),
      prod_image fun C _ D _ h => map_injective _ h, prod_image fun C _ D _ h => map_injective _ h]
    congr! 3

end Split

/-! ### Removing a point from a permutation -/

section Skip

variable {β : Type*} [Fintype β] [DecidableEq β]

/-- The cycles of `skip σ a` are the cycles of `σ` with `a` removed. -/
theorem map_cycleSet_skip (σ : Perm β) (a : β) (y : {x // x ≠ a}) :
    (cycleSet (skip σ a) y).map (Function.Embedding.subtype _) = (cycleSet σ y).erase a := by
  ext z
  simp only [mem_map, mem_cycleSet, Function.Embedding.coe_subtype, mem_erase]
  constructor
  · rintro ⟨z', hz', rfl⟩
    exact ⟨z'.2, (sameCycle_skip_iff σ a y z').1 hz'⟩
  · rintro ⟨hz, h⟩
    exact ⟨⟨z, hz⟩, (sameCycle_skip_iff σ a y ⟨z, hz⟩).2 h, rfl⟩

/-- `{a}` is a cycle of `σ` if and only if `a` is a fixed point. -/
theorem singleton_mem_cycleSets_iff (σ : Perm β) (a : β) : {a} ∈ cycleSets σ ↔ σ a = a := by
  constructor
  · intro h
    have h1 := eq_cycleSet_of_mem h (mem_singleton_self a)
    have h2 : σ a ∈ cycleSet σ a := mem_cycleSet.2 (Perm.sameCycle_apply_right.2 (.refl _ _))
    rw [← h1, mem_singleton] at h2
    exact h2
  · intro h
    convert cycleSet_mem_cycleSets σ a
    ext y
    simp only [mem_singleton, mem_cycleSet]
    exact ⟨fun h' => h' ▸ .refl _ _, fun h' => (h'.eq_of_left h).symm⟩

omit [Fintype β] in
/-- Restricting a finset to `{x // x ≠ a}` and mapping back removes `a`. -/
theorem map_subtype_ne (C : Finset β) (a : β) :
    (C.subtype (· ≠ a)).map (Function.Embedding.subtype _) = C.erase a := by
  rw [subtype_map, filter_ne']

/-- The cycles of `σ` other than the fixed point `a` correspond to the cycles of `skip σ a`, with
`a` removed. -/
theorem prod_cycleSets_skip {R : Type*} [CommMonoid R] (σ : Perm β) (a : β)
    (F : Finset β → R) (hF : ∀ C, F (C.erase a) = F C) :
    ∏ C ∈ cycleSets σ, F C =
      (if σ a = a then F {a} else 1) *
        ∏ D ∈ cycleSets (skip σ a), F (D.map (Function.Embedding.subtype _)) := by
  rw [← prod_filter_mul_prod_filter_not (cycleSets σ) (fun C => C = {a})]
  congr 1
  · split_ifs with h
    · simp only [filter_eq', (singleton_mem_cycleSets_iff σ a).2 h, ↓reduceIte, prod_singleton]
    · have : {a} ∉ cycleSets σ := fun h' => h ((singleton_mem_cycleSets_iff σ a).1 h')
      simp only [filter_eq', this, ↓reduceIte, prod_empty]
  have hy : ∀ C ∈ cycleSets σ, C ≠ {a} → ∃ y ∈ C, y ≠ a := by
    intro C hC hCa
    by_contra! hcon
    obtain ⟨z, hz⟩ := nonempty_of_mem_cycleSets hC
    have hza := hcon z hz
    subst hza
    have h1 := eq_cycleSet_of_mem hC hz
    have h2 : σ z ∈ C := by rw [h1]; exact mem_cycleSet.2 (Perm.sameCycle_apply_right.2 (.refl _ _))
    have h3 : σ z = z := hcon _ h2
    exact hCa (h1.trans (eq_cycleSet_of_mem ((singleton_mem_cycleSets_iff σ z).2 h3)
      (mem_singleton_self z)).symm)
  refine prod_nbij (fun C => C.subtype (· ≠ a)) ?_ ?_ ?_ ?_
  · intro C hC
    rw [mem_filter] at hC
    obtain ⟨y, hyC, hya⟩ := hy C hC.1 hC.2
    have : C.subtype (· ≠ a) = cycleSet (skip σ a) ⟨y, hya⟩ := by
      apply map_injective (Function.Embedding.subtype (· ≠ a))
      rw [map_subtype_ne, map_cycleSet_skip, ← eq_cycleSet_of_mem hC.1 hyC]
    rw [this]
    exact cycleSet_mem_cycleSets _ _
  · intro C hC C' hC' h
    rw [mem_coe, mem_filter] at hC hC'
    have h' := congrArg (Finset.map (Function.Embedding.subtype (· ≠ a))) h
    simp only [map_subtype_ne] at h'
    obtain ⟨y, hyC, hya⟩ := hy C hC.1 hC.2
    have hyC' : y ∈ C' := (mem_erase.1 (h' ▸ mem_erase.2 ⟨hya, hyC⟩)).2
    exact (eq_cycleSet_of_mem hC.1 hyC).trans (eq_cycleSet_of_mem hC'.1 hyC').symm
  · intro D hD
    obtain ⟨y, rfl⟩ := mem_cycleSets.1 (mem_coe.1 hD)
    refine ⟨cycleSet σ y, mem_coe.2 (mem_filter.2 ⟨cycleSet_mem_cycleSets σ y, fun h => ?_⟩), ?_⟩
    · have := self_mem_cycleSet σ (y : β)
      rw [h, mem_singleton] at this
      exact y.2 this
    · apply map_injective (Function.Embedding.subtype (· ≠ a))
      rw [map_subtype_ne, map_cycleSet_skip]
  · intro C _
    rw [map_subtype_ne, hF]

/-- Every permutation of `{x // x ≠ a}` arises from `1 + (|β| - 1)` permutations of `β` by
inserting `a`, one of which fixes `a`. -/
theorem sum_skip {R : Type*} [CommSemiring R] (a : β) (t : R) (H : Perm {x // x ≠ a} → R) :
    ∑ σ : Perm β, (if σ a = a then t else 1) * H (skip σ a) =
      (t + (Fintype.card β - 1 : ℕ)) * ∑ τ, H τ := by
  rw [← sum_filter_add_sum_filter_not _ (fun σ : Perm β => σ a = a)]
  have hA : ∑ σ : Perm β with σ a = a, (if σ a = a then t else 1) * H (skip σ a) =
      t * ∑ τ, H τ := by
    rw [mul_sum]
    refine sum_nbij' (fun σ => skip σ a) (fun τ => Perm.ofSubtype τ) ?_ ?_ ?_ ?_ ?_
    · intro σ _; exact mem_univ _
    · intro τ _
      exact mem_filter.2 ⟨mem_univ _, ofSubtype_apply_self a τ⟩
    · intro σ hσ
      exact ofSubtype_skip_of_apply_eq σ (mem_filter.1 hσ).2
    · intro τ _
      exact skip_ofSubtype a τ
    · intro σ hσ
      simp only [(mem_filter.1 hσ).2, ↓reduceIte]
  have hB : ∑ σ : Perm β with ¬σ a = a, (if σ a = a then t else 1) * H (skip σ a) =
      ((Fintype.card β - 1 : ℕ) : R) * ∑ τ, H τ := by
    have hcard : Fintype.card {x // x ≠ a} = Fintype.card β - 1 := by
      rw [Fintype.card_subtype_compl, Fintype.card_subtype_eq]
    have hprod : ∑ q : Perm {x // x ≠ a} × {x // x ≠ a}, H q.1 =
        ((Fintype.card β - 1 : ℕ) : R) * ∑ τ, H τ := by
      rw [Fintype.sum_prod_type, ← hcard, mul_sum]
      refine sum_congr rfl fun τ _ => ?_
      simp only [sum_const, card_univ, nsmul_eq_mul]
    rw [← hprod]
    refine sum_bij' (fun σ hσ => (skip σ a, ⟨σ⁻¹ a, fun h => (mem_filter.1 hσ).2
        (by rw [Perm.inv_eq_iff_eq] at h; exact h.symm)⟩))
      (fun q _ => Perm.ofSubtype q.1 * swap (q.2 : β) a) ?_ ?_ ?_ ?_ ?_
    · intro σ _; exact mem_univ _
    · intro q _
      refine mem_filter.2 ⟨mem_univ _, ?_⟩
      rw [ofSubtype_mul_swap_apply_self]
      exact (q.1 q.2).2
    · intro σ hσ
      exact ofSubtype_skip_mul_swap σ (mem_filter.1 hσ).2
    · intro q _
      refine Prod.ext (skip_ofSubtype_mul_swap a q.1 q.2) (Subtype.ext ?_)
      exact Perm.inv_eq_iff_eq.2 (ofSubtype_mul_swap_apply_arc a q.1 q.2).symm
    · intro σ hσ
      simp only [(mem_filter.1 hσ).2, ↓reduceIte, one_mul]
  rw [hA, hB, add_mul]

/-- Counting points of `{x // x ≠ a}` with a property. -/
theorem card_filter_subtype_ne (P : β → Prop) [DecidablePred P] (a : β) :
    #({x | P x.1} : Finset {x // x ≠ a}) = #(({x | P x} : Finset β).erase a) := by
  rw [← card_map (Function.Embedding.subtype _)]
  congr 1
  ext x
  simp [and_comm]

/-- The weight of a cycle containing `k` marked points: `t` if `k = 0`, `1` if `k = 1`, and `0`
otherwise. -/
def markWeight {R : Type*} [Semiring R] (t : R) (k : ℕ) : R :=
  if k = 0 then t else if k = 1 then 1 else 0

/-- **Cycle sums with marked points.** Summing over all permutations, with weight `t` for each
cycle without marked points, `1` for each cycle with exactly one marked point and `0` otherwise,
gives the rising factorial `(t + s) (t + s + 1) ⋯ (t + s + u - 1)`, where `s` and `u` are the
numbers of marked and unmarked points. For `s = 0` this is `∑_σ t ^ c(σ)`. -/
theorem sum_prod_markWeight {R : Type*} [CommSemiring R] (P : β → Prop) [DecidablePred P]
    (t : R) :
    ∑ σ : Perm β, ∏ C ∈ cycleSets σ, markWeight t #{x ∈ C | P x} =
      ∏ i ∈ range #({x | ¬P x} : Finset β), (t + (#({x | P x} : Finset β) + i : ℕ)) := by
  induction h : #({x | ¬P x} : Finset β) generalizing β with
  | zero =>
    rw [prod_range_zero]
    have hP : ∀ x, P x := by
      intro x
      by_contra hx
      rw [card_eq_zero, filter_eq_empty_iff] at h
      exact h (mem_univ x) hx
    rw [sum_eq_single (1 : Perm β)]
    · refine prod_eq_one fun C hC => ?_
      obtain ⟨x, rfl⟩ := mem_cycleSets.1 hC
      have : cycleSet (1 : Perm β) x = {x} := by
        ext y; simp [eq_comm]
      simp [this, hP, markWeight]
    · intro σ _ hσ
      obtain ⟨x, hx⟩ : ∃ x, σ x ≠ x := by
        by_contra! hcon
        exact hσ (Equiv.ext hcon)
      refine prod_eq_zero (cycleSet_mem_cycleSets σ x) ?_
      have h2 : 2 ≤ #{y ∈ cycleSet σ x | P y} := by
        rw [filter_true_of_mem fun y _ => hP y]
        refine one_lt_card.2 ⟨x, self_mem_cycleSet σ x, σ x,
          mem_cycleSet.2 (Perm.sameCycle_apply_right.2 (.refl _ _)), hx.symm⟩
      have h3 : #{y ∈ cycleSet σ x | P y} ≠ 0 := by omega
      have h4 : #{y ∈ cycleSet σ x | P y} ≠ 1 := by omega
      simp only [markWeight, h3, h4, ↓reduceIte]
    · intro h1; exact absurd (mem_univ _) h1
  | succ n ih =>
    obtain ⟨a, ha⟩ : ∃ a, ¬P a := by
      by_contra! hcon
      rw [filter_false_of_mem fun x _ hx => hx (hcon x), card_empty] at h
      exact absurd h (Nat.succ_ne_zero n).symm
    have hF : ∀ C : Finset β,
        markWeight t #{x ∈ C.erase a | P x} = markWeight t #{x ∈ C | P x} := by
      intro C
      rw [filter_erase, erase_eq_of_notMem (fun h' => ha (mem_filter.1 h').2)]
    simp_rw [prod_cycleSets_skip _ a (fun C => markWeight t #{x ∈ C | P x}) hF]
    have hsingle : markWeight t #{x ∈ ({a} : Finset β) | P x} = t := by
      simp [markWeight, ha]
    simp_rw [hsingle]
    have hH : ∀ τ : Perm {x // x ≠ a}, ∏ D ∈ cycleSets τ,
        markWeight t #{x ∈ D.map (Function.Embedding.subtype _) | P x} =
        ∏ D ∈ cycleSets τ, markWeight t #{x ∈ D | P x.1} := by
      intro τ
      refine prod_congr rfl fun D _ => ?_
      rw [filter_map, card_map]
      rfl
    simp_rw [hH]
    rw [sum_skip a t (fun τ => ∏ D ∈ cycleSets τ, markWeight t #{x ∈ D | P x.1})]
    have hn : #({x | ¬P x.1} : Finset {x // x ≠ a}) = n := by
      rw [card_filter_subtype_ne (fun x : β => ¬P x) a, card_erase_of_mem (by simp [ha]),
        h]
      rfl
    have hm : #({x | P x.1} : Finset {x // x ≠ a}) = #({x | P x} : Finset β) := by
      rw [card_filter_subtype_ne, erase_eq_of_notMem (fun h' => ha (mem_filter.1 h').2)]
    rw [ih (fun x : {x // x ≠ a} => P x.1) hn, hm, prod_range_succ, mul_comm]
    have hcard : Fintype.card β = #({x | P x} : Finset β) + (n + 1) := by
      rw [← h, ← card_univ]
      exact (card_filter_add_card_filter_not P).symm
    have e : #({x | P x} : Finset β) + (n + 1) - 1 = #({x | P x} : Finset β) + n := by omega
    rw [hcard, e]

end Skip

/-! ### Cycles through the extra points -/

section Marked

variable {α M R : Type*} [Fintype α] [DecidableEq α] [Fintype M] [DecidableEq M]
  [CommSemiring R]

/-- Counting points of a subtype with a property. -/
theorem card_filter_subtype {β : Type*} [Fintype β] (Q P : β → Prop) [DecidablePred Q]
    [DecidablePred P] : #({x | P x.1} : Finset {x // Q x}) = #({x | Q x ∧ P x} : Finset β) := by
  rw [← card_map (Function.Embedding.subtype _)]
  congr 1
  ext x
  simp [and_comm]

omit [Fintype α] [DecidableEq α] [Fintype M] [DecidableEq M] in
/-- The `α`-part of a finset of `α` viewed in `α ⊕ M`. -/
@[simp]
theorem toLeft_map_inl (D : Finset α) :
    (D.map Function.Embedding.inl : Finset (α ⊕ M)).toLeft = D := by
  ext; simp

omit [Fintype α] [DecidableEq α] [Fintype M] [DecidableEq M] in
/-- A finset of `α` viewed in `α ⊕ M` has no `M`-part. -/
@[simp]
theorem toRight_map_inl (D : Finset α) :
    (D.map Function.Embedding.inl : Finset (α ⊕ M)).toRight = ∅ := by
  ext; simp

/-- The weight of a cycle of a permutation of `α ⊕ M`: `F` of its part in `α` if it avoids `M`,
`1` if it contains exactly one point of `M`, and `0` otherwise. -/
def markedWeight (F : Finset α → R) (C : Finset (α ⊕ M)) : R :=
  if #C.toRight = 0 then F C.toLeft else if #C.toRight = 1 then 1 else 0

/-- **The rising factorial identity.** Summing over permutations of `α ⊕ M` in which every cycle
contains at most one point of `M`, with weight `F` on the cycles inside `α`, is the same as summing
over permutations of `α` with weight `F + |M|` on every cycle. -/
theorem sum_prod_markedWeight (F : Finset α → R) :
    ∑ π : Perm (α ⊕ M), ∏ C ∈ cycleSets π, markedWeight F C =
      ∑ τ : Perm α, ∏ C ∈ cycleSets τ, (F C + (Fintype.card M : R)) := by
  set m := Fintype.card M
  let G1 : Finset (α ⊕ M) → R := fun C => if #C.toRight = 0 then F C.toLeft else 0
  let G2 : Finset (α ⊕ M) → R := fun C => markWeight 0 #C.toRight
  have hG : ∀ C, markedWeight F C = G1 C + G2 C := by
    intro C
    simp only [markedWeight, G1, G2, markWeight]
    split_ifs <;> simp_all
  simp_rw [hG]
  rw [sum_prod_cycleSets_add, sum_prod_cycleSets_add]
  -- the rising factorial
  have hrise : ∀ T' : Finset α,
      (∑ σ : Perm {x // x ∉ T'.map (Function.Embedding.inl : α ↪ α ⊕ M)},
        ∏ C ∈ cycleSets σ, G2 (C.map (Function.Embedding.subtype _))) =
      ∑ σ : Perm {a // a ∉ T'}, ∏ C ∈ cycleSets σ, (m : R) := by
    intro T'
    have e1 : ∀ σ : Perm {x // x ∉ T'.map (Function.Embedding.inl : α ↪ α ⊕ M)},
        ∏ C ∈ cycleSets σ, G2 (C.map (Function.Embedding.subtype _)) =
        ∏ C ∈ cycleSets σ, markWeight 0 #{x ∈ C | x.1.isRight} := by
      intro σ
      refine prod_congr rfl fun C _ => ?_
      simp only [G2]
      congr 1
      rw [← card_map (Function.Embedding.subtype _), ← card_map Function.Embedding.inr]
      congr 1
      ext x
      rcases x with a | w <;> simp
    have e2 : ∀ σ : Perm {a // a ∉ T'}, ∏ C ∈ cycleSets σ, (m : R) =
        ∏ C ∈ cycleSets σ, markWeight (m : R) #{x ∈ C | False} := by
      intro σ
      simp [markWeight]
    simp_rw [e1, e2]
    rw [sum_prod_markWeight, sum_prod_markWeight]
    have k2 : #({x | (x.1 : α ⊕ M).isRight = true} :
        Finset {x // x ∉ T'.map (Function.Embedding.inl : α ↪ α ⊕ M)}) = m := by
      rw [card_filter_subtype (fun x => x ∉ T'.map Function.Embedding.inl)
        (fun x : α ⊕ M => x.isRight = true)]
      change _ = Fintype.card M
      rw [← card_univ, ← card_map (Function.Embedding.inr : M ↪ α ⊕ M)]
      congr 1
      ext x
      rcases x with a | w <;> simp
    have k1 : #({x | ¬(x.1 : α ⊕ M).isRight = true} :
        Finset {x // x ∉ T'.map (Function.Embedding.inl : α ↪ α ⊕ M)}) =
        #({x | ¬False} : Finset {a // a ∉ T'}) := by
      rw [card_filter_subtype (fun x => x ∉ T'.map Function.Embedding.inl)
        (fun x : α ⊕ M => ¬x.isRight = true), card_filter_subtype (fun a => a ∉ T')
        (fun _ => ¬False), ← card_map (Function.Embedding.inl : α ↪ α ⊕ M)]
      congr 1
      ext x
      rcases x with a | w <;> simp
    have k3 : #({x | False} : Finset {a // a ∉ T'}) = 0 := by simp
    rw [k1, k2, k3]
    refine prod_congr rfl fun i _ => ?_
    simp
  -- the part inside `α`
  have hP1 : ∀ T' : Finset α,
      (∑ σ : Perm {x // x ∈ T'.map (Function.Embedding.inl : α ↪ α ⊕ M)},
        ∏ C ∈ cycleSets σ, G1 (C.map (Function.Embedding.subtype _))) =
      ∑ σ : Perm {a // a ∈ T'}, ∏ C ∈ cycleSets σ, F (C.map (Function.Embedding.subtype _)) := by
    intro T'
    let f : {a // a ∈ T'} → {x // x ∈ T'.map (Function.Embedding.inl : α ↪ α ⊕ M)} :=
      fun a => ⟨.inl a.1, mem_map_of_mem _ a.2⟩
    have hf : Function.Bijective f := by
      constructor
      · intro a b h
        exact Subtype.ext (Sum.inl_injective (congrArg Subtype.val h))
      · rintro ⟨x, hx⟩
        obtain ⟨a, ha, rfl⟩ := mem_map.1 hx
        exact ⟨⟨a, ha⟩, rfl⟩
    rw [sum_prod_cycleSets_equiv (Equiv.ofBijective f hf)]
    refine sum_congr rfl fun σ _ => prod_congr rfl fun C _ => ?_
    have : ((C.map (Equiv.ofBijective f hf).toEmbedding).map (Function.Embedding.subtype _)) =
        (C.map (Function.Embedding.subtype _)).map Function.Embedding.inl := by
      rw [map_map, map_map]
      rfl
    simp only [G1, this, toRight_map_inl, toLeft_map_inl, card_empty, ↓reduceIte]
  have hzero : ∀ T : Finset (α ⊕ M), T ∉ univ.image (fun T' : Finset α => T'.map .inl) →
      (∑ σ : Perm {x // x ∈ T}, ∏ C ∈ cycleSets σ, G1 (C.map (Function.Embedding.subtype _))) *
        (∑ σ : Perm {x // x ∉ T}, ∏ C ∈ cycleSets σ, G2 (C.map (Function.Embedding.subtype _)))
        = 0 := by
    intro T hT
    obtain ⟨w, hw⟩ : ∃ w, Sum.inr w ∈ T := by
      by_contra! hcon
      refine hT (mem_image.2 ⟨T.toLeft, mem_univ _, ?_⟩)
      ext x
      rcases x with a | w
      · simp
      · simp [hcon w]
    refine mul_eq_zero_of_left (sum_eq_zero fun σ _ => ?_) _
    refine prod_eq_zero (cycleSet_mem_cycleSets σ ⟨.inr w, hw⟩) ?_
    have : #((cycleSet σ ⟨.inr w, hw⟩).map (Function.Embedding.subtype _)).toRight ≠ 0 := by
      rw [← pos_iff_ne_zero, card_pos]
      exact ⟨w, mem_toRight.2 (mem_map_of_mem _ (self_mem_cycleSet σ _))⟩
    simp only [G1, this, ↓reduceIte]
  rw [← sum_subset (subset_univ _) fun T _ hT => hzero T hT,
    sum_image fun T' _ T'' _ h => map_injective _ h]
  refine sum_congr rfl fun T' _ => ?_
  rw [hP1, hrise]

end Marked

/-! ### Skew products over `ZMod p` -/

section Skew

variable {p : ℕ} {Q : Type*}

/-- The skew product of a permutation `π` of `Q` with a displacement `d : Q → ZMod p`: the
permutation `(b, q) ↦ (b + d q, π q)` of `ZMod p × Q`. -/
def skew (π : Perm Q) (d : Q → ZMod p) : Perm (ZMod p × Q) where
  toFun x := (x.1 + d x.2, π x.2)
  invFun x := (x.1 - d (π.symm x.2), π.symm x.2)
  left_inv x := by simp
  right_inv x := by simp

/-- The formula for the skew product. -/
@[simp]
theorem skew_apply (π : Perm Q) (d : Q → ZMod p) (x : ZMod p × Q) :
    skew π d x = (x.1 + d x.2, π x.2) := rfl

/-- Powers of a skew product: the displacements add up along the orbit. -/
theorem skew_pow_apply (π : Perm Q) (d : Q → ZMod p) (n : ℕ) (b : ZMod p) (q : Q) :
    (skew π d ^ n) (b, q) = (b + ∑ i ∈ range n, d ((π ^ i) q), (π ^ n) q) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [pow_succ', Perm.mul_apply, ih, skew_apply, sum_range_succ, pow_succ' π, Perm.mul_apply,
      add_assoc]

variable [Fintype Q] [DecidableEq Q]

omit [DecidableEq Q] in
/-- Every point of a finite type has positive minimal period under a permutation. -/
theorem minimalPeriod_pos_perm (π : Perm Q) (q : Q) : 0 < Function.minimalPeriod π q := by
  refine Function.IsPeriodicPt.minimalPeriod_pos (orderOf_pos π) ?_
  change (π ^ orderOf π) q = q
  rw [pow_orderOf_eq_one, Perm.one_apply]

omit [Fintype Q] [DecidableEq Q] in
/-- Going once around a cycle returns to the start. -/
theorem pow_minimalPeriod_apply (π : Perm Q) (q : Q) : (π ^ Function.minimalPeriod π q) q = q :=
  Function.isPeriodicPt_minimalPeriod π q

/-- Summing along a cycle. -/
theorem sum_range_minimalPeriod {M : Type*} [AddCommMonoid M] (π : Perm Q) (g : Q → M) (q : Q) :
    ∑ i ∈ range (Function.minimalPeriod π q), g ((π ^ i) q) = ∑ y ∈ cycleSet π q, g y := by
  refine sum_nbij (fun i => (π ^ i) q) ?_ ?_ ?_ ?_
  · intro i _
    exact mem_cycleSet.2 (Perm.sameCycle_pow_right.2 (Perm.SameCycle.refl _ _))
  · intro i hi j hj h
    exact Function.iterate_injOn_Iio_minimalPeriod (f := π) (x := q)
      (by simpa using hi) (by simpa using hj) h
  · intro y hy
    obtain ⟨n, hn⟩ := (mem_cycleSet.1 (mem_coe.1 hy)).exists_nat_pow_eq
    refine ⟨n % Function.minimalPeriod π q,
      mem_coe.2 (mem_range.2 (Nat.mod_lt _ (minimalPeriod_pos_perm π q))), ?_⟩
    rw [← hn]
    exact Function.iterate_mod_minimalPeriod_eq
  · intro i _
    rfl

variable [NeZero p] (π : Perm Q) (d : Q → ZMod p)

omit [NeZero p] in
/-- Going once around the cycle of `q` shifts by the total displacement of the cycle. -/
theorem skew_pow_minimalPeriod_pow_apply (b : ZMod p) (q : Q) (k : ℕ) :
    ((skew π d ^ Function.minimalPeriod π q) ^ k) (b, q) =
      (b + k • ∑ y ∈ cycleSet π q, d y, q) := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [pow_succ', Perm.mul_apply, ih, skew_pow_apply, sum_range_minimalPeriod π d,
      pow_minimalPeriod_apply, succ_nsmul]
    congr 1
    abel

omit [DecidableEq Q] in
/-- The projection of a cycle of a skew product lies in a cycle of `π`. -/
theorem sameCycle_skew_snd {x y : ZMod p × Q} (h : (skew π d).SameCycle x y) :
    π.SameCycle x.2 y.2 := by
  obtain ⟨n, hn⟩ := h.exists_nat_pow_eq
  obtain ⟨b, q⟩ := x
  rw [skew_pow_apply] at hn
  rw [← hn]
  exact Perm.sameCycle_pow_right.2 (Perm.SameCycle.refl _ _)

/-- The projection of a cycle of a skew product is a cycle of `π`. -/
theorem image_snd_cycleSet_skew (b : ZMod p) (q : Q) :
    (cycleSet (skew π d) (b, q)).image Prod.snd = cycleSet π q := by
  ext y
  simp only [mem_image, mem_cycleSet]
  constructor
  · rintro ⟨x, hx, rfl⟩
    exact sameCycle_skew_snd π d hx
  · intro h
    obtain ⟨n, rfl⟩ := h.exists_nat_pow_eq
    refine ⟨(skew π d ^ n) (b, q), Perm.sameCycle_pow_right.2 (Perm.SameCycle.refl _ _), ?_⟩
    rw [skew_pow_apply]

/-- If the displacement of the cycle of `q` vanishes, the points `(b, q)` lie in different cycles
of the skew product. -/
theorem eq_of_sameCycle_skew (q : Q) (h0 : ∑ y ∈ cycleSet π q, d y = 0) {b b' : ZMod p}
    (h : (skew π d).SameCycle (b, q) (b', q)) : b = b' := by
  obtain ⟨n, hn⟩ := h.exists_nat_pow_eq
  have hq : (π ^ n) q = q := by rw [skew_pow_apply] at hn; exact congrArg Prod.snd hn
  obtain ⟨k, rfl⟩ := Function.IsPeriodicPt.minimalPeriod_dvd (f := π) (x := q) (n := n) hq
  rw [pow_mul, skew_pow_minimalPeriod_pow_apply, h0, smul_zero, add_zero] at hn
  exact congrArg Prod.fst hn

variable [Fact p.Prime]

/-- If the displacement of the cycle of `q` does not vanish, all points `(b, q)` lie in one cycle
of the skew product. -/
theorem sameCycle_skew_of_ne (q : Q) (h0 : ∑ y ∈ cycleSet π q, d y ≠ 0) (b b' : ZMod p) :
    (skew π d).SameCycle (b, q) (b', q) := by
  set V := ∑ y ∈ cycleSet π q, d y
  have hk : b' = b + ((b' - b) / V).val • V := by
    rw [nsmul_eq_mul, ZMod.natCast_zmod_val, div_mul_cancel₀ _ h0]
    ring
  rw [hk, ← skew_pow_minimalPeriod_pow_apply, ← pow_mul]
  exact Perm.sameCycle_pow_right.2 (Perm.SameCycle.refl _ _)

/-- **Cycles of a skew product.** A cycle `C` of `π` with total displacement `V_C` lifts to `p`
cycles of the skew product if `V_C = 0` and to a single cycle otherwise. -/
theorem numCycles_skew :
    numCycles (skew π d) = ∑ C ∈ cycleSets π, if ∑ y ∈ C, d y = 0 then p else 1 := by
  rw [numCycles_eq_card_cycleSets,
    card_eq_sum_card_fiberwise (f := fun D => D.image Prod.snd) (t := cycleSets π)]
  swap
  · intro D hD
    obtain ⟨⟨b, q⟩, rfl⟩ := mem_cycleSets.1 (mem_coe.1 hD)
    rw [mem_coe]
    change (cycleSet (skew π d) (b, q)).image Prod.snd ∈ cycleSets π
    rw [image_snd_cycleSet_skew]
    exact cycleSet_mem_cycleSets π q
  refine sum_congr rfl fun C hC => ?_
  obtain ⟨q, rfl⟩ := mem_cycleSets.1 hC
  have hfib : {D ∈ cycleSets (skew π d) | D.image Prod.snd = cycleSet π q} =
      univ.image fun b => cycleSet (skew π d) (b, q) := by
    ext D
    simp only [mem_filter, mem_image, mem_univ, true_and]
    constructor
    · rintro ⟨hD, hDC⟩
      obtain ⟨⟨b, q'⟩, rfl⟩ := mem_cycleSets.1 hD
      rw [image_snd_cycleSet_skew, cycleSet_eq_iff] at hDC
      obtain ⟨n, hn⟩ := hDC.exists_nat_pow_eq
      refine ⟨((skew π d ^ n) (b, q')).1, ?_⟩
      rw [cycleSet_eq_iff]
      have : ((skew π d ^ n) (b, q')) = (((skew π d ^ n) (b, q')).1, q) := by
        rw [skew_pow_apply, hn]
      rw [← this]
      exact (Perm.sameCycle_pow_right.2 (Perm.SameCycle.refl _ _)).symm
    · rintro ⟨b, rfl⟩
      exact ⟨cycleSet_mem_cycleSets _ _, image_snd_cycleSet_skew π d b q⟩
  rw [hfib]
  split_ifs with h0
  · rw [card_image_of_injective, card_univ, ZMod.card]
    intro b b' h
    exact eq_of_sameCycle_skew π d q h0 (cycleSet_eq_iff.1 h)
  · rw [card_eq_one]
    refine ⟨cycleSet (skew π d) (0, q), ?_⟩
    ext D
    simp only [mem_image, mem_univ, true_and, mem_singleton]
    constructor
    · rintro ⟨b, rfl⟩
      exact cycleSet_eq_iff.2 (sameCycle_skew_of_ne π d q h0 b 0)
    · rintro rfl
      exact ⟨0, rfl⟩

end Skew

/-! ### Contracting passages through extra points -/

section Contract

variable {α M : Type*}

/-- The involution of `(α ⊕ M) ⊕ M` exchanging `inl (inr w)` and `inr w`. -/
def swapOut : Perm ((α ⊕ M) ⊕ M) where
  toFun
    | .inl (.inl a) => .inl (.inl a)
    | .inl (.inr w) => .inr w
    | .inr w => .inl (.inr w)
  invFun
    | .inl (.inl a) => .inl (.inl a)
    | .inl (.inr w) => .inr w
    | .inr w => .inl (.inr w)
  left_inv x := by rcases x with (a | w) | w <;> rfl
  right_inv x := by rcases x with (a | w) | w <;> rfl

/-- The permutation `π` of `α ⊕ M` with the point `inr w` inserted after `inl (inr w)` for every
`w`: a passage `inl (inr w) → inr w → inl (π (inr w))`. -/
def insertOut (π : Perm (α ⊕ M)) : Perm ((α ⊕ M) ⊕ M) :=
  Perm.sumCongr π 1 * swapOut

variable (π : Perm (α ⊕ M))

/-- `insertOut π` on a point `inl (inl a)`. -/
@[simp]
theorem insertOut_inl_inl (a : α) : insertOut π (.inl (.inl a)) = .inl (π (.inl a)) := rfl

/-- `insertOut π` sends `inl (inr w)` to the inserted point `inr w`. -/
@[simp]
theorem insertOut_inl_inr (w : M) : insertOut π (.inl (.inr w)) = .inr w := rfl

/-- `insertOut π` sends the inserted point `inr w` on to `inl (π (inr w))`. -/
@[simp]
theorem insertOut_inr (w : M) : insertOut π (.inr w) = .inl (π (.inr w)) := rfl

/-- The inserted point `inr w` lies in the cycle of `inl (inr w)`. -/
theorem sameCycle_insertOut_inr (w : M) :
    (insertOut π).SameCycle (.inl (.inr w)) (.inr w) := ⟨1, by simp⟩

/-- `inl γ` and `inl (π γ)` lie in the same cycle of `insertOut π`. -/
theorem sameCycle_insertOut_inl_apply (γ : α ⊕ M) :
    (insertOut π).SameCycle (.inl γ) (.inl (π γ)) := by
  rcases γ with a | w
  · exact ⟨1, by simp⟩
  · exact (sameCycle_insertOut_inr π w).trans ⟨1, by simp⟩

variable [Fintype α] [DecidableEq α] [Fintype M] [DecidableEq M]

omit [DecidableEq α] [DecidableEq M] in
/-- Inserting points does not change which points lie in the same cycle. -/
theorem sameCycle_insertOut_inl_iff (γ γ' : α ⊕ M) :
    (insertOut π).SameCycle (.inl γ) (.inl γ') ↔ π.SameCycle γ γ' := by
  constructor
  · intro h
    obtain ⟨n, hn⟩ := h.exists_nat_pow_eq
    suffices key : ∀ n : ℕ, Sum.elim (π.SameCycle γ) (fun w => π.SameCycle γ (.inr w))
        ((insertOut π ^ n) (.inl γ)) by
      have := key n
      rwa [hn] at this
    intro n
    induction n with
    | zero => exact Perm.SameCycle.refl _ _
    | succ n ih =>
      rw [pow_succ', Perm.mul_apply]
      rcases h' : (insertOut π ^ n) (.inl γ) with (a | w) | w <;> rw [h'] at ih
      · exact Perm.sameCycle_apply_right.2 ih
      · exact ih
      · exact Perm.sameCycle_apply_right.2 ih
  · intro h
    obtain ⟨n, rfl⟩ := h.exists_nat_pow_eq
    clear h
    induction n with
    | zero => exact Perm.SameCycle.refl _ _
    | succ n ih =>
      rw [pow_succ', Perm.mul_apply]
      exact ih.trans (sameCycle_insertOut_inl_apply π _)

/-- The cycles of `insertOut π`, restricted to `α ⊕ M`, are the cycles of `π`. -/
theorem toLeft_cycleSet_insertOut (γ : α ⊕ M) :
    (cycleSet (insertOut π) (.inl γ)).toLeft = cycleSet π γ := by
  ext γ'
  simp [sameCycle_insertOut_inl_iff]

/-- Every cycle of `insertOut π` passes through a point `inl γ`. -/
theorem exists_cycleSet_insertOut_eq (x : (α ⊕ M) ⊕ M) :
    ∃ γ, cycleSet (insertOut π) x = cycleSet (insertOut π) (.inl γ) := by
  rcases x with γ | w
  · exact ⟨γ, rfl⟩
  · exact ⟨.inr w, cycleSet_eq_iff.2 (sameCycle_insertOut_inr π w).symm⟩

/-- **Contraction.** Inserting the points `inr w` with displacement `0` does not change the
cycles, up to the inserted points, nor their total displacements. -/
theorem sum_cycleSets_insertOut {G N : Type*} [AddCommMonoid G] [AddCommMonoid N]
    (δ : α ⊕ M → G) (g : G → N) :
    ∑ C ∈ cycleSets (insertOut π), g (∑ x ∈ C, Sum.elim δ 0 x) =
      ∑ C ∈ cycleSets π, g (∑ x ∈ C, δ x) := by
  refine sum_nbij (fun C => C.toLeft) ?_ ?_ ?_ ?_
  · intro C hC
    obtain ⟨x, rfl⟩ := mem_cycleSets.1 hC
    obtain ⟨γ, hγ⟩ := exists_cycleSet_insertOut_eq π x
    rw [hγ, toLeft_cycleSet_insertOut]
    exact cycleSet_mem_cycleSets π γ
  · intro C hC D hD h
    obtain ⟨x, rfl⟩ := mem_cycleSets.1 (mem_coe.1 hC)
    obtain ⟨y, rfl⟩ := mem_cycleSets.1 (mem_coe.1 hD)
    obtain ⟨γ, hγ⟩ := exists_cycleSet_insertOut_eq π x
    obtain ⟨γ', hγ'⟩ := exists_cycleSet_insertOut_eq π y
    simp only [hγ, hγ', toLeft_cycleSet_insertOut] at h ⊢
    exact cycleSet_eq_iff.2 ((sameCycle_insertOut_inl_iff π γ γ').2 (cycleSet_eq_iff.1 h))
  · intro C hC
    obtain ⟨γ, rfl⟩ := mem_cycleSets.1 (mem_coe.1 hC)
    exact ⟨_, mem_coe.2 (cycleSet_mem_cycleSets _ (.inl γ)), toLeft_cycleSet_insertOut π γ⟩
  · intro C _
    rw [sum_sum_eq_sum_toLeft_add_sum_toRight]
    simp

end Contract

/-! ### Permutations of a sum type -/

section SumPerm

variable {A B : Type*}

/-- Cycles of `Perm.sumCongr` on the left summand. -/
theorem sameCycle_sumCongr_inl (a : Perm A) (b : Perm B) (x y : A) :
    (Perm.sumCongr a b).SameCycle (.inl x) (.inl y) ↔ a.SameCycle x y := by
  refine exists_congr fun i => ?_
  have : (Perm.sumCongr a b) ^ i = Perm.sumCongr (a ^ i) (b ^ i) :=
    (map_zpow (Perm.sumCongrHom A B) (a, b) i).symm
  rw [this, Perm.sumCongr_apply, Sum.map_inl, Sum.inl.injEq]

/-- Cycles of `Perm.sumCongr` on the right summand. -/
theorem sameCycle_sumCongr_inr (a : Perm A) (b : Perm B) (x y : B) :
    (Perm.sumCongr a b).SameCycle (.inr x) (.inr y) ↔ b.SameCycle x y := by
  refine exists_congr fun i => ?_
  have : (Perm.sumCongr a b) ^ i = Perm.sumCongr (a ^ i) (b ^ i) :=
    (map_zpow (Perm.sumCongrHom A B) (a, b) i).symm
  rw [this, Perm.sumCongr_apply, Sum.map_inr, Sum.inr.injEq]

/-- `Perm.sumCongr` has no cycle meeting both summands. -/
theorem not_sameCycle_sumCongr_inl_inr (a : Perm A) (b : Perm B) (x : A) (y : B) :
    ¬(Perm.sumCongr a b).SameCycle (.inl x) (.inr y) := by
  rintro ⟨i, hi⟩
  have : (Perm.sumCongr a b) ^ i = Perm.sumCongr (a ^ i) (b ^ i) :=
    (map_zpow (Perm.sumCongrHom A B) (a, b) i).symm
  rw [this, Perm.sumCongr_apply, Sum.map_inl] at hi
  exact Sum.inl_ne_inr hi

/-- The number of cycles is additive for `Perm.sumCongr`. -/
theorem numCycles_sumCongr [Finite A] [Finite B] (a : Perm A) (b : Perm B) :
    numCycles (Perm.sumCongr a b) = numCycles a + numCycles b := by
  let F : Quotient (Perm.SameCycle.setoid a) ⊕ Quotient (Perm.SameCycle.setoid b) →
      Quotient (Perm.SameCycle.setoid (Perm.sumCongr a b)) :=
    Sum.elim (Quotient.map' Sum.inl fun x y h => (sameCycle_sumCongr_inl a b x y).2 h)
      (Quotient.map' Sum.inr fun x y h => (sameCycle_sumCongr_inr a b x y).2 h)
  have hF : Function.Bijective F := by
    constructor
    · rintro (u | u) (v | v) h <;> induction u using Quotient.inductionOn <;>
        induction v using Quotient.inductionOn
      · exact congrArg Sum.inl (Quotient.sound ((sameCycle_sumCongr_inl a b _ _).1
          (Quotient.exact h)))
      · exact absurd (Quotient.exact h) (not_sameCycle_sumCongr_inl_inr a b _ _)
      · exact absurd (Quotient.exact h).symm (not_sameCycle_sumCongr_inl_inr a b _ _)
      · exact congrArg Sum.inr (Quotient.sound ((sameCycle_sumCongr_inr a b _ _).1
          (Quotient.exact h)))
    · intro q
      induction q using Quotient.inductionOn with
      | h x =>
        rcases x with x | x
        · exact ⟨.inl (Quotient.mk _ x), rfl⟩
        · exact ⟨.inr (Quotient.mk _ x), rfl⟩
  have : Finite (Quotient (Perm.SameCycle.setoid a)) := Quotient.finite _
  have : Finite (Quotient (Perm.SameCycle.setoid b)) := Quotient.finite _
  rw [numCycles, numCycles, numCycles, ← Nat.card_congr (Equiv.ofBijective F hF), Nat.card_sum]

/-- A permutation of `A ⊕ B` preserving both summands is a `Perm.sumCongr`. -/
theorem exists_eq_sumCongr (Φ : Perm (A ⊕ B)) (hl : ∀ a, ∃ a', Φ (.inl a) = .inl a')
    (hr : ∀ b, ∃ b', Φ (.inr b) = .inr b') : ∃ Φ₁ Φ₂, Φ = Perm.sumCongr Φ₁ Φ₂ := by
  have hl' : ∀ a, ∃ a', Φ.symm (.inl a) = .inl a' := by
    intro a
    rcases h : Φ.symm (.inl a) with a' | b
    · exact ⟨a', rfl⟩
    · obtain ⟨b', hb'⟩ := hr b
      rw [← h, Φ.apply_symm_apply] at hb'
      exact absurd hb' Sum.inl_ne_inr
  have hr' : ∀ b, ∃ b', Φ.symm (.inr b) = .inr b' := by
    intro b
    rcases h : Φ.symm (.inr b) with a | b'
    · obtain ⟨a', ha'⟩ := hl a
      rw [← h, Φ.apply_symm_apply] at ha'
      exact absurd ha'.symm Sum.inl_ne_inr
    · exact ⟨b', rfl⟩
  refine ⟨⟨fun a => (hl a).choose, fun a => (hl' a).choose, fun a => ?_, fun a => ?_⟩,
    ⟨fun b => (hr b).choose, fun b => (hr' b).choose, fun b => ?_, fun b => ?_⟩, ?_⟩
  · apply Sum.inl_injective
    rw [← (hl' _).choose_spec, ← (hl a).choose_spec, Φ.symm_apply_apply]
  · apply Sum.inl_injective
    rw [← (hl _).choose_spec, ← (hl' a).choose_spec, Φ.apply_symm_apply]
  · apply Sum.inr_injective
    rw [← (hr' _).choose_spec, ← (hr b).choose_spec, Φ.symm_apply_apply]
  · apply Sum.inr_injective
    rw [← (hr _).choose_spec, ← (hr' b).choose_spec, Φ.apply_symm_apply]
  · ext x
    rcases x with a | b
    · exact (hl a).choose_spec
    · exact (hr b).choose_spec

end SumPerm

/-! ### Permutations commuting with the shift -/

section Commute

variable {p : ℕ} [hp : Fact p.Prime] {Q : Type*} [Finite Q]

/-- A permutation of `ZMod p × Q` commuting with the shift `(b, q) ↦ (b + 1, q)` is a skew
product. -/
theorem exists_eq_skew (Ψ : Perm (ZMod p × Q))
    (h : ∀ b q, Ψ (b + 1, q) = ((Ψ (b, q)).1 + 1, (Ψ (b, q)).2)) :
    ∃ (π : Perm Q) (d : Q → ZMod p), Ψ = skew π d := by
  have hn : ∀ (n : ℕ) q, Ψ ((n : ZMod p), q) = (n + (Ψ (0, q)).1, (Ψ (0, q)).2) := by
    intro n q
    induction n with
    | zero => simp
    | succ n ih =>
      rw [Nat.cast_succ, h, ih]
      ext <;> simp only
      ring
  have hb : ∀ b q, Ψ (b, q) = (b + (Ψ (0, q)).1, (Ψ (0, q)).2) := by
    intro b q
    have := hn b.val q
    rwa [ZMod.natCast_zmod_val] at this
  have hinj : Function.Injective fun q => (Ψ (0, q)).2 := by
    intro q q' hqq'
    have h1 : Ψ ((Ψ (0, q')).1 - (Ψ (0, q)).1, q) = Ψ (0, q') := by
      rw [hb]
      ext
      · simp
      · exact hqq'
    exact congrArg Prod.snd (Ψ.injective h1)
  refine ⟨Equiv.ofBijective _ (Finite.injective_iff_bijective.1 hinj), fun q => (Ψ (0, q)).1, ?_⟩
  ext x
  · rw [hb]; rfl
  · rw [hb]; rfl

end Commute

/-! ### Summing over the shifts -/

section ShiftSum

/-- A sum over all functions `M → Z` of a product over the fibres of `c : M → ι` factors. -/
theorem sum_prod_fiber {M ι Z R : Type*} [Fintype M] [DecidableEq M] [Fintype ι] [DecidableEq ι]
    [Fintype Z] [CommSemiring R] (c : M → ι) (G : ∀ i, ({w // c w = i} → Z) → R) :
    ∑ κ : M → Z, ∏ i, G i (fun w => κ w.1) = ∏ i, ∑ z, G i z := by
  rw [Fintype.prod_sum]
  let e : (M → Z) ≃ ∀ i, ({w // c w = i} → Z) :=
    { toFun := fun κ i w => κ w.1
      invFun := fun y w => y (c w) ⟨w, rfl⟩
      left_inv := fun κ => rfl
      right_inv := fun y => by
        funext i w
        obtain ⟨w, rfl⟩ := w
        rfl }
  exact Fintype.sum_equiv e _ _ fun κ => rfl

variable {p : ℕ} [NeZero p]

/-- Summing a function of `c + ∑ z` over all `z : K → ZMod p`. -/
theorem sum_fun_add_sum {K R : Type*} [Fintype K] [DecidableEq K] [AddCommMonoid R]
    (ψ : ZMod p → R) (c : ZMod p) :
    ∑ z : K → ZMod p, ψ (c + ∑ w, z w) =
      if Fintype.card K = 0 then ψ c else p ^ (Fintype.card K - 1) • ∑ v, ψ v := by
  split_ifs with hK
  · have : IsEmpty K := Fintype.card_eq_zero_iff.1 hK
    rw [Fintype.sum_unique, univ_eq_empty, sum_empty, add_zero]
  · obtain ⟨w₀⟩ : Nonempty K := Fintype.card_pos_iff.1 (Nat.pos_of_ne_zero hK)
    rw [← (Equiv.piSplitAt w₀ fun _ => ZMod p).symm.sum_comp, Fintype.sum_prod_type, sum_comm]
    have hcard : Fintype.card ({w // w ≠ w₀} → ZMod p) = p ^ (Fintype.card K - 1) := by
      rw [Fintype.card_fun, ZMod.card, Fintype.card_subtype_compl, Fintype.card_subtype_eq]
    rw [← hcard, ← Finset.card_univ, ← sum_const]
    refine sum_congr rfl fun r _ => ?_
    have h1 : ∀ v : ZMod p, ∑ w, (Equiv.piSplitAt w₀ fun _ => ZMod p).symm (v, r) w =
        v + ∑ w : {w // w ≠ w₀}, r w := by
      intro v
      rw [Fintype.sum_eq_add_sum_subtype_ne _ w₀]
      congr 1
      · simp [Equiv.piSplitAt]
      · refine sum_congr rfl fun w _ => ?_
        simp [Equiv.piSplitAt, w.2]
    simp_rw [h1]
    exact Fintype.sum_equiv (Equiv.addRight (c + ∑ w : {w // w ≠ w₀}, r w)) _ _
      fun v => by simp only [Equiv.coe_addRight]; congr 1; abel

variable {α M R : Type*} [Fintype α] [DecidableEq α] [Fintype M] [DecidableEq M]
  [CommSemiring R]

/-- **Step 4, summing over the shifts.** For a permutation `π` of `α ⊕ M` and displacements
`δ₀` on `α` and `κ` on `M`, the sum over `κ` of a product over the cycles of a function of the
total displacements factors over the cycles: a cycle with `k ≥ 1` points of `M` contributes
`p ^ (k - 1) ∑_v φ v`. -/
theorem sum_shifts_prod_cycleSets (δ₀ : α → ZMod p) (φ : ZMod p → R) (π : Perm (α ⊕ M)) :
    ∑ κ : M → ZMod p, ∏ C ∈ cycleSets π, φ (∑ x ∈ C, Sum.elim δ₀ κ x) =
      ∏ C ∈ cycleSets π, (if #C.toRight = 0 then φ (∑ a ∈ C.toLeft, δ₀ a)
        else p ^ (#C.toRight - 1) • ∑ v, φ v) := by
  let c : M → cycleSets π := fun w => ⟨cycleSet π (.inr w), cycleSet_mem_cycleSets _ _⟩
  have hmem : ∀ (C : cycleSets π) w, w ∈ C.1.toRight ↔ c w = C := by
    intro C w
    rw [mem_toRight, Subtype.ext_iff]
    constructor
    · intro h
      exact (eq_cycleSet_of_mem C.2 h).symm
    · intro h
      rw [← h]
      exact self_mem_cycleSet _ _
  have h1 : ∀ (κ : M → ZMod p) (C : cycleSets π), ∑ x ∈ C.1, Sum.elim δ₀ κ x =
      ∑ a ∈ C.1.toLeft, δ₀ a + ∑ w : {w // c w = C}, κ w.1 := by
    intro κ C
    rw [sum_sum_eq_sum_toLeft_add_sum_toRight]
    simp only [Sum.elim_inl, Sum.elim_inr]
    congr 1
    exact sum_subtype _ (hmem C) _
  rw [← prod_coe_sort (cycleSets π)]
  simp_rw [← prod_coe_sort (cycleSets π), h1]
  rw [sum_prod_fiber c fun C z => φ (∑ a ∈ C.1.toLeft, δ₀ a + ∑ w, z w)]
  refine prod_congr rfl fun C _ => ?_
  rw [sum_fun_add_sum, Fintype.card_of_subtype C.1.toRight (hmem C)]

/-- **Step 4 modulo `p`.** Only the cycles with at most one point of `M` survive, and those with
one point of `M` contribute `∑_v φ v`. -/
theorem sum_shifts_prod_cycleSets_charP [CharP R p] (δ₀ : α → ZMod p) (φ : ZMod p → R)
    (π : Perm (α ⊕ M)) :
    ∑ κ : M → ZMod p, ∏ C ∈ cycleSets π, φ (∑ x ∈ C, Sum.elim δ₀ κ x) =
      (∑ v, φ v) ^ Fintype.card M *
        ∏ C ∈ cycleSets π, markedWeight (fun D => φ (∑ a ∈ D, δ₀ a)) C := by
  rw [sum_shifts_prod_cycleSets]
  have hfac : ∀ C : Finset (α ⊕ M), (if #C.toRight = 0 then φ (∑ a ∈ C.toLeft, δ₀ a)
      else p ^ (#C.toRight - 1) • ∑ v, φ v) =
      markedWeight (fun D => φ (∑ a ∈ D, δ₀ a)) C * (∑ v, φ v) ^ #C.toRight := by
    intro C
    simp only [markedWeight]
    split_ifs with h0 h1
    · rw [h0, pow_zero, mul_one]
    · rw [h1, pow_one, one_mul, Nat.sub_self, pow_zero, one_smul]
    · rw [zero_mul, nsmul_eq_mul, Nat.cast_pow, CharP.cast_eq_zero, zero_pow (by omega),
        zero_mul]
  simp_rw [hfac]
  rw [prod_mul_distrib, prod_pow_eq_pow_sum, mul_comm]
  congr 2
  have : ∀ C : Finset (α ⊕ M), #C.toRight = ∑ x ∈ C, if x.isRight then 1 else 0 := by
    intro C
    rw [sum_sum_eq_sum_toLeft_add_sum_toRight]
    simp
  simp_rw [this]
  rw [sum_cycleSets_sum]
  simp only [sum_boole, Nat.cast_id]
  rw [← card_univ, ← card_map (Function.Embedding.inr : M ↪ α ⊕ M)]
  congr 1
  ext x
  rcases x with a | w <;> simp

end ShiftSum

/-! ### Reduction to the fixed transition systems -/

section FixedPoints

open Multidigraph

variable {p : ℕ} [hp : Fact p.Prime] {V E : Type*} [Fintype E] [DecidableEq E] [DecidableEq V]

omit [Fintype E] [DecidableEq E] in
/-- The coefficient of `t ^ k` in a sum of powers `t ^ c(T)` counts the `T` with `c(T) = k`. -/
theorem coeff_sum_X_pow (s : Finset (Perm E)) (k : ℕ) :
    (∑ T ∈ s, (X : ℤ[X]) ^ numCycles T).coeff k = #{T ∈ s | numCycles T = k} := by
  simp [coeff_X_pow, sum_boole, eq_comm]

/-- **Orbits of size `p` vanish.** If a permutation `ρ` of the arcs with `ρ ^ p = 1` is compatible
with an injective map of the vertices, then modulo `p` the circuit partition polynomial only sees
the transition systems commuting with `ρ`. -/
theorem map_circuitPoly_eq_sum_commute (G : Multidigraph V E) {ρV : V → V}
    (hρV : Function.Injective ρV) (ρ : Perm E) (htail : ∀ e, G.tail (ρ e) = ρV (G.tail e))
    (hhead : ∀ e, G.head (ρ e) = ρV (G.head e)) (hρ : ρ ^ p = 1) :
    G.circuitPoly.map (Int.castRingHom (ZMod p)) =
      (∑ T ∈ G.transitionSystems with ρ * T = T * ρ, (X : ℤ[X]) ^ numCycles T).map
        (Int.castRingHom (ZMod p)) := by
  ext k
  rw [coeff_map, coeff_map, coeff_sum_X_pow, circuitPoly, coeff_sum_X_pow, eq_intCast,
    eq_intCast, Int.cast_natCast, Int.cast_natCast, ZMod.natCast_eq_natCast_iff]
  set A : Finset (Perm E) := {T ∈ G.transitionSystems | numCycles T = k}
  have hc : ∀ T ∈ A, ρ * T * ρ⁻¹ ∈ A := by
    intro T hT
    rw [mem_filter] at hT ⊢
    refine ⟨?_, by rw [numCycles_conj]; exact hT.2⟩
    rw [← Equiv.permCongr_eq_mul]
    exact (permCongr_mem_transitionSystems_iff hρV ρ htail hhead T).2 hT.1
  let f : Function.End A := fun T => ⟨ρ * T.1 * ρ⁻¹, hc T.1 T.2⟩
  have hfn : ∀ (n : ℕ) (T : A), ((f ^ n) T).1 = ρ ^ n * T.1 * (ρ ^ n)⁻¹ := by
    intro n T
    induction n with
    | zero => simp; rfl
    | succ n ih =>
      rw [pow_succ']
      change ρ * ((f ^ n) T).1 * ρ⁻¹ = _
      rw [ih, pow_succ', mul_inv_rev]
      group
  have hf : f ^ p ^ 1 = 1 := by
    funext T
    apply Subtype.ext
    rw [pow_one, hfn, hρ]
    simp
    rfl
  have key := Equiv.Perm.card_fixedPoints_modEq (p := p) (n := 1) hf
  rw [Fintype.card_coe] at key
  have hfix : Fintype.card (Function.fixedPoints f) =
      #({T ∈ {T ∈ G.transitionSystems | ρ * T = T * ρ} | numCycles T = k}) := by
    rw [← Fintype.card_coe]
    refine Fintype.card_congr
      { toFun := fun x => ⟨x.1.1, ?_⟩
        invFun := fun y => ⟨⟨y.1, ?_⟩, ?_⟩
        left_inv := fun x => rfl
        right_inv := fun y => rfl }
    · have h1 := x.1.2
      have h2 : ρ * x.1.1 * ρ⁻¹ = x.1.1 := congrArg Subtype.val x.2
      rw [mem_filter] at h1 ⊢
      rw [mem_filter]
      exact ⟨⟨h1.1, (mul_inv_eq_iff_eq_mul.1 h2)⟩, h1.2⟩
    · have h1 := y.2
      rw [mem_filter, mem_filter] at h1
      exact mem_filter.2 ⟨h1.1.1, h1.2⟩
    · have h1 := y.2
      rw [mem_filter, mem_filter] at h1
      apply Subtype.ext
      exact mul_inv_eq_iff_eq_mul.2 h1.1.2
  rw [← hfix]
  exact key

end FixedPoints

/-! ### The graph `K°_{p+m}` with vertices `ZMod p ⊕ M` -/

section LucasGraph

open Multidigraph

/-- The complete directed graph with loops on a type `V`: one arc `(u, v)` for every ordered
pair. -/
def loopsGraph (V : Type*) : Multidigraph V (V × V) where
  tail := Prod.fst
  head := Prod.snd

/-- `j(K°_V) = J_n` for `|V| = n`. -/
theorem circuitPoly_loopsGraph (V : Type*) [Fintype V] [DecidableEq V] {n : ℕ} (e : V ≃ Fin n) :
    (loopsGraph V).circuitPoly = circuitPolyLoops n :=
  (circuitPoly_congr (G := loopsGraph V) (G' := completeLoops n) e.injective (e.prodCongr e)
    (fun _ => rfl) (fun _ => rfl)).symm

variable (p : ℕ) (M : Type*)

/-- The arcs of `K°` on `ZMod p ⊕ M` in coordinates adapted to the rotation of `ZMod p`: an arc
`inl (u, v)` between two vertices of `M`, and arcs `inr (b, q)` attached to the vertex `b` of
`ZMod p`, where the class `q` is `inl (inl δ)` for the arc `b → b + δ`, `inl (inr w)` for the
arc `b → w`, and `inr w` for the arc `w → b`. -/
abbrev LucasArc := (M × M) ⊕ (ZMod p × ((ZMod p ⊕ M) ⊕ M))

/-- The tail of an arc in the coordinates `LucasArc`. -/
def lucasTail : LucasArc p M → ZMod p ⊕ M
  | .inl x => .inr x.1
  | .inr (b, .inl _) => .inl b
  | .inr (_, .inr w) => .inr w

/-- The head of an arc in the coordinates `LucasArc`. -/
def lucasHead : LucasArc p M → ZMod p ⊕ M
  | .inl x => .inr x.2
  | .inr (b, .inl (.inl δ)) => .inl (b + δ)
  | .inr (_, .inl (.inr w)) => .inr w
  | .inr (b, .inr _) => .inl b

/-- `K°` on `ZMod p ⊕ M` in the coordinates `LucasArc`. -/
def lucasGraph : Multidigraph (ZMod p ⊕ M) (LucasArc p M) where
  tail := lucasTail p M
  head := lucasHead p M

/-- The change of coordinates for the arcs. -/
def lucasArcEquiv : (ZMod p ⊕ M) × (ZMod p ⊕ M) ≃ LucasArc p M where
  toFun
    | (.inr u, .inr v) => .inl (u, v)
    | (.inl b, .inl c) => .inr (b, .inl (.inl (c - b)))
    | (.inl b, .inr w) => .inr (b, .inl (.inr w))
    | (.inr w, .inl b) => .inr (b, .inr w)
  invFun
    | .inl x => (.inr x.1, .inr x.2)
    | .inr (b, .inl (.inl δ)) => (.inl b, .inl (b + δ))
    | .inr (b, .inl (.inr w)) => (.inl b, .inr w)
    | .inr (b, .inr w) => (.inr w, .inl b)
  left_inv := by rintro ⟨b | u, c | v⟩ <;> simp
  right_inv := by rintro (⟨u, v⟩ | ⟨b, (δ | w) | w⟩) <;> simp

/-- An arc in the coordinates `LucasArc` runs from its tail to its head. -/
theorem lucasArcEquiv_symm_apply (e : LucasArc p M) :
    (lucasArcEquiv p M).symm e = (lucasTail p M e, lucasHead p M e) := by
  rcases e with ⟨u, v⟩ | ⟨b, (δ | w) | w⟩ <;> rfl

/-- The tail of the arc `(u, v)` is `u`. -/
theorem lucasTail_lucasArcEquiv (x : (ZMod p ⊕ M) × (ZMod p ⊕ M)) :
    lucasTail p M (lucasArcEquiv p M x) = x.1 := by
  rcases x with ⟨b | u, c | v⟩ <;> rfl

/-- The head of the arc `(u, v)` is `v`. -/
theorem lucasHead_lucasArcEquiv (x : (ZMod p ⊕ M) × (ZMod p ⊕ M)) :
    lucasHead p M (lucasArcEquiv p M x) = x.2 := by
  rcases x with ⟨b | u, c | v⟩
  · change Sum.inl (b + (c - b)) = Sum.inl c
    rw [add_sub_cancel]
  all_goals rfl

/-- The rotation `b ↦ b + 1` of `ZMod p`, acting on the arcs. -/
def lucasShift : Perm (LucasArc p M) :=
  Perm.sumCongr 1 (Equiv.prodCongr (Equiv.addRight 1) 1)

/-- The rotation fixes the arcs inside `M`. -/
@[simp]
theorem lucasShift_inl (x : M × M) : lucasShift p M (.inl x) = .inl x := rfl

/-- The rotation moves the vertex of `ZMod p` an arc is attached to. -/
@[simp]
theorem lucasShift_inr (b : ZMod p) (q : (ZMod p ⊕ M) ⊕ M) :
    lucasShift p M (.inr (b, q)) = .inr (b + 1, q) := rfl

/-- Powers of the rotation on the arcs attached to `ZMod p`. -/
theorem lucasShift_pow_inr (n : ℕ) (b : ZMod p) (q : (ZMod p ⊕ M) ⊕ M) :
    (lucasShift p M ^ n) (.inr (b, q)) = .inr (b + n, q) := by
  induction n with
  | zero => simp
  | succ n ih => rw [pow_succ', Perm.mul_apply, ih, lucasShift_inr, Nat.cast_succ, add_assoc]

/-- Powers of the rotation fix the arcs inside `M`. -/
theorem lucasShift_pow_inl (n : ℕ) (x : M × M) : (lucasShift p M ^ n) (.inl x) = .inl x := by
  induction n with
  | zero => rfl
  | succ n ih => rw [pow_succ', Perm.mul_apply, ih, lucasShift_inl]

/-- The rotation has order dividing `p`. -/
theorem lucasShift_pow_p : lucasShift p M ^ p = 1 := by
  ext x
  rcases x with x | ⟨b, q⟩
  · rw [lucasShift_pow_inl]
    rfl
  · rw [lucasShift_pow_inr, ZMod.natCast_self, add_zero]
    rfl

/-- The rotation is compatible with the tails. -/
theorem lucasTail_lucasShift (e : LucasArc p M) :
    lucasTail p M (lucasShift p M e) = Sum.map (· + 1) id (lucasTail p M e) := by
  rcases e with ⟨u, v⟩ | ⟨b, (δ | w) | w⟩ <;> rfl

/-- The rotation is compatible with the heads. -/
theorem lucasHead_lucasShift (e : LucasArc p M) :
    lucasHead p M (lucasShift p M e) = Sum.map (· + 1) id (lucasHead p M e) := by
  rcases e with ⟨u, v⟩ | ⟨b, (δ | w) | w⟩
  · rfl
  · change Sum.inl (b + 1 + δ) = Sum.inl (b + δ + 1)
    rw [add_right_comm]
  · rfl
  · rfl

variable [Fintype M] [DecidableEq M]

/-- The graph `lucasGraph p M` is `K°_{p+m}`. -/
theorem circuitPoly_lucasGraph [NeZero p] :
    (lucasGraph p M).circuitPoly = circuitPolyLoops (p + Fintype.card M) := by
  rw [← circuitPoly_loopsGraph (ZMod p ⊕ M)
    (Fintype.equivFinOfCardEq (by rw [Fintype.card_sum, ZMod.card]))]
  exact circuitPoly_congr (G := loopsGraph _) (G' := lucasGraph p M) (f := id)
    Function.injective_id (lucasArcEquiv p M) (lucasTail_lucasArcEquiv p M)
    (lucasHead_lucasArcEquiv p M)

/-- **Step 1.** Modulo `p`, `J_{p+m}` is the sum over the transition systems commuting with the
rotation. -/
theorem map_circuitPoly_lucasGraph [Fact p.Prime] :
    (lucasGraph p M).circuitPoly.map (Int.castRingHom (ZMod p)) =
      (∑ T ∈ (lucasGraph p M).transitionSystems with lucasShift p M * T = T * lucasShift p M,
        (X : ℤ[X]) ^ numCycles T).map (Int.castRingHom (ZMod p)) :=
  map_circuitPoly_eq_sum_commute (lucasGraph p M)
    (Sum.map_injective.2 ⟨add_left_injective 1, Function.injective_id⟩) (lucasShift p M)
    (lucasTail_lucasShift p M) (lucasHead_lucasShift p M) (lucasShift_pow_p p M)

/-- The displacements of the classes: `δ` for the class of the arcs `b → b + δ`, the shift `κ w`
for the class of the arcs `b → w`, and `0` for the class of the arcs `w → b`. -/
def lucasDisp (κ : M → ZMod p) : (ZMod p ⊕ M) ⊕ M → ZMod p :=
  Sum.elim (Sum.elim id κ) 0

/-- The transition system of `K°_{p+m}` commuting with the rotation which is attached to a
transition system `Φ` of `K°_m`, shifts `κ`, and a permutation `π` of `ZMod p ⊕ M`: at the vertex
`b` of `ZMod p`, an arc of entering class `γ` is followed by the arc of leaving class `π γ`, and
an arc `b → w` is followed by the arc `w → b + κ w`. -/
def lucasSystem (Φ : Perm (M × M)) (κ : M → ZMod p) (π : Perm (ZMod p ⊕ M)) :
    Perm (LucasArc p M) :=
  Perm.sumCongr Φ (skew (insertOut π) (lucasDisp p M κ))

/-- `lucasSystem p M Φ κ π` is a transition system if and only if `Φ` is one of `K°_m`. -/
theorem lucasSystem_mem_transitionSystems_iff [NeZero p] (Φ : Perm (M × M)) (κ : M → ZMod p)
    (π : Perm (ZMod p ⊕ M)) :
    lucasSystem p M Φ κ π ∈ (lucasGraph p M).transitionSystems ↔
      Φ ∈ (loopsGraph M).transitionSystems := by
  simp only [mem_transitionSystems]
  constructor
  · intro h x
    have := h (.inl x)
    simp only [lucasGraph, lucasSystem, Perm.sumCongr_apply, Sum.map_inl, lucasTail,
      lucasHead, Sum.inr.injEq] at this
    exact this
  · intro h e
    rcases e with x | ⟨b, (δ | w) | w⟩
    · simp only [lucasGraph, lucasSystem, Perm.sumCongr_apply, Sum.map_inl, lucasTail, lucasHead]
      exact congrArg Sum.inr (h x)
    · rfl
    · rfl
    · simp [lucasGraph, lucasSystem, lucasTail, lucasHead, lucasDisp]

omit [Fintype M] [DecidableEq M] in
/-- `lucasSystem p M Φ κ π` commutes with the rotation. -/
theorem lucasShift_mul_lucasSystem (Φ : Perm (M × M)) (κ : M → ZMod p) (π : Perm (ZMod p ⊕ M)) :
    lucasShift p M * lucasSystem p M Φ κ π = lucasSystem p M Φ κ π * lucasShift p M := by
  ext x
  rcases x with x | ⟨b, q⟩
  · rfl
  · change Sum.inr (b + lucasDisp p M κ q + 1, insertOut π q) =
      Sum.inr (b + 1 + lucasDisp p M κ q, insertOut π q)
    rw [add_right_comm]

omit [Fintype M] [DecidableEq M] in
/-- The data `(Φ, κ, π)` can be read off from `lucasSystem p M Φ κ π`. -/
theorem lucasSystem_injective {Φ Φ' : Perm (M × M)} {κ κ' : M → ZMod p}
    {π π' : Perm (ZMod p ⊕ M)} (h : lucasSystem p M Φ κ π = lucasSystem p M Φ' κ' π') :
    Φ = Φ' ∧ κ = κ' ∧ π = π' := by
  have hs : ∀ q, (lucasDisp p M κ q, insertOut π q) = (lucasDisp p M κ' q, insertOut π' q) := by
    intro q
    have := congrArg (fun T => T (.inr (0, q))) h
    simp only [lucasSystem, Perm.sumCongr_apply, Sum.map_inr, skew_apply, zero_add,
      Sum.inr.injEq] at this
    exact this
  refine ⟨?_, ?_, ?_⟩
  · refine Equiv.ext fun x => ?_
    have := congrArg (fun T => T (.inl x)) h
    simp only [lucasSystem, Perm.sumCongr_apply, Sum.map_inl, Sum.inl.injEq] at this
    rw [this]
  · funext w
    exact congrArg Prod.fst (hs (.inl (.inr w)))
  · ext γ
    rcases γ with a | w
    · have := congrArg Prod.snd (hs (.inl (.inl a)))
      simp only [insertOut_inl_inl, Sum.inl.injEq] at this
      rw [this]
    · have := congrArg Prod.snd (hs (.inr w))
      simp only [insertOut_inr, Sum.inl.injEq] at this
      rw [this]

omit [Fintype M] [DecidableEq M] in
/-- `swapOut` is an involution. -/
theorem swapOut_mul_swapOut : (swapOut : Perm ((ZMod p ⊕ M) ⊕ M)) * swapOut = 1 := by
  ext x
  rcases x with (a | w) | w <;> rfl

/-- **Step 2.** Every transition system commuting with the rotation is a `lucasSystem`. -/
theorem exists_eq_lucasSystem [Fact p.Prime] {T : Perm (LucasArc p M)}
    (hT : T ∈ (lucasGraph p M).transitionSystems) (hc : lucasShift p M * T = T * lucasShift p M) :
    ∃ Φ κ π, T = lucasSystem p M Φ κ π := by
  have hc' : ∀ e, lucasShift p M (T e) = T (lucasShift p M e) := fun e =>
    congrArg (fun S : Perm (LucasArc p M) => S e) hc
  have hne : ∀ b : ZMod p, b + 1 ≠ b := fun b h => one_ne_zero (add_eq_left.1 h)
  have hfix : ∀ y, lucasShift p M y = y → ∃ x, y = .inl x := by
    rintro (x | ⟨b, q⟩) hy
    · exact ⟨x, rfl⟩
    · rw [lucasShift_inr, Sum.inr.injEq, Prod.mk.injEq] at hy
      exact absurd hy.1 (hne b)
  obtain ⟨Φ, Ψ, rfl⟩ := exists_eq_sumCongr T
    (fun x => by
      obtain ⟨y, hy⟩ := hfix (T (.inl x)) (by rw [hc', lucasShift_inl])
      exact ⟨y, hy⟩)
    (fun y => by
      rcases h : T (.inr y) with x | y'
      · obtain ⟨b, q⟩ := y
        have h1 := hc' (.inr (b, q))
        rw [h, lucasShift_inl, ← h] at h1
        have := T.injective h1
        rw [lucasShift_inr, Sum.inr.injEq, Prod.mk.injEq] at this
        exact absurd this.1.symm (hne b)
      · exact ⟨y', rfl⟩)
  obtain ⟨π', d, rfl⟩ := exists_eq_skew Ψ (fun b q => by
    have h1 := hc' (.inr (b, q))
    simp only [Perm.sumCongr_apply, Sum.map_inr, lucasShift_inr] at h1
    exact (Sum.inr_injective h1).symm)
  rw [mem_transitionSystems] at hT
  have hTS : ∀ q, lucasTail p M (.inr ((skew π' d) (0, q))) = lucasHead p M (.inr (0, q)) :=
    fun q => hT (.inr (0, q))
  simp only [skew_apply, zero_add] at hTS
  -- the conditions imposed on `π'` and `d`
  have c1 : ∀ w, π' (.inl (.inr w)) = .inr w := by
    intro w
    have := hTS (.inl (.inr w))
    rcases h : π' (.inl (.inr w)) with γ | w'
    · rw [h] at this; exact absurd this Sum.inl_ne_inr
    · rw [h] at this; exact congrArg Sum.inr (Sum.inr_injective this)
  have c2 : ∀ a, (∃ γ, π' (.inl (.inl a)) = .inl γ) ∧ d (.inl (.inl a)) = a := by
    intro a
    have := hTS (.inl (.inl a))
    rcases h : π' (.inl (.inl a)) with γ | w'
    · rw [h] at this
      refine ⟨⟨γ, rfl⟩, ?_⟩
      change Sum.inl _ = Sum.inl (0 + a) at this
      rw [zero_add] at this
      exact Sum.inl_injective this
    · rw [h] at this; exact absurd this.symm Sum.inl_ne_inr
  have c3 : ∀ w, (∃ γ, π' (.inr w) = .inl γ) ∧ d (.inr w) = 0 := by
    intro w
    have := hTS (.inr w)
    rcases h : π' (.inr w) with γ | w'
    · rw [h] at this
      exact ⟨⟨γ, rfl⟩, Sum.inl_injective this⟩
    · rw [h] at this; exact absurd this.symm Sum.inl_ne_inr
  obtain ⟨π, φ, hπ⟩ := exists_eq_sumCongr (π' * swapOut)
    (fun γ => by
      rcases γ with a | w
      · exact (c2 a).1
      · exact (c3 w).1)
    (fun w => ⟨w, c1 w⟩)
  have hφ : φ = 1 := by
    ext w
    have := congrArg (fun S : Perm ((ZMod p ⊕ M) ⊕ M) => S (.inr w)) hπ
    simp only [Perm.mul_apply, Perm.sumCongr_apply, Sum.map_inr] at this
    change π' (.inl (.inr w)) = _ at this
    rw [c1] at this
    exact (Sum.inr_injective this).symm
  refine ⟨Φ, fun w => d (.inl (.inr w)), π, ?_⟩
  have hins : insertOut π = π' := by
    rw [insertOut, ← hφ, ← hπ, mul_assoc, swapOut_mul_swapOut, mul_one]
  have hd : lucasDisp p M (fun w => d (.inl (.inr w))) = d := by
    funext q
    rcases q with (a | w) | w
    · exact (c2 a).2.symm
    · rfl
    · exact (c3 w).2.symm
  rw [lucasSystem, hins, hd]

/-- **Steps 2 and 3.** The sum over the transition systems commuting with the rotation factors
as `J_m` times a sum over shifts `κ` and permutations `π`. -/
theorem sum_commute_lucasGraph [Fact p.Prime] :
    ∑ T ∈ (lucasGraph p M).transitionSystems with lucasShift p M * T = T * lucasShift p M,
        (X : ℤ[X]) ^ numCycles T =
      (loopsGraph M).circuitPoly * ∑ κ : M → ZMod p, ∑ π : Perm (ZMod p ⊕ M),
        X ^ numCycles (skew (insertOut π) (lucasDisp p M κ)) := by
  have hR : (loopsGraph M).circuitPoly * ∑ κ : M → ZMod p, ∑ π : Perm (ZMod p ⊕ M),
        (X : ℤ[X]) ^ numCycles (skew (insertOut π) (lucasDisp p M κ)) =
      ∑ x ∈ (loopsGraph M).transitionSystems ×ˢ
        (univ : Finset ((M → ZMod p) × Perm (ZMod p ⊕ M))),
        X ^ numCycles (lucasSystem p M x.1 x.2.1 x.2.2) := by
    rw [sum_product, circuitPoly, sum_mul]
    refine sum_congr rfl fun Φ _ => ?_
    rw [mul_sum, ← univ_product_univ, sum_product]
    refine sum_congr rfl fun κ _ => ?_
    rw [mul_sum]
    refine sum_congr rfl fun π _ => ?_
    rw [lucasSystem, numCycles_sumCongr, pow_add]
  rw [hR]
  refine (sum_bij (fun x _ => lucasSystem p M x.1 x.2.1 x.2.2) ?_ ?_ ?_ ?_).symm
  · intro x hx
    rw [mem_product] at hx
    exact mem_filter.2 ⟨(lucasSystem_mem_transitionSystems_iff p M _ _ _).2 hx.1,
      lucasShift_mul_lucasSystem p M _ _ _⟩
  · intro x _ y _ h
    obtain ⟨h1, h2, h3⟩ := lucasSystem_injective p M h
    exact Prod.ext h1 (Prod.ext h2 h3)
  · intro T hT
    rw [mem_filter] at hT
    obtain ⟨Φ, κ, π, rfl⟩ := exists_eq_lucasSystem p M hT.1 hT.2
    exact ⟨(Φ, κ, π), mem_product.2 ⟨(lucasSystem_mem_transitionSystems_iff p M _ _ _).1 hT.1,
      mem_univ _⟩, rfl⟩
  · intro x _
    rfl

end LucasGraph

/-! ### Theorem 3.1 -/

section Main

variable (p : ℕ) [hp : Fact p.Prime]

/-- The weight `f(V)` of a cycle with total displacement `V ∈ ZMod p`: `t ^ p` if `V = 0` and `t`
otherwise. -/
noncomputable def lucasWeight (R : Type*) [Semiring R] (V : ZMod p) : R[X] :=
  if V = 0 then X ^ p else X

/-- `Z(t) = ∑_τ ∏_C f(V_C)`, the sum over the permutations `τ` of `ZMod p` of the product over the
cycles `C` of `τ` of `f(V_C)`, where `V_C` is the sum of the elements of `C`. -/
noncomputable def lucasZ : ℤ[X] :=
  ∑ τ : Perm (ZMod p), ∏ C ∈ cycleSets τ, lucasWeight p ℤ (∑ x ∈ C, x)

/-- Reducing `f(V)` modulo `p`. -/
theorem map_lucasWeight (V : ZMod p) :
    (lucasWeight p ℤ V).map (Int.castRingHom (ZMod p)) = lucasWeight p (ZMod p) V := by
  unfold lucasWeight
  split_ifs <;> simp

/-- `∑_V f(V) = t ^ p - t` modulo `p`. -/
theorem sum_lucasWeight : ∑ V : ZMod p, lucasWeight p (ZMod p) V = X ^ p - X := by
  have h : ∀ V : ZMod p, lucasWeight p (ZMod p) V = X + if V = 0 then X ^ p - X else 0 := by
    intro V
    unfold lucasWeight
    split_ifs <;> ring
  simp_rw [h]
  rw [sum_add_distrib, sum_const, card_univ, ZMod.card, sum_ite_eq' univ (0 : ZMod p)]
  simp only [mem_univ, ↓reduceIte, nsmul_eq_mul, CharP.cast_eq_zero, zero_mul, zero_add]

/-- Modulo `p`, substituting `t + c` for `t` adds `c` to `f`, since `(t + c) ^ p = t ^ p + c`. -/
theorem lucasWeight_comp (c : ZMod p) (V : ZMod p) :
    (lucasWeight p (ZMod p) V).comp (X + C c) = lucasWeight p (ZMod p) V + C c := by
  unfold lucasWeight
  split_ifs
  · rw [pow_comp, X_comp, add_pow_char, ← C_pow, ZMod.pow_card]
  · rw [X_comp]

variable {M : Type*} [Fintype M] [DecidableEq M]

/-- **Step 3.** The cycles of the transition system attached to `κ` and `π`, counted by the
displacements of the cycles of `π`. -/
theorem X_pow_numCycles_lucas (κ : M → ZMod p) (π : Perm (ZMod p ⊕ M)) :
    (X : ℤ[X]) ^ numCycles (skew (insertOut π) (lucasDisp p M κ)) =
      ∏ C ∈ cycleSets π, lucasWeight p ℤ (∑ x ∈ C, Sum.elim id κ x) := by
  rw [numCycles_skew, lucasDisp,
    sum_cycleSets_insertOut π (Sum.elim id κ) (fun V => if V = 0 then p else 1),
    ← prod_pow_eq_pow_sum]
  refine prod_congr rfl fun C _ => ?_
  unfold lucasWeight
  split_ifs <;> simp

variable (M) in
/-- Theorem 3.1 for a vertex set `ZMod p ⊕ M`, before the identification with `Z(t + m)`:
`J_{p+m} ≡ J_m (t ^ p - t) ^ m ∑_τ ∏_C (f(V_C) + m)` modulo `p`, with `m = |M|`. -/
theorem map_circuitPolyLoops_add_card :
    (circuitPolyLoops (p + Fintype.card M)).map (Int.castRingHom (ZMod p)) =
      (circuitPolyLoops (Fintype.card M)).map (Int.castRingHom (ZMod p)) *
        (X ^ p - X) ^ Fintype.card M *
        ∑ τ : Perm (ZMod p), ∏ C ∈ cycleSets τ,
          (lucasWeight p (ZMod p) (∑ x ∈ C, x) + (Fintype.card M : (ZMod p)[X])) := by
  rw [← circuitPoly_lucasGraph, map_circuitPoly_lucasGraph, sum_commute_lucasGraph,
    Polynomial.map_mul, ← circuitPoly_loopsGraph M (Fintype.equivFin M), mul_assoc]
  congr 1
  simp_rw [Polynomial.map_sum, X_pow_numCycles_lucas, Polynomial.map_prod, map_lucasWeight]
  rw [sum_comm]
  simp_rw [sum_shifts_prod_cycleSets_charP (R := (ZMod p)[X]) id
    (fun V => lucasWeight p (ZMod p) V)]
  rw [← mul_sum, sum_lucasWeight, sum_prod_markedWeight]
  rfl

/-- **Theorem 3.1**, second statement: `J_p ≡ Z` coefficientwise modulo `p`, where
`Z(t) = ∑_τ ∏_C f(V_C)` is `lucasZ p`. -/
theorem map_circuitPolyLoops_prime :
    (circuitPolyLoops p).map (Int.castRingHom (ZMod p)) =
      (lucasZ p).map (Int.castRingHom (ZMod p)) := by
  have h := map_circuitPolyLoops_add_card p (Fin 0)
  simp only [Fintype.card_fin, add_zero, pow_zero, mul_one, Nat.cast_zero, circuitPolyLoops_zero,
    Polynomial.map_one, one_mul] at h
  rw [h, lucasZ, Polynomial.map_sum]
  simp_rw [Polynomial.map_prod, map_lucasWeight]

/-- **Theorem 3.1** (Lucas congruence). For a prime `p` and `m ≥ 0`, coefficientwise modulo `p`,
`J_{p+m}(t) ≡ J_p(t + m) J_m(t) (t ^ p - t) ^ m`, with `J_0 = 1`. -/
theorem circuitPolyLoops_add_modEq (m : ℕ) :
    (circuitPolyLoops (p + m)).map (Int.castRingHom (ZMod p)) =
      ((circuitPolyLoops p).map (Int.castRingHom (ZMod p))).comp (X + C (m : ZMod p)) *
        (circuitPolyLoops m).map (Int.castRingHom (ZMod p)) * (X ^ p - X) ^ m := by
  have h := map_circuitPolyLoops_add_card p (Fin m)
  rw [Fintype.card_fin] at h
  rw [h, map_circuitPolyLoops_prime, lucasZ, Polynomial.map_sum, Polynomial.sum_comp]
  simp_rw [Polynomial.map_prod, Polynomial.prod_comp, map_lucasWeight, lucasWeight_comp,
    ← map_natCast C m]
  ring

end Main

end AlonTarsiOrders
