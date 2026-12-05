/-
Copyright (c) 2026 Nils Juenemann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Nils Juenemann
-/
import Mathlib

/-!
# The circuit partition polynomial

This file sets up the circuit partition polynomial of Section 2 of the paper "The Alon-Tarsi
conjecture at orders 26, 94 and 118" and proves Lemma 2.1 (loops).

A directed multigraph `G` (loops and parallel arcs allowed) is given by maps `tail head : E → V`
on a finite arc type `E`. A transition system is a permutation `T` of `E` with
`tail (T e) = head e` for all `e`; for an Eulerian graph these are the choices, at every vertex, of
a bijection from the entering to the leaving arcs. Its cycles are closed trails partitioning the
arcs, and `numCycles T` is their number. The circuit partition polynomial is
`j(G; t) = ∑_T t ^ c(T)`. We write `j_n = j(K_n^*)` and `J_n = j(K_n°)` for the complete directed
graphs on `n` vertices without and with loops.

## Main definitions

* `AlonTarsiOrders.numCycles`: the number of cycles of a permutation, fixed points included.
* `AlonTarsiOrders.Multidigraph`, `Multidigraph.IsTransitionSystem`,
  `Multidigraph.transitionSystems`, `Multidigraph.circuitPoly`.
* `AlonTarsiOrders.circuitPolyStar n` (`j_n`) and `AlonTarsiOrders.circuitPolyLoops n` (`J_n`).

## Main results

* `Multidigraph.circuitPoly_eq_mul_deleteArc`: Lemma 2.1, `j(G; t) = (t + d - 1) j(G - ℓ; t)` for a
  loop `ℓ` at a vertex of in-degree `d`.
* `circuitPolyLoops_eq`: Lemma 2.1, second statement, `J_n(t) = (t + n - 1) ^ n j_n(t)`.
* `Multidigraph.card_transitionSystems`: an Eulerian graph has `∏_v (deg v)!` transition systems;
  `circuitPolyStar_eval_one`: `j_n(1) = ((n - 1)!) ^ n`, equation (2.1).
* `natDegree_circuitPolyStar`: `deg j_n = n (n - 1) / 2`.
* `Multidigraph.circuitPoly_congr`, `numCycles_conj`, `sign_eq_neg_one_pow_numCycles`,
  `numCycles_eq_card_cycleType_add`: invariance and comparison with Mathlib's cycle type.
-/

namespace AlonTarsiOrders

open Finset Polynomial Equiv
open scoped Nat

/-! ### Number of cycles of a permutation -/

section NumCycles

variable {α β : Type*}

/-- The number of cycles of a permutation, fixed points included: the number of classes of the
relation `Equiv.Perm.SameCycle`. -/
noncomputable def numCycles (σ : Perm α) : ℕ :=
  Nat.card (Quotient (Perm.SameCycle.setoid σ))

/-- Transport of the relation `SameCycle` along a bijection. -/
theorem sameCycle_permCongr (e : α ≃ β) (σ : Perm α) (x y : α) :
    (e.permCongr σ).SameCycle (e x) (e y) ↔ σ.SameCycle x y := by
  have hpow : ∀ i : ℤ, (e.permCongr σ) ^ i = e.permCongr (σ ^ i) := fun i =>
    (map_zpow e.permCongrHom σ i).symm
  refine exists_congr fun i => ?_
  rw [hpow, Equiv.permCongr_apply, Equiv.symm_apply_apply, e.apply_eq_iff_eq]

/-- The number of cycles is invariant under transport of a permutation along a bijection. -/
theorem numCycles_permCongr (e : α ≃ β) (σ : Perm α) :
    numCycles (e.permCongr σ) = numCycles σ :=
  (Nat.card_congr (Quotient.congr e fun x y => (sameCycle_permCongr e σ x y).symm)).symm

/-- The number of cycles is invariant under conjugation. -/
theorem numCycles_conj (g σ : Perm α) : numCycles (g * σ * g⁻¹) = numCycles σ := by
  rw [← Equiv.permCongr_eq_mul, numCycles_permCongr]

variable [DecidableEq α]

/-- The permutation of `{x // x ≠ a}` obtained from `σ` by skipping `a`: it sends `x` to `σ x`,
unless `σ x = a`, in which case it sends `x` to `σ a`. -/
def skip (σ : Perm α) (a : α) : Perm {x // x ≠ a} :=
  (swap a (σ a) * σ).subtypePerm (fun x => by
    simp only [Perm.mul_apply, ne_eq]
    constructor
    · intro h hx
      subst hx
      simp at h
    · intro hx h
      rw [swap_apply_eq_iff, swap_apply_left] at h
      exact hx (σ.injective h))

/-- The explicit formula for `skip`. -/
theorem skip_apply (σ : Perm α) (a : α) (x : {x // x ≠ a}) :
    (skip σ a x : α) = if σ x = a then σ a else σ x := by
  simp only [skip, Perm.subtypePerm_apply, Perm.mul_apply, swap_apply_def]
  split_ifs with h1 h2 <;> try rfl
  exact absurd (σ.injective h2) x.2

/-- Two elements different from `a` lie in the same cycle of `skip σ a` if and only if they lie in
the same cycle of `σ`. -/
theorem sameCycle_skip_iff [Finite α] (σ : Perm α) (a : α) (x y : {x // x ≠ a}) :
    (skip σ a).SameCycle x y ↔ σ.SameCycle x y := by
  constructor
  · intro h
    obtain ⟨n, rfl⟩ := h.exists_nat_pow_eq
    clear h
    induction n with
    | zero => exact Perm.SameCycle.refl _ _
    | succ n ih =>
      rw [pow_succ', Perm.mul_apply, skip_apply]
      split_ifs with hz
      · have h2 := Perm.sameCycle_apply_right.2 (Perm.sameCycle_apply_right.2 ih)
        rwa [hz] at h2
      · exact Perm.sameCycle_apply_right.2 ih
  · intro h
    obtain ⟨n, hn⟩ := h.exists_nat_pow_eq
    suffices key : ∀ n : ℕ, ∀ hn : (σ ^ n) x ≠ a, (skip σ a).SameCycle x ⟨(σ ^ n) x, hn⟩ by
      have := key n (by rw [hn]; exact y.2)
      convert this using 1
      exact Subtype.ext hn.symm
    intro n
    induction n using Nat.strong_induction_on with
    | _ n ih =>
      intro hn
      rcases n with _ | n
      · exact Perm.SameCycle.refl _ _
      by_cases hz : (σ ^ n) x = a
      · rcases n with _ | m
        · exact absurd hz x.2
        have hw : (σ ^ m) x ≠ a := by
          intro hw
          have hfix : σ a = a := by
            rw [pow_succ', Perm.mul_apply, hw] at hz
            exact hz
          have : (σ ^ (m + 1)) x = (σ ^ (m + 1)) a := by
            rw [hz, Perm.pow_apply_eq_self_of_apply_eq_self hfix]
          exact x.2 ((σ ^ (m + 1)).injective this)
        have h1 := ih m (by omega) hw
        have hσw : σ ((σ ^ m) x) = a := by rw [pow_succ', Perm.mul_apply] at hz; exact hz
        have h2 := (Perm.sameCycle_apply_right (f := skip σ a)).2 h1
        convert h2 using 1
        apply Subtype.ext
        rw [skip_apply]
        simp only [hσw, ↓reduceIte]
        rw [pow_succ', Perm.mul_apply, pow_succ', Perm.mul_apply, hσw]
      · have h1 := ih n (by omega) hz
        have h2 := (Perm.sameCycle_apply_right (f := skip σ a)).2 h1
        convert h2 using 1
        apply Subtype.ext
        rw [skip_apply]
        have : σ ((σ ^ n) x) ≠ a := by rw [← Perm.mul_apply, ← pow_succ']; exact hn
        simp only [this, ↓reduceIte]
        rw [pow_succ', Perm.mul_apply]

/-- Skipping `a` removes one cycle if `a` is a fixed point of `σ` and keeps the number of cycles
otherwise. -/
theorem numCycles_eq_numCycles_skip_add [Finite α] (σ : Perm α) (a : α) :
    numCycles σ = numCycles (skip σ a) + if σ a = a then 1 else 0 := by
  classical
  let Φ : Quotient (Perm.SameCycle.setoid (skip σ a)) → Quotient (Perm.SameCycle.setoid σ) :=
    Quotient.map' (fun x => (x : α)) (fun x y h => (sameCycle_skip_iff σ a x y).1 h)
  have hΦ : ∀ x, Φ (Quotient.mk _ x) = Quotient.mk _ (x : α) := fun _ => rfl
  have hinj : Function.Injective Φ := by
    intro p q h
    induction p using Quotient.inductionOn
    induction q using Quotient.inductionOn
    rw [hΦ, hΦ] at h
    exact Quotient.sound ((sameCycle_skip_iff σ a _ _).2 (Quotient.exact h))
  split_ifs with hfix
  · let Ψ : Option (Quotient (Perm.SameCycle.setoid (skip σ a))) →
        Quotient (Perm.SameCycle.setoid σ) := fun o => o.elim (Quotient.mk _ a) Φ
    have hbij : Function.Bijective Ψ := by
      constructor
      · have hne : ∀ y, Φ y ≠ Quotient.mk _ a := by
          intro y h
          induction y using Quotient.inductionOn with
          | h y =>
            rw [hΦ] at h
            exact y.2 ((Quotient.exact h).eq_of_right hfix)
        rintro (_ | p) (_ | q) h
        · rfl
        · exact absurd h.symm (hne q)
        · exact absurd h (hne p)
        · exact congrArg some (hinj h)
      · intro q
        induction q using Quotient.inductionOn with
        | h y =>
          by_cases hy : y = a
          · exact ⟨none, by subst hy; rfl⟩
          · exact ⟨some (Quotient.mk _ ⟨y, hy⟩), rfl⟩
    rw [numCycles, numCycles, ← Nat.card_congr (Equiv.ofBijective Ψ hbij), Finite.card_option]
  · have hbij : Function.Bijective Φ := by
      refine ⟨hinj, fun q => ?_⟩
      induction q using Quotient.inductionOn with
      | h y =>
        by_cases hy : y = a
        · refine ⟨Quotient.mk _ ⟨σ a, fun h => hfix h⟩, ?_⟩
          rw [hΦ]
          subst hy
          exact Quotient.sound (Perm.sameCycle_apply_right.2 (Perm.SameCycle.refl _ _)).symm
        · exact ⟨Quotient.mk _ ⟨y, hy⟩, rfl⟩
    rw [numCycles, numCycles, Nat.card_congr (Equiv.ofBijective Φ hbij), add_zero]

/-- `Perm.ofSubtype` on an element different from `a`. -/
theorem ofSubtype_apply_of_ne {a : α} (τ : Perm {x // x ≠ a}) {x : α} (hx : x ≠ a) :
    Perm.ofSubtype τ x = τ ⟨x, hx⟩ :=
  Perm.ofSubtype_apply_of_mem τ hx

/-- `Perm.ofSubtype` fixes the omitted point `a`. -/
theorem ofSubtype_apply_self (a : α) (τ : Perm {x // x ≠ a}) : Perm.ofSubtype τ a = a :=
  Perm.ofSubtype_apply_of_not_mem τ (p := fun x => x ≠ a) (by simp)

/-- Skipping the fixed point of an extension by the identity gives back the permutation. -/
theorem skip_ofSubtype (a : α) (τ : Perm {x // x ≠ a}) : skip (Perm.ofSubtype τ) a = τ := by
  ext x
  simp only [skip_apply, Perm.ofSubtype_apply_coe, (τ x).2, ↓reduceIte]

/-- If `σ` fixes `a`, then `σ` is the extension of `skip σ a` by the identity. -/
theorem ofSubtype_skip_of_apply_eq (σ : Perm α) {a : α} (h : σ a = a) :
    Perm.ofSubtype (skip σ a) = σ := by
  ext x
  by_cases hx : x = a
  · rw [hx, ofSubtype_apply_self, h]
  · rw [ofSubtype_apply_of_ne _ hx, skip_apply]
    have : σ x ≠ a := fun h' => hx (σ.injective (h'.trans h.symm))
    simp [this]

/-- Inserting `a` after `e`: the image of `a` is the old image of `e`. -/
theorem ofSubtype_mul_swap_apply_self (a : α) (τ : Perm {x // x ≠ a}) (e : {x // x ≠ a}) :
    (Perm.ofSubtype τ * swap (e : α) a) a = τ e := by
  rw [Perm.mul_apply, swap_apply_right, Perm.ofSubtype_apply_coe]

/-- Inserting `a` after `e`: the image of `e` is `a`. -/
theorem ofSubtype_mul_swap_apply_arc (a : α) (τ : Perm {x // x ≠ a}) (e : {x // x ≠ a}) :
    (Perm.ofSubtype τ * swap (e : α) a) e = a := by
  rw [Perm.mul_apply, swap_apply_left, ofSubtype_apply_self]

/-- Inserting `a` after `e` does not change the images of the other elements. -/
theorem ofSubtype_mul_swap_apply_of_ne (a : α) (τ : Perm {x // x ≠ a}) (e : {x // x ≠ a})
    (x : {x // x ≠ a}) (hx : x ≠ e) :
    (Perm.ofSubtype τ * swap (e : α) a) x = τ x := by
  rw [Perm.mul_apply, swap_apply_of_ne_of_ne (fun h => hx (Subtype.ext h)) x.2,
    Perm.ofSubtype_apply_coe]

/-- Inserting `a` after `e` and then skipping `a` gives back the permutation. -/
theorem skip_ofSubtype_mul_swap (a : α) (τ : Perm {x // x ≠ a}) (e : {x // x ≠ a}) :
    skip (Perm.ofSubtype τ * swap (e : α) a) a = τ := by
  ext x
  rw [skip_apply]
  by_cases hx : x = e
  · subst hx
    simp only [ofSubtype_mul_swap_apply_arc, ↓reduceIte, ofSubtype_mul_swap_apply_self]
  · simp only [ofSubtype_mul_swap_apply_of_ne a τ e x hx, (τ x).2, ↓reduceIte]

/-- If `σ` moves `a`, then `σ` is obtained from `skip σ a` by inserting `a` after `σ⁻¹ a`. -/
theorem ofSubtype_skip_mul_swap (σ : Perm α) {a : α} (h : σ a ≠ a) :
    Perm.ofSubtype (skip σ a) * swap (σ⁻¹ a) a = σ := by
  have he : σ⁻¹ a ≠ a := fun h' => h (by rw [Perm.inv_eq_iff_eq] at h'; exact h'.symm)
  ext x
  rw [Perm.mul_apply]
  by_cases hx : x = a
  · rw [hx, swap_apply_right, ofSubtype_apply_of_ne _ he, skip_apply]
    simp
  · by_cases hx' : x = σ⁻¹ a
    · rw [hx', swap_apply_left, ofSubtype_apply_self]
      simp
    · rw [swap_apply_of_ne_of_ne hx' hx, ofSubtype_apply_of_ne _ hx, skip_apply]
      have : σ x ≠ a := fun h' => hx' (by rw [← h']; simp)
      simp [this]

section CycleType

variable [Fintype α]

/-- The cycles of `σ` of length at least `2` together with the fixed points of `σ` are in
bijection with the classes of `SameCycle σ`. -/
theorem numCycles_eq_card_cycleType_add (σ : Perm α) :
    numCycles σ = Multiset.card σ.cycleType + (Fintype.card α - #σ.support) := by
  classical
  let f : α → {c // c ∈ σ.cycleFactorsFinset} ⊕ Function.fixedPoints σ := fun x =>
    if h : σ x = x then Sum.inr ⟨x, h⟩
    else Sum.inl ⟨σ.cycleOf x, Perm.cycleOf_mem_cycleFactorsFinset_iff.2 (Perm.mem_support.2 h)⟩
  have hf : ∀ x y, σ.SameCycle x y → f x = f y := by
    intro x y h
    by_cases hx : σ x = x
    · have := h.eq_of_left hx
      subst this
      rfl
    · have hy : σ y ≠ y := fun hy => hx (h.apply_eq_self_iff.2 hy)
      simp only [f, hx, hy, dite_false, Sum.inl.injEq, Subtype.mk.injEq]
      exact h.cycleOf_eq
  let F : Quotient (Perm.SameCycle.setoid σ) → {c // c ∈ σ.cycleFactorsFinset} ⊕
      Function.fixedPoints σ := Quotient.lift f hf
  have hF : Function.Bijective F := by
    constructor
    · intro p q hpq
      induction p using Quotient.inductionOn with
      | h x =>
      induction q using Quotient.inductionOn with
      | h y =>
      change f x = f y at hpq
      apply Quotient.sound
      change σ.SameCycle x y
      by_cases hx : σ x = x <;> by_cases hy : σ y = y <;>
        simp only [f, hx, hy, dite_true, dite_false, reduceCtorEq, Sum.inl.injEq,
          Sum.inr.injEq, Subtype.mk.injEq] at hpq
      · obtain rfl : x = y := congrArg Subtype.val hpq
        exact Perm.SameCycle.refl _ _
      · have hmem : y ∈ (σ.cycleOf y).support := Perm.mem_support_cycleOf_iff.2
          ⟨Perm.SameCycle.refl _ _, Perm.mem_support.2 hy⟩
        rw [← hpq] at hmem
        exact (Perm.mem_support_cycleOf_iff.1 hmem).1
    · rintro (⟨c, hc⟩ | ⟨x, hx⟩)
      · obtain ⟨a, ha⟩ := (Perm.mem_cycleFactorsFinset_iff.1 hc).1.nonempty_support
        have haσ : σ a ≠ a := Perm.mem_support.1 (Perm.mem_cycleFactorsFinset_support_le hc ha)
        refine ⟨Quotient.mk _ a, ?_⟩
        change f a = _
        simp only [f, haσ, dite_false, Sum.inl.injEq, Subtype.mk.injEq]
        exact (Perm.cycle_is_cycleOf ha hc).symm
      · refine ⟨Quotient.mk _ x, ?_⟩
        change f x = _
        have hx' : σ x = x := hx
        simp [f, hx']
  rw [numCycles, Nat.card_congr (Equiv.ofBijective F hF), Nat.card_sum, Nat.card_eq_fintype_card,
    Nat.card_eq_fintype_card, Fintype.card_coe, Perm.card_fixedPoints, Perm.sum_cycleType,
    Perm.cycleType_def, Multiset.card_map]
  rfl

/-- The sign of a permutation in terms of its number of cycles. -/
theorem sign_eq_neg_one_pow_numCycles (σ : Perm α) :
    (Perm.sign σ : ℤ) = (-1) ^ (Fintype.card α + numCycles σ) := by
  classical
  rw [Perm.sign_of_cycleType, numCycles_eq_card_cycleType_add, Perm.sum_cycleType]
  obtain ⟨k, hk⟩ := Nat.exists_eq_add_of_le (card_le_univ σ.support)
  rw [hk, Nat.add_sub_cancel_left]
  have : #σ.support + k + (Multiset.card σ.cycleType + k) =
      (#σ.support + Multiset.card σ.cycleType) + 2 * k := by ring
  rw [this, pow_add (-1 : ℤ), pow_mul]
  simp

/-- A permutation without fixed points has at most `|α| / 2` cycles. -/
theorem two_mul_numCycles_le (σ : Perm α) (hσ : ∀ x, σ x ≠ x) :
    2 * numCycles σ ≤ Fintype.card α := by
  classical
  have hsupp : σ.support = univ := by
    ext x; simp [hσ x]
  rw [numCycles_eq_card_cycleType_add, hsupp, card_univ, Nat.sub_self, add_zero]
  have h1 : Multiset.card σ.cycleType • 2 ≤ σ.cycleType.sum :=
    Multiset.card_nsmul_le_sum fun x hx => Perm.two_le_of_mem_cycleType hx
  rw [Perm.sum_cycleType, hsupp, card_univ, smul_eq_mul] at h1
  omega

/-- A fixed-point-free involution has exactly `|α| / 2` cycles. -/
theorem two_mul_numCycles_of_involutive (σ : Perm α) (h2 : σ * σ = 1) (hσ : ∀ x, σ x ≠ x) :
    2 * numCycles σ = Fintype.card α := by
  classical
  have hsupp : σ.support = univ := by
    ext x; simp [hσ x]
  have hord : orderOf σ ∣ 2 := orderOf_dvd_of_pow_eq_one (by rw [sq, h2])
  have hall : ∀ m ∈ σ.cycleType, m = 2 := fun m hm =>
    Nat.le_antisymm (Nat.le_of_dvd two_pos ((Perm.dvd_of_mem_cycleType hm).trans hord))
      (Perm.two_le_of_mem_cycleType hm)
  have hrep : σ.cycleType = Multiset.replicate (Multiset.card σ.cycleType) 2 :=
    Multiset.eq_replicate.2 ⟨rfl, hall⟩
  have hsum := Perm.sum_cycleType σ
  rw [hrep, Multiset.sum_replicate, smul_eq_mul, hsupp, card_univ] at hsum
  rw [numCycles_eq_card_cycleType_add, hsupp, card_univ, Nat.sub_self, add_zero]
  linarith

end CycleType

end NumCycles

/-! ### Directed multigraphs, transition systems and the circuit partition polynomial -/

/-- A directed multigraph with vertex type `V` and arc type `E`: each arc `e` runs from `tail e` to
`head e`. Loops and parallel arcs are allowed. -/
structure Multidigraph (V E : Type*) where
  /-- The vertex an arc leaves. -/
  tail : E → V
  /-- The vertex an arc enters. -/
  head : E → V

namespace Multidigraph

variable {V E : Type*} (G : Multidigraph V E)

/-- A transition system is a permutation `T` of the arcs such that each arc `e` is followed by an
arc `T e` leaving the head of `e`. For an Eulerian graph these are the choices, at every vertex `v`,
of a bijection from the arcs entering `v` to the arcs leaving `v`. -/
def IsTransitionSystem (T : Perm E) : Prop :=
  ∀ e, G.tail (T e) = G.head e

/-- The graph with the arc `ℓ` removed. -/
def deleteArc (ℓ : E) : Multidigraph V {e // e ≠ ℓ} where
  tail e := G.tail e
  head e := G.head e

variable [Fintype E] [DecidableEq V]

/-- The in-degree of a vertex: the number of arcs entering it (a loop counts once). -/
def inDeg (v : V) : ℕ := #(univ.filter fun e => G.head e = v)

/-- The out-degree of a vertex: the number of arcs leaving it (a loop counts once). -/
def outDeg (v : V) : ℕ := #(univ.filter fun e => G.tail e = v)

/-- A directed multigraph is Eulerian if every vertex has equal in-degree and out-degree. -/
def IsEulerian : Prop := ∀ v, G.inDeg v = G.outDeg v

/-- Being a transition system is decidable. -/
instance : DecidablePred G.IsTransitionSystem := fun _ => Fintype.decidableForallFintype

variable [DecidableEq E]

/-- The finite set of transition systems. -/
def transitionSystems : Finset (Perm E) := univ.filter G.IsTransitionSystem

/-- Membership in `transitionSystems`. -/
@[simp]
theorem mem_transitionSystems {T : Perm E} :
    T ∈ G.transitionSystems ↔ ∀ e, G.tail (T e) = G.head e := by
  simp [transitionSystems, IsTransitionSystem]

/-- The circuit partition polynomial `j(G; t) = ∑_T t ^ c(T)`, the sum over all transition systems
`T` of `G`, where `c(T)` is the number of closed trails (cycles of `T`). -/
noncomputable def circuitPoly : ℤ[X] :=
  ∑ T ∈ G.transitionSystems, X ^ numCycles T

/-- The value at `1` is the number of transition systems. -/
theorem circuitPoly_eval_one : G.circuitPoly.eval 1 = #G.transitionSystems := by
  simp [circuitPoly, eval_finsetSum]

/-- The coefficient of `t ^ k` in `j(G; t)` is the number of transition systems with `k` closed
trails. -/
theorem coeff_circuitPoly (k : ℕ) :
    G.circuitPoly.coeff k = #{T ∈ G.transitionSystems | numCycles T = k} := by
  simp [circuitPoly, coeff_X_pow, sum_boole, eq_comm]

/-! ### Counting transition systems -/

section Count

/-- Transition systems are the same as families of bijections, at every vertex `v`, from the arcs
entering `v` to the arcs leaving `v`. -/
def transitionSystemEquiv :
    {T : Perm E // G.IsTransitionSystem T} ≃
      ∀ v, {e // G.head e = v} ≃ {e // G.tail e = v} where
  toFun T v := (T : Perm E).subtypeEquiv fun e => by rw [T.2 e]
  invFun F := ⟨Equiv.ofFiberEquiv F, fun e => Equiv.ofFiberEquiv_map F e⟩
  left_inv T := by
    apply Subtype.ext
    ext e
    simp [Equiv.ofFiberEquiv]
  right_inv F := by
    funext v
    ext ⟨e, he⟩
    subst he
    rfl

variable [Fintype V]

/-- The number of transition systems of an Eulerian graph is `∏_v (deg v)!`. -/
theorem card_transitionSystems (hG : G.IsEulerian) :
    #G.transitionSystems = ∏ v, (G.inDeg v)! := by
  classical
  have h1 : #G.transitionSystems = Fintype.card {T : Perm E // G.IsTransitionSystem T} := by
    rw [Fintype.card_subtype]
    rfl
  rw [h1, Fintype.card_congr (transitionSystemEquiv G), Fintype.card_pi]
  refine prod_congr rfl fun v _ => ?_
  have hin : Fintype.card {e // G.head e = v} = G.inDeg v := by
    rw [Fintype.card_subtype]; rfl
  have hout : Fintype.card {e // G.tail e = v} = G.outDeg v := by
    rw [Fintype.card_subtype]; rfl
  rw [Fintype.card_equiv (Fintype.equivOfCardEq (by rw [hin, hout, hG v])), hin]

/-- The value of the circuit partition polynomial of an Eulerian graph at `1` is
`∏_v (deg v)!`. -/
theorem circuitPoly_eval_one_of_isEulerian (hG : G.IsEulerian) :
    G.circuitPoly.eval 1 = ∏ v, ((G.inDeg v)! : ℤ) := by
  rw [circuitPoly_eval_one, card_transitionSystems G hG]
  push_cast
  rfl

end Count

/-! ### Lemma 2.1: removing a loop -/

section Loop

variable {G} {ℓ : E} {v : V}

/-- Skipping a loop in a transition system of `G` gives a transition system of `G - ℓ`. -/
theorem skip_mem_transitionSystems (hloop : G.tail ℓ = G.head ℓ) {T : Perm E}
    (hT : T ∈ G.transitionSystems) : skip T ℓ ∈ (G.deleteArc ℓ).transitionSystems := by
  rw [mem_transitionSystems] at hT ⊢
  intro e
  change G.tail (skip T ℓ e : E) = G.head e
  rw [skip_apply]
  split_ifs with h
  · have := hT e
    rw [h] at this
    rw [hT, ← hloop, this]
  · exact hT e

/-- A transition system of `G - ℓ`, extended by `ℓ ↦ ℓ`, is a transition system of `G`. -/
theorem ofSubtype_mem_transitionSystems (hloop : G.tail ℓ = G.head ℓ) {τ : Perm {e // e ≠ ℓ}}
    (hτ : τ ∈ (G.deleteArc ℓ).transitionSystems) :
    Perm.ofSubtype τ ∈ G.transitionSystems := by
  rw [mem_transitionSystems] at hτ ⊢
  intro e
  by_cases he : e = ℓ
  · rw [he, ofSubtype_apply_self, hloop]
  · rw [ofSubtype_apply_of_ne _ he]
    exact hτ ⟨e, he⟩

/-- Inserting the loop `ℓ` after an arc `f` entering its vertex turns a transition system of
`G - ℓ` into a transition system of `G`. -/
theorem ofSubtype_mul_swap_mem_transitionSystems (hloop : G.tail ℓ = G.head ℓ)
    {τ : Perm {e // e ≠ ℓ}} (hτ : τ ∈ (G.deleteArc ℓ).transitionSystems) {f : {e // e ≠ ℓ}}
    (hf : G.head f = G.head ℓ) :
    Perm.ofSubtype τ * swap (f : E) ℓ ∈ G.transitionSystems := by
  rw [mem_transitionSystems] at hτ ⊢
  intro e
  by_cases he : e = ℓ
  · rw [he, ofSubtype_mul_swap_apply_self]
    exact (hτ f).trans hf
  · by_cases hef : (⟨e, he⟩ : {e // e ≠ ℓ}) = f
    · have : e = f := congrArg Subtype.val hef
      rw [this, ofSubtype_mul_swap_apply_arc, hloop, hf]
    · rw [show e = ((⟨e, he⟩ : {e // e ≠ ℓ}) : E) from rfl,
        ofSubtype_mul_swap_apply_of_ne _ _ _ _ hef]
      exact hτ ⟨e, he⟩

/-- The number of arcs other than `ℓ` entering the head of `ℓ` is one less than its in-degree. -/
theorem card_filter_head_deleteArc (ℓ : E) :
    #{f : {e // e ≠ ℓ} | G.head f = G.head ℓ} = G.inDeg (G.head ℓ) - 1 := by
  rw [inDeg, ← card_erase_of_mem (s := {e | G.head e = G.head ℓ}) (a := ℓ) (by simp),
    ← card_map (Function.Embedding.subtype _)]
  congr 1
  ext e
  simp [and_comm]

/-- **Lemma 2.1** (loops). If `ℓ` is a loop at `v` and `v` has in-degree `d` (counting `ℓ`), then
`j(G; t) = (t + d - 1) j(G - ℓ; t)`. No Eulerian hypothesis is needed: for a graph that is not
Eulerian both sides vanish. -/
theorem circuitPoly_eq_mul_deleteArc (htail : G.tail ℓ = v) (hhead : G.head ℓ = v) :
    G.circuitPoly = (X + (G.inDeg v : ℤ[X]) - 1) * (G.deleteArc ℓ).circuitPoly := by
  have hloop : G.tail ℓ = G.head ℓ := htail.trans hhead.symm
  have hd : 1 ≤ G.inDeg v := by
    rw [inDeg, Nat.one_le_iff_ne_zero, Ne, card_eq_zero, eq_empty_iff_forall_notMem]
    intro h
    exact h ℓ (by simp [hhead])
  rw [circuitPoly, ← sum_filter_add_sum_filter_not _ (fun T : Perm E => T ℓ = ℓ)]
  -- systems fixing the loop
  have hA : ∑ T ∈ G.transitionSystems with T ℓ = ℓ, (X : ℤ[X]) ^ numCycles T =
      X * (G.deleteArc ℓ).circuitPoly := by
    rw [circuitPoly, mul_sum]
    refine sum_nbij' (fun T => skip T ℓ) (fun τ => Perm.ofSubtype τ) ?_ ?_ ?_ ?_ ?_
    · intro T hT
      rw [mem_filter] at hT
      exact skip_mem_transitionSystems hloop hT.1
    · intro τ hτ
      rw [mem_filter]
      exact ⟨ofSubtype_mem_transitionSystems hloop hτ, ofSubtype_apply_self ℓ τ⟩
    · intro T hT
      rw [mem_filter] at hT
      exact ofSubtype_skip_of_apply_eq T hT.2
    · intro τ _
      exact skip_ofSubtype ℓ τ
    · intro T hT
      rw [mem_filter] at hT
      simp only [numCycles_eq_numCycles_skip_add T ℓ, hT.2, ↓reduceIte, pow_succ, mul_comm]
  -- systems passing through the loop
  have hB : ∑ T ∈ G.transitionSystems with ¬T ℓ = ℓ, (X : ℤ[X]) ^ numCycles T =
      ((G.inDeg v - 1 : ℕ) : ℤ[X]) * (G.deleteArc ℓ).circuitPoly := by
    have hcard := card_filter_head_deleteArc (G := G) ℓ
    rw [hhead] at hcard
    have hprod : ∑ p ∈ (G.deleteArc ℓ).transitionSystems ×ˢ
        ({f : {e // e ≠ ℓ} | G.head f = v} : Finset _), (X : ℤ[X]) ^ numCycles p.1 =
        ((G.inDeg v - 1 : ℕ) : ℤ[X]) * (G.deleteArc ℓ).circuitPoly := by
      rw [sum_product, circuitPoly, mul_sum]
      refine sum_congr rfl fun τ _ => ?_
      dsimp only
      rw [sum_const, nsmul_eq_mul, hcard]
    rw [← hprod]
    refine sum_bij' (fun T hT => (skip T ℓ, ⟨T⁻¹ ℓ, fun h => (mem_filter.1 hT).2
        (by rw [Perm.inv_eq_iff_eq] at h; exact h.symm)⟩))
      (fun p _ => Perm.ofSubtype p.1 * swap (p.2 : E) ℓ) ?_ ?_ ?_ ?_ ?_
    · intro T hT
      rw [mem_filter] at hT
      refine mem_product.2 ⟨skip_mem_transitionSystems hloop hT.1, ?_⟩
      have h1 := (mem_transitionSystems G).1 hT.1 (T⁻¹ ℓ)
      rw [← Perm.mul_apply, mul_inv_cancel, Perm.one_apply] at h1
      simp only [mem_filter, mem_univ, true_and]
      exact (h1.symm.trans hloop).trans hhead
    · intro p hp
      rw [mem_product] at hp
      refine mem_filter.2 ⟨ofSubtype_mul_swap_mem_transitionSystems hloop hp.1
        ((mem_filter.1 hp.2).2.trans hhead.symm), ?_⟩
      rw [ofSubtype_mul_swap_apply_self]
      exact (p.1 p.2).2
    · intro T hT
      exact ofSubtype_skip_mul_swap T (mem_filter.1 hT).2
    · intro p _
      refine Prod.ext (skip_ofSubtype_mul_swap ℓ p.1 p.2) (Subtype.ext ?_)
      exact Perm.inv_eq_iff_eq.2 (ofSubtype_mul_swap_apply_arc ℓ p.1 p.2).symm
    · intro T hT
      simp only [numCycles_eq_numCycles_skip_add T ℓ, (mem_filter.1 hT).2, ↓reduceIte, add_zero]
  rw [hA, hB, Nat.cast_sub hd, Nat.cast_one]
  ring

end Loop

/-! ### Degree bound for loopless graphs -/

section Degree

variable {G}

/-- In a graph without loops every closed trail has at least two arcs, so a transition system has
at most `|E| / 2` closed trails. -/
theorem two_mul_numCycles_le_of_loopless (hG : ∀ e, G.tail e ≠ G.head e) {T : Perm E}
    (hT : T ∈ G.transitionSystems) : 2 * numCycles T ≤ Fintype.card E := by
  refine two_mul_numCycles_le T fun e he => hG e ?_
  have := (mem_transitionSystems G).1 hT e
  rwa [he] at this

/-- For a graph without loops, `deg j(G; t) ≤ |E| / 2`. -/
theorem natDegree_circuitPoly_le_of_loopless (hG : ∀ e, G.tail e ≠ G.head e) :
    G.circuitPoly.natDegree ≤ Fintype.card E / 2 := by
  refine natDegree_sum_le_of_forall_le _ _ fun T hT => ?_
  rw [natDegree_X_pow]
  have := two_mul_numCycles_le_of_loopless hG hT
  omega

end Degree

/-! ### Invariance under isomorphism -/

section Congr

variable {V' E' : Type*} [Fintype E'] [DecidableEq E'] [DecidableEq V'] {G}
  {G' : Multidigraph V' E'}

/-- Transport of transition systems along an arc bijection `ε` compatible with an injective vertex
map `f`. -/
theorem permCongr_mem_transitionSystems_iff {f : V → V'} (hf : Function.Injective f) (ε : E ≃ E')
    (htail : ∀ e, G'.tail (ε e) = f (G.tail e)) (hhead : ∀ e, G'.head (ε e) = f (G.head e))
    (T : Perm E) : ε.permCongr T ∈ G'.transitionSystems ↔ T ∈ G.transitionSystems := by
  simp only [mem_transitionSystems, Equiv.permCongr_apply]
  constructor
  · intro h e
    have := h (ε e)
    rw [htail, ε.symm_apply_apply, hhead] at this
    exact hf this
  · intro h e'
    rw [htail, h, ← hhead, ε.apply_symm_apply]

/-- The circuit partition polynomial is invariant under isomorphism (more generally under an arc
bijection compatible with an injective map of vertices). -/
theorem circuitPoly_congr {f : V → V'} (hf : Function.Injective f) (ε : E ≃ E')
    (htail : ∀ e, G'.tail (ε e) = f (G.tail e)) (hhead : ∀ e, G'.head (ε e) = f (G.head e)) :
    G'.circuitPoly = G.circuitPoly := by
  rw [circuitPoly, circuitPoly]
  refine sum_nbij' (fun T' => ε.symm.permCongr T') (fun T => ε.permCongr T) ?_ ?_ ?_ ?_ ?_
  · intro T' hT'
    rw [← permCongr_mem_transitionSystems_iff hf ε htail hhead]
    convert hT'
    ext; simp
  · intro T hT
    exact (permCongr_mem_transitionSystems_iff hf ε htail hhead T).2 hT
  · intro T' _
    ext; simp
  · intro T _
    ext; simp
  · intro T' _
    have := numCycles_permCongr ε (ε.symm.permCongr T')
    rw [← this]
    congr 2
    ext; simp

end Congr

end Multidigraph

/-! ### The complete directed graphs `K_n^*` and `K_n°` -/

section Complete

open Multidigraph

/-- The complete directed graph `K_n^*` on `Fin n` without loops: one arc `(u, v)` for each ordered
pair of distinct vertices. -/
def completeStar (n : ℕ) : Multidigraph (Fin n) {p : Fin n × Fin n // p.1 ≠ p.2} where
  tail p := p.1.1
  head p := p.1.2

/-- The complete directed graph `K_n°` on `Fin n` with loops: one arc `(u, v)` for each ordered pair
of vertices. -/
def completeLoops (n : ℕ) : Multidigraph (Fin n) (Fin n × Fin n) where
  tail := Prod.fst
  head := Prod.snd

/-- The complete directed graph on `Fin n` with loops exactly at the vertices of `S`. It
interpolates between `K_n^*` (`S = ∅`) and `K_n°` (`S = univ`). -/
def completeLoopsOn (n : ℕ) (S : Finset (Fin n)) :
    Multidigraph (Fin n) {p : Fin n × Fin n // p.1 ≠ p.2 ∨ p.1 ∈ S} where
  tail p := p.1.1
  head p := p.1.2

/-- `j_n(t) = j(K_n^*; t)`. -/
noncomputable def circuitPolyStar (n : ℕ) : ℤ[X] := (completeStar n).circuitPoly

/-- `J_n(t) = j(K_n°; t)`. -/
noncomputable def circuitPolyLoops (n : ℕ) : ℤ[X] := (completeLoops n).circuitPoly

/-- A vertex carrying a loop has in-degree `n`. -/
theorem completeLoopsOn_inDeg_of_mem (n : ℕ) {S : Finset (Fin n)} {v : Fin n} (hv : v ∈ S) :
    (completeLoopsOn n S).inDeg v = n := by
  rw [inDeg]
  refine Eq.trans ?_ (Finset.card_fin n)
  refine card_bij' (fun e _ => e.1.1) (fun u _ => ⟨(u, v), ?_⟩) (fun _ _ => mem_univ _)
    (fun u _ => Finset.mem_filter.2 ⟨mem_univ _, rfl⟩) (fun e he => ?_) (fun u _ => rfl)
  · by_cases huv : u = v
    · exact Or.inr (huv ▸ hv)
    · exact Or.inl huv
  · have he' : e.1.2 = v := (Finset.mem_filter.1 he).2
    apply Subtype.ext
    exact Prod.ext rfl he'.symm

/-- Every vertex of `K_n^*` has in-degree `n - 1`. -/
theorem completeStar_inDeg (n : ℕ) (v : Fin n) : (completeStar n).inDeg v = n - 1 := by
  have hn : n - 1 = #(univ.erase v) := by
    rw [card_erase_of_mem (mem_univ v), card_univ, Fintype.card_fin]
  rw [inDeg, hn]
  refine card_bij' (fun e _ => e.1.1) (fun u hu => ⟨(u, v), (mem_erase.1 hu).1⟩) (fun e he => ?_)
    (fun u _ => Finset.mem_filter.2 ⟨mem_univ _, rfl⟩) (fun e he => ?_) (fun u _ => rfl)
  · have he' : e.1.2 = v := (Finset.mem_filter.1 he).2
    exact mem_erase.2 ⟨fun h => e.2 (h.trans he'.symm), mem_univ _⟩
  · have he' : e.1.2 = v := (Finset.mem_filter.1 he).2
    apply Subtype.ext
    exact Prod.ext rfl he'.symm

/-- Every vertex of `K_n^*` has out-degree `n - 1`. -/
theorem completeStar_outDeg (n : ℕ) (v : Fin n) : (completeStar n).outDeg v = n - 1 := by
  have hn : n - 1 = #(univ.erase v) := by
    rw [card_erase_of_mem (mem_univ v), card_univ, Fintype.card_fin]
  rw [outDeg, hn]
  refine card_bij' (fun e _ => e.1.2) (fun u hu => ⟨(v, u), Ne.symm (mem_erase.1 hu).1⟩)
    (fun e he => ?_) (fun u _ => Finset.mem_filter.2 ⟨mem_univ _, rfl⟩) (fun e he => ?_)
    (fun u _ => rfl)
  · have he' : e.1.1 = v := (Finset.mem_filter.1 he).2
    exact mem_erase.2 ⟨fun h => e.2 (he'.trans h.symm), mem_univ _⟩
  · have he' : e.1.1 = v := (Finset.mem_filter.1 he).2
    apply Subtype.ext
    exact Prod.ext he'.symm rfl

/-- `K_n^*` is Eulerian. -/
theorem completeStar_isEulerian (n : ℕ) : (completeStar n).IsEulerian := fun v => by
  rw [completeStar_inDeg, completeStar_outDeg]

/-- One step of Lemma 2.1 for the complete graphs: removing the loop at `v`. -/
theorem circuitPoly_completeLoopsOn_insert (n : ℕ) {S : Finset (Fin n)} {v : Fin n} (hv : v ∉ S) :
    (completeLoopsOn n (insert v S)).circuitPoly =
      (X + (n : ℤ[X]) - 1) * (completeLoopsOn n S).circuitPoly := by
  set ℓ : {p : Fin n × Fin n // p.1 ≠ p.2 ∨ p.1 ∈ insert v S} :=
    ⟨(v, v), Or.inr (mem_insert_self v S)⟩
  rw [circuitPoly_eq_mul_deleteArc (ℓ := ℓ) (v := v) rfl rfl,
    completeLoopsOn_inDeg_of_mem n (mem_insert_self v S)]
  congr 1
  let ε : {p : Fin n × Fin n // p.1 ≠ p.2 ∨ p.1 ∈ S} ≃ {e // e ≠ ℓ} :=
    { toFun := fun p => ⟨⟨p.1, p.2.imp id (mem_insert_of_mem)⟩, fun h => by
          have h1 : p.1 = (v, v) := congrArg Subtype.val h
          rcases p.2 with hp | hp
          · exact hp (by rw [h1])
          · exact hv (by rw [h1] at hp; exact hp)⟩
      invFun := fun e => ⟨e.1.1, by
          rcases e.1.2 with he | he
          · exact Or.inl he
          · by_cases h : e.1.1.1 = e.1.1.2
            · right
              rcases mem_insert.1 he with he' | he'
              · exact absurd (Subtype.ext (Prod.ext he' (h.symm.trans he'))) e.2
              · exact he'
            · exact Or.inl h⟩
      left_inv := fun p => rfl
      right_inv := fun e => rfl }
  exact circuitPoly_congr (G := completeLoopsOn n S)
    (G' := (completeLoopsOn n (insert v S)).deleteArc ℓ) (f := id) Function.injective_id ε
    (fun _ => rfl) (fun _ => rfl)

/-- Removing the loops at the vertices of `S` one at a time. -/
theorem circuitPoly_completeLoopsOn (n : ℕ) (S : Finset (Fin n)) :
    (completeLoopsOn n S).circuitPoly = (X + (n : ℤ[X]) - 1) ^ #S * circuitPolyStar n := by
  induction S using Finset.induction_on with
  | empty =>
    rw [card_empty, pow_zero, one_mul, circuitPolyStar]
    exact circuitPoly_congr (f := id) Function.injective_id
      (Equiv.subtypeEquivRight fun p => by simp) (fun _ => rfl) (fun _ => rfl)
  | insert v S hv ih =>
    rw [circuitPoly_completeLoopsOn_insert n hv, ih, card_insert_of_notMem hv, pow_succ]
    ring

/-- **Lemma 2.1**, second statement: `J_n(t) = (t + n - 1) ^ n j_n(t)`. -/
theorem circuitPolyLoops_eq (n : ℕ) :
    circuitPolyLoops n = (X + (n : ℤ[X]) - 1) ^ n * circuitPolyStar n := by
  have h := circuitPoly_completeLoopsOn n univ
  rw [card_univ, Fintype.card_fin] at h
  rw [← h, circuitPolyLoops]
  exact circuitPoly_congr (f := id) Function.injective_id
    (Equiv.subtypeUnivEquiv fun p => Or.inr (mem_univ _)) (fun _ => rfl) (fun _ => rfl)

/-- `j_n(1) = ((n - 1)!) ^ n`, the number of transition systems of `K_n^*`. -/
theorem circuitPolyStar_eval_one (n : ℕ) : (circuitPolyStar n).eval 1 = ((n - 1)! : ℤ) ^ n := by
  rw [circuitPolyStar, circuitPoly_eval_one_of_isEulerian _ (completeStar_isEulerian n)]
  simp [completeStar_inDeg]

/-- `J_0 = 1`. -/
theorem circuitPolyLoops_zero : circuitPolyLoops 0 = 1 := by
  have h1 : ∀ T : Perm (Fin 0 × Fin 0), numCycles T = 0 := fun T => by
    rw [numCycles, Nat.card_eq_zero]
    left
    constructor
    rintro ⟨⟨u, _⟩⟩
    exact u.elim0
  have h2 : (completeLoops 0).transitionSystems = univ := by
    ext T
    simp only [mem_transitionSystems, mem_univ, iff_true]
    rintro ⟨u, _⟩
    exact u.elim0
  rw [circuitPolyLoops, circuitPoly, h2]
  simp [h1]

/-- `K_n^*` has `n (n - 1)` arcs. -/
theorem card_arcs_completeStar (n : ℕ) :
    Fintype.card {p : Fin n × Fin n // p.1 ≠ p.2} = n * (n - 1) := by
  rw [Fintype.card_subtype_compl, Fintype.card_prod, Fintype.card_fin]
  have : Fintype.card {p : Fin n × Fin n // p.1 = p.2} = n := by
    refine Eq.trans ?_ (Fintype.card_fin n)
    exact Fintype.card_congr
      { toFun := fun p => p.1.1
        invFun := fun i => ⟨(i, i), rfl⟩
        left_inv := fun p => Subtype.ext (Prod.ext rfl p.2)
        right_inv := fun i => rfl }
  rw [this, Nat.mul_sub_one]

/-- `deg j_n ≤ n (n - 1) / 2`. -/
theorem natDegree_circuitPolyStar_le (n : ℕ) :
    (circuitPolyStar n).natDegree ≤ n * (n - 1) / 2 := by
  rw [circuitPolyStar, ← card_arcs_completeStar]
  exact natDegree_circuitPoly_le_of_loopless fun e => e.2

/-- The reversal `(u, v) ↦ (v, u)` of the arcs of `K_n^*`, a transition system whose closed trails
are the `n (n - 1) / 2` pairs of opposite arcs. -/
def reversal (n : ℕ) : Perm {p : Fin n × Fin n // p.1 ≠ p.2} :=
  (Equiv.prodComm (Fin n) (Fin n)).subtypeEquiv fun _ => ne_comm

/-- The reversal is a transition system of `K_n^*`. -/
theorem reversal_mem_transitionSystems (n : ℕ) :
    reversal n ∈ (completeStar n).transitionSystems := by
  rw [mem_transitionSystems]
  intro e
  rfl

/-- The reversal has `n (n - 1) / 2` cycles. -/
theorem two_mul_numCycles_reversal (n : ℕ) :
    2 * numCycles (reversal n) = n * (n - 1) := by
  rw [← card_arcs_completeStar]
  refine two_mul_numCycles_of_involutive _ ?_ fun e h => e.2 ?_
  · ext e <;> rfl
  · have := congrArg (fun p => p.1.1) h
    exact this.symm

/-- `deg j_n = n (n - 1) / 2`. -/
theorem natDegree_circuitPolyStar (n : ℕ) :
    (circuitPolyStar n).natDegree = n * (n - 1) / 2 := by
  refine natDegree_eq_of_le_of_coeff_ne_zero (natDegree_circuitPolyStar_le n) ?_
  rw [circuitPolyStar, coeff_circuitPoly, Nat.cast_ne_zero, ← pos_iff_ne_zero, card_pos]
  refine ⟨reversal n, mem_filter.2 ⟨reversal_mem_transitionSystems n, ?_⟩⟩
  have := two_mul_numCycles_reversal n
  omega

end Complete

end AlonTarsiOrders
