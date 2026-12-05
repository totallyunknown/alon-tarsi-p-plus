/-
Copyright (c) 2026 Nils Juenemann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Nils Juenemann
-/
import AlonTarsiOrders.CircuitPolynomial
import AlonTarsiOrders.MatrixTree

/-!
# The BEST theorem

This file proves the BEST theorem (de Bruijn, van Aardenne-Ehrenfest, Smith, Tutte) in the form used in Lemma 5.1
of the paper "The Alon-Tarsi conjecture at orders 26, 94 and 118": for a finite Eulerian directed multigraph `G`
in which every vertex has out-degree at least `1`, and every vertex `r`,
`ec(G) = t_r(G) ∏_v (deg⁺ v - 1)!`,
where `ec(G)` is the number of Eulerian circuits counted as cyclic sequences of arcs, i.e. the number of transition
systems of `G` with exactly one cycle, and `t_r(G)` is the number of spanning arborescences oriented towards `r`.
Connectedness is not assumed: for a disconnected graph both sides vanish. Loops are allowed.

## Main definitions

* `Multidigraph.numEulerianCircuits`: the number of transition systems with exactly one cycle (the coefficient of
  `t` in the circuit partition polynomial, `Multidigraph.numEulerianCircuits_eq_coeff`).
* `Multidigraph.numArborescences`: the number of spanning arborescences oriented towards `r`, in the representation
  of `AlonTarsiOrders.MatrixTree` (the arcs leaving `v` are `Multidigraph.OutArc v = {e // G.tail e = v}`).
* `Multidigraph.ExitOrder`: a family of bijections from the arcs leaving `v` to `Fin (deg⁺ v)`.
* `AlonTarsiOrders.complementGraph F`: the complement `K_V^* - F` of a set of arcs in the complete digraph.

## Main results

* `Multidigraph.numEulerianCircuits_eq`: the **BEST theorem**,
  `ec(G) = t_r(G) ∏_v (deg⁺ v - 1)!` for every Eulerian `G` with all out-degrees `≥ 1` and every vertex `r`.
* `AlonTarsiOrders.numEulerianCircuits_complement_fin`: the form used in Lemma 5.1 of the paper: for `n ≥ 2` and an
  Eulerian set of arcs `F` without loops on `Fin n` with out-degrees `d_v ≤ n - 2`,
  `ec(K_n^* - F) n^2 = det (n I - L_F) ∏_v (n - 2 - d_v)!` (combined with Lemma 5.2 from `MatrixTree`).
  The version for a general finite vertex set is `numEulerianCircuits_complement`.
* Auxiliary: `numCycles_eq_one_iff`, `numCycles_finRotate`, `card_filter_equiv_apply_eq`
  (`#{σ : α ≃ Fin n | σ a = i} = (n - 1)!`), `card_isArborescence_congr` (relabelling arcs).

## Proof

Fix an arc `e₀` leaving `r`. A single-cycle transition system `T` gives the Eulerian circuit
`e₀, T e₀, T² e₀, …`; recording at every vertex the order in which the circuit leaves it gives a family of
bijections `ρ_v` from the arcs leaving `v` to `{0, …, deg⁺ v - 1}` (the *exit orders*). The exit order at `r` starts
with `e₀`, and the last exits at the vertices `v ≠ r` form a spanning arborescence oriented towards `r`
(the last exit of `v` happens before the last exit of its head, or leads to `r`).

Conversely, a family of exit orders determines at most one circuit (a *greedy trail* leaves each vertex by the next
arc in its order), and if the last exits form an arborescence towards `r` the greedy trail from `r` uses every arc:
it can only get stuck at `r`, and an unused arc at `v` forces the last exit of `v` to be unused, hence an unused arc
entering its head, and so on up to `r`. So single-cycle transition systems correspond bijectively to exit orders
with `ρ_r e₀ = 0` whose last exits form an arborescence; for a fixed arborescence there are
`∏_v (deg⁺ v - 1)!` of them.
-/

namespace AlonTarsiOrders

/-! ### Permutations with one cycle -/

section OneCycle

open Finset Equiv
open scoped Nat

variable {α : Type*}

/-- A permutation has exactly one cycle if and only if its domain is nonempty and any two elements lie in the same
cycle. -/
theorem numCycles_eq_one_iff (σ : Perm α) :
    numCycles σ = 1 ↔ Nonempty α ∧ ∀ x y, σ.SameCycle x y := by
  rw [numCycles, Nat.card_eq_one_iff_unique]
  constructor
  · rintro ⟨hs, hn⟩
    obtain ⟨q⟩ := hn
    refine ⟨⟨q.out⟩, fun x y => Quotient.exact (Subsingleton.elim (⟦x⟧ : Quotient (Perm.SameCycle.setoid σ)) ⟦y⟧)⟩
  · rintro ⟨⟨a⟩, h⟩
    refine ⟨⟨fun q q' => Quotient.inductionOn₂ q q' fun x y => Quotient.sound (h x y)⟩, ⟨⟦a⟧⟩⟩

/-- The value of the rotation `finRotate m`: `i ↦ (i + 1) mod m`. -/
lemma val_finRotate (m : ℕ) (i : Fin m) : (finRotate m i : ℕ) = ((i : ℕ) + 1) % m := by
  cases m with
  | zero => exact i.elim0
  | succ n =>
    rw [coe_finRotate]
    split_ifs with h
    · rw [Fin.ext_iff, Fin.val_last] at h
      rw [h, Nat.mod_self]
    · rw [Fin.ext_iff, Fin.val_last] at h
      rw [Nat.mod_eq_of_lt (by omega)]

/-- The value of an iterate of `finRotate m`: `x ↦ (x + k) mod m`. -/
lemma val_finRotate_pow (m : ℕ) (x : Fin m) (k : ℕ) : (((finRotate m) ^ k) x : ℕ) = ((x : ℕ) + k) % m := by
  induction k with
  | zero => simp [Nat.mod_eq_of_lt x.2]
  | succ k ih =>
    rw [pow_succ', Perm.mul_apply, val_finRotate, ih, Nat.mod_add_mod, add_assoc]

/-- The rotation of `Fin m`, `m ≥ 1`, has exactly one cycle. -/
theorem numCycles_finRotate {m : ℕ} (hm : 1 ≤ m) : numCycles (finRotate m) = 1 := by
  rw [numCycles_eq_one_iff]
  refine ⟨⟨⟨0, hm⟩⟩, fun x y => ⟨((y : ℕ) + m - x : ℕ), ?_⟩⟩
  rw [zpow_natCast]
  apply Fin.ext
  rw [val_finRotate_pow, show (x : ℕ) + ((y : ℕ) + m - x) = y + m by omega, Nat.add_mod_right,
    Nat.mod_eq_of_lt y.2]

/-- The number of bijections `σ : α ≃ Fin n` with a prescribed value `σ a = i` is `(n - 1)!`. -/
theorem card_filter_equiv_apply_eq {α : Type*} [Fintype α] [DecidableEq α] {n : ℕ}
    (hα : Fintype.card α = n) (a : α) (i : Fin n) :
    #{σ : α ≃ Fin n | σ a = i} = (n - 1)! := by
  have hfib : ∀ j : Fin n, #{σ : α ≃ Fin n | σ a = j} = #{σ : α ≃ Fin n | σ a = i} := by
    intro j
    refine card_bij' (fun σ _ => σ.trans (swap j i)) (fun σ _ => σ.trans (swap j i)) ?_ ?_ ?_ ?_
    · intro σ hσ; simp_all
    · intro σ hσ; simp_all
    · intro σ _; ext x; simp
    · intro σ _; ext x; simp
  have htot : ∑ j : Fin n, #{σ : α ≃ Fin n | σ a = j} = n ! := by
    rw [← card_eq_sum_card_fiberwise (f := fun σ : α ≃ Fin n => σ a) (s := univ) (by simp), card_univ,
      Fintype.card_equiv (Fintype.equivFinOfCardEq hα), hα]
  rw [sum_congr rfl fun j _ => hfib j, sum_const, card_univ, Fintype.card_fin, smul_eq_mul] at htot
  have hn : 0 < n := hα ▸ Fintype.card_pos_iff.mpr ⟨a⟩
  rw [← Nat.mul_factorial_pred hn.ne'] at htot
  exact Nat.eq_of_mul_eq_mul_left hn htot

end OneCycle

namespace Multidigraph

open Finset Equiv
open scoped Nat

variable {V E : Type*} [Fintype V] [Fintype E] [DecidableEq V] [DecidableEq E] (G : Multidigraph V E)

/-! ### Arcs leaving a vertex, exit orders and greedy trails -/

/-- The arcs leaving `v`. -/
abbrev OutArc (v : V) : Type _ := {e : E // G.tail e = v}

/-- The head map on the arcs leaving each vertex, in the representation of `AlonTarsiOrders.MatrixTree`. -/
def outHead (v : V) (a : G.OutArc v) : V := G.head a.1

omit [Fintype V] [DecidableEq E] in
/-- The number of arcs leaving `v` is its out-degree. -/
lemma card_outArc (v : V) : Fintype.card (G.OutArc v) = G.outDeg v := by
  rw [Fintype.card_subtype]; rfl

/-- An exit order: at every vertex `v` a bijection from the arcs leaving `v` to `{0, …, deg⁺ v - 1}`. -/
abbrev ExitOrder : Type _ := ∀ v, G.OutArc v ≃ Fin (G.outDeg v)

variable {G}

/-- The rank of an arc in the exit order at its tail. -/
def rk (ρ : G.ExitOrder) (e : E) : ℕ := ρ (G.tail e) ⟨e, rfl⟩

omit [Fintype V] [DecidableEq E] in
/-- The value of `ρ v` on an arc leaving `v` is the rank of that arc. -/
lemma rk_eq (ρ : G.ExitOrder) {v : V} (a : G.OutArc v) : (ρ v a : ℕ) = rk ρ a.1 := by
  obtain ⟨e, rfl⟩ := a
  rfl

omit [Fintype V] [DecidableEq E] in
/-- Ranks at `v` are smaller than the out-degree of `v`. -/
lemma rk_lt (ρ : G.ExitOrder) (e : E) : rk ρ e < G.outDeg (G.tail e) := (ρ (G.tail e) ⟨e, rfl⟩).2

omit [Fintype V] [DecidableEq E] in
/-- The arc of rank `i` at `v` has rank `i`. -/
lemma rk_symm (ρ : G.ExitOrder) {v : V} (i : Fin (G.outDeg v)) : rk ρ ((ρ v).symm i).1 = i := by
  rw [← rk_eq, Equiv.apply_symm_apply]

omit [Fintype V] [DecidableEq E] in
/-- Two arcs with the same tail and the same rank are equal. -/
lemma eq_of_rk_eq (ρ : G.ExitOrder) {e e' : E} (ht : G.tail e = G.tail e') (h : rk ρ e = rk ρ e') :
    e = e' := by
  have h1 : ρ (G.tail e') ⟨e, ht⟩ = ρ (G.tail e') ⟨e', rfl⟩ := by
    apply Fin.ext
    rw [rk_eq, rk_eq]
    exact h
  exact congrArg Subtype.val ((ρ _).injective h1)

variable (G)

/-- The vertex reached by a sequence of arcs `p` from `r` after `j` steps: `r` for `j = 0` and the head of
`p (j - 1)` otherwise. -/
def cur (r : V) (p : ℕ → E) : ℕ → V
  | 0 => r
  | j + 1 => G.head (p j)

/-- The number of `i < k` such that `p i` leaves `v`. -/
def exits (p : ℕ → E) (k : ℕ) (v : V) : ℕ := #{i ∈ range k | G.tail (p i) = v}

/-- The number of `i < k` such that `p i` enters `v`. -/
def entries (p : ℕ → E) (k : ℕ) (v : V) : ℕ := #{i ∈ range k | G.head (p i) = v}

/-- A greedy trail of length `k` from `r` for the exit order `ρ`: the arcs `p 0, …, p (k - 1)` form a walk
starting at `r`, and each `p j` is the next unused arc in the exit order at its tail, i.e. its rank is the number
of earlier exits from that vertex. -/
def IsTrail (ρ : G.ExitOrder) (r : V) (k : ℕ) (p : ℕ → E) : Prop :=
  ∀ j < k, G.tail (p j) = G.cur r p j ∧ rk ρ (p j) = G.exits p j (G.tail (p j))

variable {G}

omit [Fintype V] [Fintype E] [DecidableEq E] in
/-- Recursion for the number of exits. -/
lemma exits_succ (p : ℕ → E) (k : ℕ) (v : V) :
    G.exits p (k + 1) v = G.exits p k v + if G.tail (p k) = v then 1 else 0 := by
  simp only [exits, range_add_one, filter_insert]
  split_ifs with h
  · rw [card_insert_of_notMem (by simp)]
  · rfl

omit [Fintype V] [Fintype E] [DecidableEq E] in
/-- Recursion for the number of entries. -/
lemma entries_succ (p : ℕ → E) (k : ℕ) (v : V) :
    G.entries p (k + 1) v = G.entries p k v + if G.head (p k) = v then 1 else 0 := by
  simp only [entries, range_add_one, filter_insert]
  split_ifs with h
  · rw [card_insert_of_notMem (by simp)]
  · rfl

omit [Fintype V] [Fintype E] [DecidableEq E] in
/-- The number of exits is monotone in the length. -/
lemma exits_mono (p : ℕ → E) {k k' : ℕ} (h : k ≤ k') (v : V) : G.exits p k v ≤ G.exits p k' v :=
  card_le_card (filter_subset_filter _ (range_subset_range.mpr h))

omit [Fintype V] [Fintype E] [DecidableEq E] in
/-- The number of exits among the first `k` arcs only depends on these arcs. -/
lemma exits_congr {p p' : ℕ → E} {k : ℕ} (h : ∀ i < k, p i = p' i) (v : V) :
    G.exits p k v = G.exits p' k v := by
  unfold exits
  congr 1
  exact filter_congr fun i hi => by rw [h i (mem_range.mp hi)]

omit [Fintype E] [DecidableEq E] in
/-- Summed over all vertices, the number of exits among the first `k` arcs is `k`. -/
lemma sum_exits (p : ℕ → E) (k : ℕ) : ∑ v, G.exits p k v = k := by
  conv_rhs => rw [← card_range k, card_eq_sum_card_fiberwise (f := fun i => G.tail (p i)) (t := univ) (by simp)]
  rfl

omit [DecidableEq E] in
/-- The out-degrees sum to the number of arcs. -/
lemma sum_outDeg : ∑ v, G.outDeg v = Fintype.card E := by
  rw [← card_univ, card_eq_sum_card_fiberwise (f := G.tail) (t := univ) (by simp)]
  rfl

namespace IsTrail

variable {ρ : G.ExitOrder} {r : V} {k : ℕ} {p : ℕ → E}

omit [Fintype V] [DecidableEq E] in
/-- An initial segment of a greedy trail is a greedy trail. -/
lemma mono (h : G.IsTrail ρ r k p) {k' : ℕ} (hk : k' ≤ k) : G.IsTrail ρ r k' p :=
  fun j hj => h j (lt_of_lt_of_le hj hk)

omit [Fintype V] [DecidableEq E] in
/-- The rank of an arc used by a trail is smaller than the number of exits from its tail. -/
lemma rk_lt_exits (h : G.IsTrail ρ r k p) {j : ℕ} (hj : j < k) :
    rk ρ (p j) < G.exits p k (G.tail (p j)) := by
  rw [(h j hj).2]
  calc G.exits p j (G.tail (p j)) < G.exits p (j + 1) (G.tail (p j)) := by simp [exits_succ]
    _ ≤ _ := exits_mono p hj _

omit [Fintype V] [DecidableEq E] in
/-- A greedy trail uses every arc at most once. -/
lemma injOn (h : G.IsTrail ρ r k p) {i j : ℕ} (hi : i < k) (hj : j < k) (hij : p i = p j) : i = j := by
  by_contra hne
  wlog hlt : i < j generalizing i j
  · exact this hj hi hij.symm (Ne.symm hne) (by omega)
  have h1 := h.mono (k' := j) hj.le |>.rk_lt_exits hlt
  rw [hij, ← (h j hj).2] at h1
  exact lt_irrefl _ h1

omit [Fintype V] [DecidableEq E] in
/-- The trail does not use an arc whose rank is at least the number of exits from its tail. -/
lemma ne_of_exits_le (h : G.IsTrail ρ r k p) {e : E} (he : G.exits p k (G.tail e) ≤ rk ρ e) {i : ℕ}
    (hi : i < k) : p i ≠ e := by
  rintro rfl
  exact absurd (h.rk_lt_exits hi) (not_lt.mpr he)

omit [Fintype V] [DecidableEq E] in
/-- Balance along a trail: every vertex is left as often as it is entered, except at the start and the end. -/
lemma exits_add (h : G.IsTrail ρ r k p) (v : V) :
    G.exits p k v + (if G.cur r p k = v then 1 else 0) = G.entries p k v + if r = v then 1 else 0 := by
  induction k with
  | zero => simp [exits, entries]; rfl
  | succ k ih =>
    have ih := ih (h.mono k.le_succ)
    have ht := (h k k.lt_succ_self).1
    rw [exits_succ, entries_succ, ht]
    have hc : G.cur r p (k + 1) = G.head (p k) := rfl
    rw [hc]
    omega

omit [Fintype V] in
/-- The number of arcs into `v` used by the trail. -/
lemma entries_eq_card (h : G.IsTrail ρ r k p) (v : V) :
    G.entries p k v = #((range k).filter (fun i => G.head (p i) = v) |>.image p) := by
  rw [entries, card_image_of_injOn]
  intro i hi j hj hij
  exact h.injOn (mem_range.mp (mem_filter.mp hi).1) (mem_range.mp (mem_filter.mp hj).1) hij

omit [Fintype V] in
/-- A greedy trail enters `v` at most `deg⁻ v` times. -/
lemma entries_le (h : G.IsTrail ρ r k p) (v : V) : G.entries p k v ≤ G.inDeg v := by
  rw [h.entries_eq_card, inDeg]
  apply card_le_card
  intro e he
  obtain ⟨i, hi, rfl⟩ := mem_image.mp he
  simpa using (mem_filter.mp hi).2

omit [Fintype V] in
/-- If an arc entering `v` is not used, the trail enters `v` fewer than `deg⁻ v` times. -/
lemma entries_lt (h : G.IsTrail ρ r k p) {e : E} (he : ∀ i < k, p i ≠ e) :
    G.entries p k (G.head e) < G.inDeg (G.head e) := by
  rw [h.entries_eq_card, inDeg]
  apply card_lt_card
  refine ⟨fun x hx => ?_, fun hsub => ?_⟩
  · obtain ⟨i, hi, rfl⟩ := mem_image.mp hx
    simpa using (mem_filter.mp hi).2
  · obtain ⟨i, hi, hie⟩ := mem_image.mp (hsub (by simp : e ∈ univ.filter fun x => G.head x = G.head e))
    exact he i (mem_range.mp (mem_filter.mp hi).1) hie

omit [Fintype V] in
/-- A greedy trail in an Eulerian graph can only get stuck at its starting vertex. -/
lemma cur_eq_of_stuck (hG : G.IsEulerian) (h : G.IsTrail ρ r k p)
    (hs : G.outDeg (G.cur r p k) ≤ G.exits p k (G.cur r p k)) : G.cur r p k = r := by
  by_contra hne
  have h1 := h.exits_add (G.cur r p k)
  have h2 := h.entries_le (G.cur r p k)
  rw [hG] at h2
  simp only [ite_true, Ne.symm hne, ite_false] at h1
  omega

omit [Fintype V] in
/-- The number of exits from `v` is the number of distinct arcs leaving `v` used by the trail. -/
lemma exits_eq_card (h : G.IsTrail ρ r k p) (v : V) :
    G.exits p k v = #((range k).filter (fun i => G.tail (p i) = v) |>.image p) := by
  rw [exits, card_image_of_injOn]
  intro i hi j hj hij
  exact h.injOn (mem_range.mp (mem_filter.mp hi).1) (mem_range.mp (mem_filter.mp hj).1) hij

omit [Fintype V] in
/-- A greedy trail leaves `v` at most `deg⁺ v` times. -/
lemma exits_le (h : G.IsTrail ρ r k p) (v : V) : G.exits p k v ≤ G.outDeg v := by
  rw [h.exits_eq_card, outDeg]
  apply card_le_card
  intro e he
  obtain ⟨i, hi, rfl⟩ := mem_image.mp he
  simpa using (mem_filter.mp hi).2

end IsTrail

omit [Fintype V] [Fintype E] [DecidableEq V] [DecidableEq E] in
/-- The current vertex after `j` steps only depends on the first `j` arcs. -/
lemma cur_congr {r : V} {p p' : ℕ → E} {j : ℕ} (h : ∀ i < j, p i = p' i) : G.cur r p j = G.cur r p' j := by
  cases j with
  | zero => rfl
  | succ j => exact congrArg G.head (h j j.lt_succ_self)

omit [Fintype V] [DecidableEq E] in
/-- Greedy trails for the same exit order agree as long as both are defined. -/
lemma IsTrail.eq {ρ : G.ExitOrder} {r : V} {k : ℕ} {p p' : ℕ → E} (h : G.IsTrail ρ r k p)
    (h' : G.IsTrail ρ r k p') : ∀ j < k, p j = p' j := by
  intro j
  induction j using Nat.strong_induction_on with
  | _ j ih =>
    intro hj
    have hlt : ∀ i < j, p i = p' i := fun i hi => ih i hi (hi.trans hj)
    have ht : G.tail (p j) = G.tail (p' j) := by
      rw [(h j hj).1, (h' j hj).1, cur_congr hlt]
    apply eq_of_rk_eq ρ ht
    rw [(h j hj).2, (h' j hj).2, ht, exits_congr hlt]

/-! ### Last exits -/

variable (hpos : ∀ v, 1 ≤ G.outDeg v)

/-- The last arc leaving `v` in the exit order `ρ`. -/
def lastArc (ρ : G.ExitOrder) (v : V) : G.OutArc v :=
  (ρ v).symm ⟨G.outDeg v - 1, by have := hpos v; omega⟩

/-- The choice of the last exit at every vertex other than `r`, as an `ArcChoice` in the representation of
`AlonTarsiOrders.MatrixTree`. -/
def lastChoice (r : V) (ρ : G.ExitOrder) : ArcChoice G.OutArc :=
  fun v => if v = r then none else some (lastArc hpos ρ v)

omit [Fintype V] [DecidableEq E] in
/-- The last arc at `v` has rank `deg⁺ v - 1`. -/
lemma rk_lastArc (ρ : G.ExitOrder) (v : V) : rk ρ (lastArc hpos ρ v).1 = G.outDeg v - 1 := by
  rw [lastArc, rk_symm]

omit [Fintype V] [DecidableEq E] in
/-- The successor map of the last-exit choice: the head of the last arc, and `r ↦ r`. -/
lemma choiceNext_lastChoice (r : V) (ρ : G.ExitOrder) (v : V) :
    choiceNext G.outHead (lastChoice hpos r ρ) v = if v = r then v else G.head (lastArc hpos ρ v).1 := by
  unfold choiceNext lastChoice
  split_ifs <;> rfl

variable {hpos}

omit [Fintype V] in
/-- If a greedy trail from `r` is stuck at `r` and the last exits form an arborescence towards `r`, then the trail
has used every arc. -/
lemma IsTrail.exits_eq_outDeg (hG : G.IsEulerian) {ρ : G.ExitOrder} {r : V} {k : ℕ} {p : ℕ → E}
    (h : G.IsTrail ρ r k p) (hcur : G.cur r p k = r) (hr : G.outDeg r ≤ G.exits p k r)
    (harb : IsArborescence G.outHead r (lastChoice hpos r ρ)) (v : V) :
    G.exits p k v = G.outDeg v := by
  have hbal : ∀ y, G.exits p k y = G.entries p k y := fun y => by
    have := h.exits_add y
    rw [hcur] at this
    omega
  have hle : ∀ y, G.exits p k y ≤ G.outDeg y := fun y => by
    rw [hbal, ← hG]; exact h.entries_le y
  by_contra hne
  have hlt : G.exits p k v < G.outDeg v := lt_of_le_of_ne (hle v) hne
  have step : ∀ x, G.exits p k x < G.outDeg x →
      G.exits p k (choiceNext G.outHead (lastChoice hpos r ρ) x) <
        G.outDeg (choiceNext G.outHead (lastChoice hpos r ρ) x) := by
    intro x hx
    rw [choiceNext_lastChoice]
    split_ifs with hxr
    · exact hx
    · set e := (lastArc hpos ρ x).1
      have hte : G.tail e = x := (lastArc hpos ρ x).2
      have hunused : ∀ i < k, p i ≠ e := fun i hi => h.ne_of_exits_le (by
        rw [hte, rk_lastArc]; omega) hi
      rw [hbal, ← hG]
      exact h.entries_lt hunused
  have hiter : ∀ n, G.exits p k ((choiceNext G.outHead (lastChoice hpos r ρ))^[n] v) <
      G.outDeg ((choiceNext G.outHead (lastChoice hpos r ρ))^[n] v) := by
    intro n
    induction n with
    | zero => exact hlt
    | succ n ih =>
      rw [Function.iterate_succ_apply']
      exact step _ ih
  obtain ⟨n, hn⟩ := harb.2.2 v
  have := hiter n
  rw [hn] at this
  omega

/-- If the last exits of `ρ` form an arborescence towards `r`, the greedy trail from `r` can be continued until
it has length `|E|`. -/
lemma exists_isTrail (hG : G.IsEulerian) {ρ : G.ExitOrder} {r : V}
    (harb : IsArborescence G.outHead r (lastChoice hpos r ρ)) :
    ∀ k ≤ Fintype.card E, ∃ p, G.IsTrail ρ r k p := by
  intro k
  induction k with
  | zero =>
    intro _
    obtain ⟨e, -⟩ := Finset.card_pos.mp (hpos r)
    exact ⟨fun _ => e, fun j hj => absurd hj (Nat.not_lt_zero j)⟩
  | succ k ih =>
    intro hk
    obtain ⟨p, hp⟩ := ih (Nat.le_of_succ_le hk)
    set u := G.cur r p k
    by_cases hu : G.exits p k u < G.outDeg u
    · set a := ((ρ u).symm ⟨G.exits p k u, hu⟩).1
      have hta : G.tail a = u := ((ρ u).symm ⟨G.exits p k u, hu⟩).2
      refine ⟨fun j => if j = k then a else p j, fun j hj => ?_⟩
      have hagree : ∀ i < j, i < k → (if i = k then a else p i) = p i := fun i _ hik => by
        simp [hik.ne]
      have hcur : G.cur r (fun j => if j = k then a else p j) j = G.cur r p j :=
        cur_congr fun i hi => hagree i hi (by omega)
      have hexits : ∀ v, G.exits (fun j => if j = k then a else p j) j v = G.exits p j v :=
        exits_congr fun i hi => hagree i hi (by omega)
      rw [hcur, hexits]
      rcases Nat.lt_succ_iff_lt_or_eq.mp hj with hj | rfl
      · simp only [hj.ne, ite_false]
        exact hp j hj
      · simp only [ite_true]
        refine ⟨hta, ?_⟩
        rw [hta, rk_symm]
    · exfalso
      have hur : u = r := hp.cur_eq_of_stuck hG (not_lt.mp hu)
      have hall := hp.exits_eq_outDeg hG hur (hur ▸ not_lt.mp hu) harb
      have := sum_exits (G := G) p k
      rw [Finset.sum_congr rfl fun v _ => hall v, sum_outDeg] at this
      omega

/-- A greedy trail of length `|E|` leaves every vertex `deg⁺ v` times. -/
lemma IsTrail.exits_eq_outDeg_of_card {ρ : G.ExitOrder} {r : V} {p : ℕ → E}
    (h : G.IsTrail ρ r (Fintype.card E) p) (v : V) : G.exits p (Fintype.card E) v = G.outDeg v := by
  have hsum : ∑ v, G.exits p (Fintype.card E) v = ∑ v, G.outDeg v := by rw [sum_exits, sum_outDeg]
  exact (sum_eq_sum_iff_of_le fun v _ => h.exits_le v).mp hsum v (mem_univ v)

/-- A greedy trail of length `|E|` is closed. -/
lemma IsTrail.cur_card (hG : G.IsEulerian) {ρ : G.ExitOrder} {r : V} {p : ℕ → E}
    (h : G.IsTrail ρ r (Fintype.card E) p) : G.cur r p (Fintype.card E) = r :=
  h.cur_eq_of_stuck hG (h.exits_eq_outDeg_of_card _).ge

omit [Fintype V] in
/-- A greedy trail of length `|E|` uses every arc. -/
lemma IsTrail.exists_eq {ρ : G.ExitOrder} {r : V} {p : ℕ → E}
    (h : G.IsTrail ρ r (Fintype.card E) p) (e : E) : ∃ j < Fintype.card E, p j = e := by
  have himg : (range (Fintype.card E)).image p = univ := by
    apply eq_univ_of_card
    rw [card_image_of_injOn fun i hi j hj hij => h.injOn (mem_range.mp hi) (mem_range.mp hj) hij,
      card_range]
  have he : e ∈ (range (Fintype.card E)).image p := himg ▸ mem_univ e
  obtain ⟨j, hj, rfl⟩ := mem_image.mp he
  exact ⟨j, mem_range.mp hj, rfl⟩


/-! ### From a one-cycle transition system to an exit order -/

/-- The arcs `e₀, T e₀, T² e₀, …` of the circuit of `T` through `e₀`. -/
def circ (T : Perm E) (e₀ : E) (k : ℕ) : E := (T ^ k) e₀

section Circ

variable {T : Perm E} (hT : numCycles T = 1) (e₀ : E)
include hT

omit [DecidableEq E] in
/-- For a one-cycle permutation `T`, the orbit of `e₀` has length `|E|`. -/
lemma minimalPeriod_eq_card : Function.minimalPeriod T e₀ = Fintype.card E := by
  set n := Function.minimalPeriod T e₀
  have hper : Function.IsPeriodicPt T (orderOf T) e₀ := by
    show T^[orderOf T] e₀ = e₀
    rw [← Perm.coe_pow, pow_orderOf_eq_one]; rfl
  have hn : 0 < n := hper.minimalPeriod_pos (orderOf_pos T)
  have hsc := ((numCycles_eq_one_iff T).mp hT).2
  have hbij : Function.Bijective fun j : Fin n => T^[j] e₀ := by
    refine ⟨fun i j hij => Fin.ext (Function.iterate_injOn_Iio_minimalPeriod i.2 j.2 hij), fun e => ?_⟩
    obtain ⟨i, hi⟩ := (hsc e₀ e).exists_nat_pow_eq
    refine ⟨⟨i % n, Nat.mod_lt _ hn⟩, ?_⟩
    simp only
    rw [Function.iterate_mod_minimalPeriod_eq, ← Perm.coe_pow, hi]
  simpa using (Fintype.card_of_bijective hbij)

omit [DecidableEq E] in
/-- The circuit of a one-cycle permutation closes after `|E|` steps. -/
lemma circ_card : circ T e₀ (Fintype.card E) = e₀ := by
  rw [circ, Perm.coe_pow, ← minimalPeriod_eq_card hT e₀, Function.iterate_minimalPeriod]

omit [DecidableEq E] in
/-- The first `|E|` arcs of the circuit of a one-cycle permutation are distinct. -/
lemma circ_injOn {i j : ℕ} (hi : i < Fintype.card E) (hj : j < Fintype.card E)
    (h : circ T e₀ i = circ T e₀ j) : i = j := by
  rw [← minimalPeriod_eq_card hT e₀] at hi hj
  simp only [circ, Perm.coe_pow] at h
  exact Function.iterate_injOn_Iio_minimalPeriod hi hj h

omit [DecidableEq E] in
/-- Every arc occurs among the first `|E|` arcs of the circuit of a one-cycle permutation. -/
lemma exists_circ_eq (e : E) : ∃ j < Fintype.card E, circ T e₀ j = e := by
  obtain ⟨i, hi⟩ := (((numCycles_eq_one_iff T).mp hT).2 e₀ e).exists_nat_pow_eq
  have hn : 0 < Fintype.card E := Fintype.card_pos_iff.mpr ⟨e₀⟩
  refine ⟨i % Fintype.card E, Nat.mod_lt _ hn, ?_⟩
  simp only [circ, Perm.coe_pow]
  rw [← minimalPeriod_eq_card hT e₀, Function.iterate_mod_minimalPeriod_eq, ← Perm.coe_pow, hi]

end Circ

open scoped Classical in
/-- The position of `e` in the circuit of `T` through `e₀`: the least `j` with `T^j e₀ = e`. -/
noncomputable def pos (T : Perm E) (e₀ e : E) : ℕ :=
  if h : ∃ j, circ T e₀ j = e then Nat.find h else 0

section Pos

variable {T : Perm E} (hT : numCycles T = 1) (e₀ : E)
include hT

/-- The position of the `j`-th arc of the circuit is `j`, for `j < |E|`. -/
lemma pos_circ {j : ℕ} (hj : j < Fintype.card E) : pos T e₀ (circ T e₀ j) = j := by
  have h : ∃ i, circ T e₀ i = circ T e₀ j := ⟨j, rfl⟩
  rw [pos, dite_eq_left_of_eq_true (eq_true h)]
  have h1 := Nat.find_min' h rfl
  exact circ_injOn hT e₀ (h1.trans_lt hj) hj (Nat.find_spec h)

/-- Positions are smaller than `|E|`. -/
lemma pos_lt (e : E) : pos T e₀ e < Fintype.card E := by
  obtain ⟨j, hj, rfl⟩ := exists_circ_eq hT e₀ e
  rw [pos_circ hT e₀ hj]; exact hj

/-- The arc at the position of `e` is `e`. -/
lemma circ_pos (e : E) : circ T e₀ (pos T e₀ e) = e := by
  obtain ⟨j, hj, rfl⟩ := exists_circ_eq hT e₀ e
  rw [pos_circ hT e₀ hj]

end Pos

variable (G)

/-- The rank of `e` among the arcs leaving its tail, in the order in which the circuit of `T` through `e₀` uses
them. -/
noncomputable def circRank (T : Perm E) (e₀ e : E) : ℕ := G.exits (circ T e₀) (pos T e₀ e) (G.tail e)

variable {G}

omit [Fintype V] in
/-- A sequence of distinct arcs leaves `v` at most `deg⁺ v` times. -/
lemma exits_le_of_injOn {p : ℕ → E} {k : ℕ} (hinj : ∀ i < k, ∀ j < k, p i = p j → i = j) (v : V) :
    G.exits p k v ≤ G.outDeg v := by
  rw [exits, outDeg, ← card_image_of_injOn (f := p) fun i hi j hj hij =>
    hinj i (mem_range.mp (mem_filter.mp hi).1) j (mem_range.mp (mem_filter.mp hj).1) hij]
  apply card_le_card
  intro e he
  obtain ⟨i, hi, rfl⟩ := mem_image.mp he
  simpa using (mem_filter.mp hi).2

section CircRank

variable {T : Perm E} (hT : numCycles T = 1) (e₀ : E)
include hT

omit [Fintype V] in
/-- The circuit rank at a vertex is strictly increasing in the position. -/
lemma circRank_lt_circRank {e e' : E} (ht : G.tail e = G.tail e') (h : pos T e₀ e < pos T e₀ e') :
    G.circRank T e₀ e < G.circRank T e₀ e' := by
  unfold circRank
  calc G.exits (circ T e₀) (pos T e₀ e) (G.tail e)
      < G.exits (circ T e₀) (pos T e₀ e + 1) (G.tail e) := by
        rw [exits_succ, circ_pos hT e₀]; simp
    _ ≤ _ := by rw [ht]; exact exits_mono _ h _

omit [Fintype V] in
/-- Circuit ranks at `v` are smaller than `deg⁺ v`. -/
lemma circRank_lt (e : E) : G.circRank T e₀ e < G.outDeg (G.tail e) := by
  calc G.circRank T e₀ e < G.exits (circ T e₀) (pos T e₀ e + 1) (G.tail e) := by
        rw [circRank, exits_succ, circ_pos hT e₀]; simp
    _ ≤ G.exits (circ T e₀) (Fintype.card E) (G.tail e) := exits_mono _ (pos_lt hT e₀ e) _
    _ ≤ _ := exits_le_of_injOn (fun i hi j hj h => circ_injOn hT e₀ hi hj h) _

omit [Fintype V] in
/-- Arcs with the same tail and the same circuit rank are equal. -/
lemma circRank_injective {e e' : E} (ht : G.tail e = G.tail e') (h : G.circRank T e₀ e = G.circRank T e₀ e') :
    e = e' := by
  rcases lt_trichotomy (pos T e₀ e) (pos T e₀ e') with hlt | heq | hlt
  · exact absurd h (circRank_lt_circRank hT e₀ ht hlt).ne
  · rw [← circ_pos hT e₀ e, heq, circ_pos hT e₀ e']
  · exact absurd h (circRank_lt_circRank hT e₀ ht.symm hlt).ne'

variable (G) in
/-- The exit order of a one-cycle permutation `T` (the order in which the circuit of `T` through `e₀` leaves each
vertex). -/
noncomputable def circExitOrder : G.ExitOrder := fun v =>
  Equiv.ofBijective (fun a : G.OutArc v =>
    (⟨G.circRank T e₀ a.1, by have := circRank_lt (G := G) hT e₀ a.1; rwa [a.2] at this⟩ : Fin _))
    ((Fintype.bijective_iff_injective_and_card _).mpr
      ⟨fun a a' h => Subtype.ext (circRank_injective hT e₀ (a.2.trans a'.2.symm) (Fin.mk.inj_iff.mp h)),
        by rw [card_outArc, Fintype.card_fin]⟩)

omit [Fintype V] in
/-- The ranks of `circExitOrder` are the circuit ranks. -/
lemma rk_circExitOrder (e : E) : rk (G.circExitOrder hT e₀) e = G.circRank T e₀ e := rfl

omit [Fintype V] in
/-- The circuit of a one-cycle transition system is a greedy trail for its own exit order. -/
lemma isTrail_circ (hTS : G.IsTransitionSystem T) {r : V} (he₀ : G.tail e₀ = r) :
    G.IsTrail (G.circExitOrder hT e₀) r (Fintype.card E) (circ T e₀) := by
  intro j hj
  refine ⟨?_, ?_⟩
  · cases j with
    | zero => exact he₀
    | succ j =>
      show G.tail ((T ^ (j + 1)) e₀) = G.head ((T ^ j) e₀)
      rw [pow_succ', Perm.mul_apply]
      exact hTS _
  · rw [rk_circExitOrder, circRank, pos_circ hT e₀ hj]

end CircRank

omit [Fintype E] [DecidableEq E] in
/-- The circuit starts with `e₀`. -/
lemma circ_zero (T : Perm E) (e₀ : E) : circ T e₀ 0 = e₀ := by simp [circ]

omit [Fintype E] [DecidableEq E] in
/-- Each arc of the circuit is followed by its image under `T`. -/
lemma circ_succ (T : Perm E) (e₀ : E) (k : ℕ) : circ T e₀ (k + 1) = T (circ T e₀ k) := by
  simp only [circ, pow_succ', Perm.mul_apply]

omit [Fintype V] in
/-- **Last exits form an arborescence.** For a one-cycle transition system `T` and an arc `e₀` leaving `r`, the
last exits of the circuit of `T` through `e₀` at the vertices `v ≠ r` form a spanning arborescence oriented towards
`r`. -/
theorem isArborescence_lastChoice_circExitOrder {T : Perm E} (hT : numCycles T = 1) (hTS : G.IsTransitionSystem T)
    {r : V} {e₀ : E} (he₀ : G.tail e₀ = r) :
    IsArborescence G.outHead r (lastChoice hpos r (G.circExitOrder hT e₀)) := by
  set ρ := G.circExitOrder hT e₀
  set m := Fintype.card E
  set j : V → ℕ := fun v => pos T e₀ (lastArc hpos ρ v).1
  have hjlt : ∀ v, j v < m := fun v => pos_lt hT e₀ _
  have hmax : ∀ f, pos T e₀ f ≤ j (G.tail f) := by
    intro f
    by_contra hlt
    have hta : G.tail (lastArc hpos ρ (G.tail f)).1 = G.tail f := (lastArc hpos ρ (G.tail f)).2
    have h1 := circRank_lt_circRank (G := G) hT e₀ (hta.trans rfl) (not_le.mp hlt)
    rw [← rk_circExitOrder hT e₀, ← rk_circExitOrder hT e₀, rk_lastArc] at h1
    have h2 := rk_lt (G.circExitOrder hT e₀) f
    omega
  have hhead : ∀ k, G.tail (circ T e₀ (k + 1)) = G.head (circ T e₀ k) := fun k => by
    rw [circ_succ]; exact hTS _
  have key : ∀ v, v ≠ r → G.head (lastArc hpos ρ v).1 = r ∨ j v < j (G.head (lastArc hpos ρ v).1) := by
    intro v _
    have ha : circ T e₀ (j v) = (lastArc hpos ρ v).1 := circ_pos hT e₀ _
    rcases Nat.lt_or_ge (j v + 1) m with hlt | hge
    · right
      have h1 := hmax (circ T e₀ (j v + 1))
      rw [pos_circ hT e₀ hlt, hhead, ha] at h1
      omega
    · left
      have hm : j v + 1 = m := le_antisymm (hjlt v) hge
      rw [← ha, ← hhead, hm, circ_card hT e₀, he₀]
  refine ⟨by simp [lastChoice], fun v hv => by simp [lastChoice, hv], fun v => ?_⟩
  have hreach : ∀ n v, m - j v ≤ n → ∃ k, (choiceNext G.outHead (lastChoice hpos r ρ))^[k] v = r := by
    intro n
    induction n with
    | zero => intro v hv; have := hjlt v; omega
    | succ n ih =>
      intro v hv
      by_cases hvr : v = r
      · exact ⟨0, hvr⟩
      · have hnext : choiceNext G.outHead (lastChoice hpos r ρ) v = G.head (lastArc hpos ρ v).1 := by
          rw [choiceNext_lastChoice]; simp [hvr]
        rcases key v hvr with h | h
        · exact ⟨1, by rw [Function.iterate_one, hnext, h]⟩
        · obtain ⟨k, hk⟩ := ih (G.head (lastArc hpos ρ v).1) (by have := hjlt (G.head (lastArc hpos ρ v).1); omega)
          exact ⟨k + 1, by rw [Function.iterate_succ_apply, hnext, hk]⟩
  exact hreach _ v le_rfl

omit [Fintype V] in
/-- A one-cycle transition system is determined by the exit order of its circuit through `e₀`. -/
theorem eq_of_circExitOrder_eq {T T' : Perm E} (hT : numCycles T = 1) (hT' : numCycles T' = 1)
    (hTS : G.IsTransitionSystem T) (hTS' : G.IsTransitionSystem T') {r : V} {e₀ : E} (he₀ : G.tail e₀ = r)
    (h : G.circExitOrder hT e₀ = G.circExitOrder hT' e₀) : T = T' := by
  have h1 := isTrail_circ hT e₀ hTS he₀
  have h2 := isTrail_circ hT' e₀ hTS' he₀
  rw [← h] at h2
  have heq := h1.eq h2
  ext e
  obtain ⟨j, hj, rfl⟩ := exists_circ_eq hT e₀ e
  rw [← circ_succ]
  conv_rhs => rw [heq j hj, ← circ_succ]
  rcases Nat.lt_or_ge (j + 1) (Fintype.card E) with hlt | hge
  · rw [heq (j + 1) hlt]
  · rw [show j + 1 = Fintype.card E by omega, circ_card hT e₀, circ_card hT' e₀]

/-- Every exit order whose last exits form an arborescence towards `r` and which starts with `e₀` at `r` is the exit
order of a one-cycle transition system. -/
theorem exists_circExitOrder_eq (hG : G.IsEulerian) {r : V} {e₀ : E} (he₀ : G.tail e₀ = r)
    {ρ : G.ExitOrder} (hρ : rk ρ e₀ = 0) (harb : IsArborescence G.outHead r (lastChoice hpos r ρ)) :
    ∃ (T : Perm E) (hT : numCycles T = 1), G.IsTransitionSystem T ∧ G.circExitOrder hT e₀ = ρ := by
  set m := Fintype.card E
  have hm : 1 ≤ m := Fintype.card_pos_iff.mpr ⟨e₀⟩
  obtain ⟨p, hp⟩ := exists_isTrail hG harb m le_rfl
  have hinj : Function.Injective fun j : Fin m => p j := fun i j hij => Fin.ext (hp.injOn i.2 j.2 hij)
  have hsurj : Function.Surjective fun j : Fin m => p j := fun e => by
    obtain ⟨j, hj, rfl⟩ := hp.exists_eq e
    exact ⟨⟨j, hj⟩, rfl⟩
  set q : Fin m ≃ E := Equiv.ofBijective _ ⟨hinj, hsurj⟩
  have hq : ∀ j : Fin m, q j = p j := fun _ => rfl
  set T : Perm E := q.permCongr (finRotate m)
  have hT : numCycles T = 1 := by rw [numCycles_permCongr, numCycles_finRotate hm]
  have hTp : ∀ j (hj : j < m), T (p j) = p ((j + 1) % m) := by
    intro j hj
    have : q.symm (p j) = ⟨j, hj⟩ := q.symm_apply_eq.mpr rfl
    rw [Equiv.permCongr_apply, this, hq, val_finRotate]
  have hp0 : p 0 = e₀ := by
    apply eq_of_rk_eq ρ
    · rw [(hp 0 hm).1, he₀]; rfl
    · rw [(hp 0 hm).2, hρ]; rfl
  have hclosed : G.cur r p m = r := hp.cur_card hG
  have hTS : G.IsTransitionSystem T := by
    intro e
    obtain ⟨j, hj, rfl⟩ := hp.exists_eq e
    rw [hTp j hj]
    rcases Nat.lt_or_ge (j + 1) m with hlt | hge
    · rw [Nat.mod_eq_of_lt hlt, (hp (j + 1) hlt).1]; rfl
    · have hjm : j + 1 = m := by omega
      rw [hjm, Nat.mod_self, (hp 0 hm).1]
      rw [← hjm] at hclosed
      exact hclosed.symm
  have hcirc : ∀ k < m, circ T e₀ k = p k := by
    intro k hk
    induction k with
    | zero => rw [circ_zero, hp0]
    | succ k ih => rw [circ_succ, ih (by omega), hTp k (by omega), Nat.mod_eq_of_lt hk]
  refine ⟨T, hT, hTS, funext fun v => Equiv.ext fun a => Fin.ext ?_⟩
  rw [rk_eq, rk_eq, rk_circExitOrder]
  obtain ⟨j, hj, hja⟩ := hp.exists_eq a.1
  rw [← hja, circRank, ← hcirc j hj, pos_circ hT e₀ hj, hcirc j hj,
    exits_congr fun i hi => hcirc i (hi.trans hj)]
  exact ((hp j hj).2).symm

/-! ### Counting exit orders -/

variable (G) in
open scoped Classical in
/-- The number `t_r(G)` of spanning arborescences of `G` oriented towards `r`, in the representation of
`AlonTarsiOrders.MatrixTree`: at every vertex `v ≠ r` one arc leaving `v` is chosen, and following the chosen arcs
from any vertex leads to `r`. -/
noncomputable def numArborescences (r : V) : ℕ := #(univ.filter (IsArborescence G.outHead r))

open scoped Classical in
/-- For a fixed arc `e₀` leaving `r`, the number of exit orders that start with `e₀` at `r` and whose last exits
form an arborescence towards `r` is `t_r(G) ∏_v (deg⁺ v - 1)!`. -/
theorem card_goodExitOrders {r : V} {e₀ : E} (he₀ : G.tail e₀ = r) :
    #{ρ : G.ExitOrder | rk ρ e₀ = 0 ∧ IsArborescence G.outHead r (lastChoice hpos r ρ)} =
      G.numArborescences r * ∏ v, (G.outDeg v - 1)! := by
  rw [card_eq_sum_card_fiberwise (f := lastChoice hpos r) (t := univ.filter (IsArborescence G.outHead r))
    (fun ρ hρ => by simp only [coe_filter, Set.mem_ofPred_eq, mem_univ, true_and] at hρ ⊢; exact hρ.2),
    numArborescences, ← smul_eq_mul, ← sum_const]
  refine sum_congr rfl fun ψ hψ => ?_
  have hψ : IsArborescence G.outHead r ψ := (mem_filter.mp hψ).2
  -- the local condition at `v`
  let P : (v : V) → (G.OutArc v ≃ Fin (G.outDeg v)) → Prop := fun v σ =>
    (∀ a : G.OutArc v, a.1 = e₀ → (σ a : ℕ) = 0) ∧ ∀ a, ψ v = some a → (σ a : ℕ) = G.outDeg v - 1
  have hfilter : ((univ.filter fun ρ : G.ExitOrder =>
      rk ρ e₀ = 0 ∧ IsArborescence G.outHead r (lastChoice hpos r ρ)).filter fun ρ => lastChoice hpos r ρ = ψ) =
      univ.filter fun ρ : G.ExitOrder => ∀ v, P v (ρ v) := by
    ext ρ
    simp only [mem_filter, mem_univ, true_and]
    constructor
    · rintro ⟨⟨h0, -⟩, hl⟩ v
      refine ⟨fun a ha => by rw [rk_eq, ha, h0], fun a ha => ?_⟩
      rw [← hl] at ha
      by_cases hv : v = r
      · simp [lastChoice, hv] at ha
      · simp only [lastChoice, hv, ite_false, Option.some.injEq] at ha
        rw [← ha, lastArc, Equiv.apply_symm_apply]
    · intro h
      have hl : lastChoice hpos r ρ = ψ := by
        funext v
        by_cases hv : v = r
        · subst hv; rw [hψ.1]; simp [lastChoice]
        · obtain ⟨a, ha⟩ := Option.ne_none_iff_exists'.mp (hψ.2.1 v hv)
          rw [ha]
          simp only [lastChoice, hv, ite_false, Option.some.injEq]
          rw [lastArc, Equiv.symm_apply_eq]
          exact Fin.ext ((h v).2 a ha).symm
      refine ⟨⟨?_, hl ▸ hψ⟩, hl⟩
      have := (h r).1 ⟨e₀, he₀⟩ rfl
      rwa [rk_eq] at this
  rw [hfilter, ← Fintype.card_subtype, Fintype.card_congr (Equiv.subtypePiEquivPi (p := P)), Fintype.card_pi]
  refine prod_congr rfl fun v _ => ?_
  rw [Fintype.card_subtype]
  by_cases hv : v = r
  · subst hv
    rw [← card_filter_equiv_apply_eq (card_outArc G v) ⟨e₀, he₀⟩ ⟨0, hpos v⟩]
    congr 1
    refine filter_congr fun σ _ => ?_
    simp only [P, hψ.1, reduceCtorEq, false_imp_iff, implies_true, and_true]
    constructor
    · intro h; exact Fin.ext (h _ rfl)
    · intro h a ha
      have : a = ⟨e₀, he₀⟩ := Subtype.ext ha
      rw [this, h]
  · obtain ⟨b, hb⟩ := Option.ne_none_iff_exists'.mp (hψ.2.1 v hv)
    rw [← card_filter_equiv_apply_eq (card_outArc G v) b ⟨G.outDeg v - 1, by have := hpos v; omega⟩]
    congr 1
    refine filter_congr fun σ _ => ?_
    simp only [P, hb, Option.some.injEq]
    constructor
    · intro h; exact Fin.ext (h.2 b rfl)
    · intro h
      refine ⟨fun a ha => absurd (a.2.symm.trans (ha ▸ he₀)) hv, fun a ha => ?_⟩
      rw [← ha, h]

/-! ### The BEST theorem -/

variable (G) in
/-- The number of Eulerian circuits of `G`, counted as cyclic sequences of arcs: the number of transition systems
of `G` with exactly one cycle. -/
noncomputable def numEulerianCircuits : ℕ := #{T ∈ G.transitionSystems | numCycles T = 1}

omit [Fintype V] in
/-- The number of Eulerian circuits is the coefficient of `t` in the circuit partition polynomial. -/
theorem numEulerianCircuits_eq_coeff : (G.numEulerianCircuits : ℤ) = G.circuitPoly.coeff 1 := by
  rw [coeff_circuitPoly, numEulerianCircuits]

/-- **The BEST theorem** (de Bruijn, van Aardenne-Ehrenfest, Smith, Tutte). Let `G` be a finite Eulerian directed
multigraph (loops and parallel arcs allowed) in which every vertex has out-degree at least `1`, and let `r` be any
vertex. Then the number of Eulerian circuits of `G` (transition systems with exactly one cycle) is
`t_r(G) ∏_v (deg⁺ v - 1)!`, where `t_r(G)` is the number of spanning arborescences oriented towards `r`.
Connectedness is not assumed: if `G` is disconnected, both sides vanish. -/
theorem numEulerianCircuits_eq (hG : G.IsEulerian) (hpos : ∀ v, 1 ≤ G.outDeg v) (r : V) :
    G.numEulerianCircuits = G.numArborescences r * ∏ v, (G.outDeg v - 1)! := by
  classical
  obtain ⟨e₀, he₀⟩ := Finset.card_pos.mp (hpos r)
  have he₀ : G.tail e₀ = r := (mem_filter.mp he₀).2
  rw [← card_goodExitOrders (hpos := hpos) he₀, numEulerianCircuits]
  refine card_bij (fun T hT => G.circExitOrder (mem_filter.mp hT).2 e₀) ?_ ?_ ?_
  · intro T hT
    have hTS : G.IsTransitionSystem T := (mem_transitionSystems G).mp (mem_filter.mp hT).1
    simp only [mem_filter, mem_univ, true_and]
    refine ⟨?_, isArborescence_lastChoice_circExitOrder (hpos := hpos) (mem_filter.mp hT).2 hTS he₀⟩
    have h0 : pos T e₀ e₀ = 0 := by
      have := pos_circ (mem_filter.mp hT).2 e₀ (j := 0) (Fintype.card_pos_iff.mpr ⟨e₀⟩)
      rwa [circ_zero] at this
    rw [rk_circExitOrder, circRank, h0]
    rfl
  · intro T hT T' hT' h
    exact eq_of_circExitOrder_eq _ _ ((mem_transitionSystems G).mp (mem_filter.mp hT).1)
      ((mem_transitionSystems G).mp (mem_filter.mp hT').1) he₀ h
  · intro ρ hρ
    simp only [mem_filter, mem_univ, true_and] at hρ
    obtain ⟨T, hT, hTS, h⟩ := exists_circExitOrder_eq hG he₀ hρ.1 hρ.2
    exact ⟨T, mem_filter.mpr ⟨(mem_transitionSystems G).mpr hTS, hT⟩, h⟩

end Multidigraph

/-! ### Arborescences under relabelling of arcs -/

section Transport

open Finset

variable {V : Type*} [Fintype V] [DecidableEq V] {arc arc' : V → Type*} [∀ v, Fintype (arc v)]
  [∀ v, Fintype (arc' v)] {head : (v : V) → arc v → V} {head' : (v : V) → arc' v → V}

omit [Fintype V] [DecidableEq V] [∀ v, Fintype (arc v)] [∀ v, Fintype (arc' v)] in
/-- Arborescences are preserved by a relabelling of the arcs leaving each vertex. -/
lemma isArborescence_map_iff (ε : ∀ v, arc v ≃ arc' v) (hε : ∀ v a, head' v (ε v a) = head v a) (r : V)
    (ψ : ArcChoice arc) :
    IsArborescence head' r (fun v => (ψ v).map (ε v)) ↔ IsArborescence head r ψ := by
  have hnext : choiceNext head' (fun v => (ψ v).map (ε v)) = choiceNext head ψ := by
    funext v
    unfold choiceNext
    cases h : ψ v <;> simp [h, hε]
  unfold IsArborescence
  rw [hnext]
  simp

open scoped Classical in
/-- The number of spanning arborescences does not change under a relabelling of the arcs leaving each vertex. -/
lemma card_isArborescence_congr (ε : ∀ v, arc v ≃ arc' v) (hε : ∀ v a, head' v (ε v a) = head v a) (r : V) :
    #(univ.filter (IsArborescence head r)) = #(univ.filter (IsArborescence head' r)) := by
  refine card_nbij' (fun ψ v => (ψ v).map (ε v)) (fun ψ v => (ψ v).map (ε v).symm) ?_ ?_ ?_ ?_
  · intro ψ hψ
    simp only [coe_filter, Set.mem_ofPred_eq, mem_univ, true_and] at hψ ⊢
    exact (isArborescence_map_iff ε hε r ψ).mpr hψ
  · intro ψ hψ
    simp only [coe_filter, Set.mem_ofPred_eq, mem_univ, true_and] at hψ ⊢
    rw [← isArborescence_map_iff ε hε r]
    convert hψ using 2
    simp [Option.map_map]
  · intro ψ _
    funext v
    simp [Option.map_map]
  · intro ψ _
    funext v
    simp [Option.map_map]

end Transport

/-! ### The complement of a set of arcs in the complete digraph -/

section Complement

open Finset Multidigraph
open scoped Nat

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- The complement `K_V^* - F` of a set of arcs `F` in the complete digraph on `V`, as a multidigraph whose arcs are
the elements of `completeArcs V \ F`. -/
def complementGraph (F : Finset (V × V)) : Multidigraph V {e : V × V // e ∈ completeArcs V \ F} where
  tail e := e.1.1
  head e := e.1.2

/-- The arcs of `K_V^* - F` leaving `v` correspond to the heads `w` with `(v, w) ∈ K_V^* - F`. -/
def complementOutArcEquiv (F : Finset (V × V)) (v : V) :
    (complementGraph F).OutArc v ≃ {w // (v, w) ∈ completeArcs V \ F} where
  toFun e := ⟨e.1.1.2, by obtain ⟨⟨⟨a, b⟩, h⟩, rfl⟩ := e; exact h⟩
  invFun w := ⟨⟨(v, w.1), w.2⟩, rfl⟩
  left_inv e := by obtain ⟨⟨⟨a, b⟩, h⟩, rfl⟩ := e; rfl
  right_inv w := rfl

open scoped Classical in
/-- The number of spanning arborescences of the multidigraph `K_V^* - F` is the number counted in Lemma 5.2. -/
lemma numArborescences_complementGraph (F : Finset (V × V)) (r : V) :
    (complementGraph F).numArborescences r =
      #(univ.filter (IsArborescence (arcSetHead (completeArcs V \ F)) r)) := by
  rw [numArborescences]
  exact card_isArborescence_congr (head := (complementGraph F).outHead)
    (head' := arcSetHead (completeArcs V \ F)) (complementOutArcEquiv F) (fun _ _ => rfl) r

/-- Degree count in `K_V^* - F`: at every vertex, the arcs of `K_V^* - F`, the arcs of `F` and the
missing loop account for all of `V` (for out-arcs and for in-arcs). -/
lemma card_filter_complement_add {F : Finset (V × V)} (hF : ∀ e ∈ F, e.1 ≠ e.2) (v : V) :
    #(univ.filter fun w => (v, w) ∈ completeArcs V \ F) + #(univ.filter fun w => (v, w) ∈ F) + 1 =
      Fintype.card V ∧
    #(univ.filter fun u => (u, v) ∈ completeArcs V \ F) + #(univ.filter fun u => (u, v) ∈ F) + 1 =
      Fintype.card V := by
  have h1 : ∑ x : V, (if x = v then 1 else 0) = 1 := by simp
  constructor
  · rw [card_filter, card_filter, ← h1, ← sum_add_distrib, ← sum_add_distrib, ← card_univ, card_eq_sum_ones]
    refine sum_congr rfl fun x _ => ?_
    have := hF (v, x)
    by_cases hx : x = v <;> by_cases hF' : (v, x) ∈ F <;> simp_all [completeArcs, eq_comm]
  · rw [card_filter, card_filter, ← h1, ← sum_add_distrib, ← sum_add_distrib, ← card_univ, card_eq_sum_ones]
    refine sum_congr rfl fun x _ => ?_
    have := hF (x, v)
    by_cases hx : x = v <;> by_cases hF' : (x, v) ∈ F <;> simp_all [completeArcs]

/-- The out-degree of `v` in `K_V^* - F` is `|V| - 1 - d⁺_F(v)`. -/
lemma outDeg_complementGraph {F : Finset (V × V)} (hF : ∀ e ∈ F, e.1 ≠ e.2) (v : V) :
    (complementGraph F).outDeg v + #(univ.filter fun w => (v, w) ∈ F) + 1 = Fintype.card V := by
  rw [← card_outArc, Fintype.card_congr (complementOutArcEquiv F v), Fintype.card_subtype]
  exact (card_filter_complement_add hF v).1

/-- The in-degree of `v` in `K_V^* - F` is `|V| - 1 - d⁻_F(v)`. -/
lemma inDeg_complementGraph {F : Finset (V × V)} (hF : ∀ e ∈ F, e.1 ≠ e.2) (v : V) :
    (complementGraph F).inDeg v + #(univ.filter fun u => (u, v) ∈ F) + 1 = Fintype.card V := by
  have e : {e : {e : V × V // e ∈ completeArcs V \ F} // (complementGraph F).head e = v} ≃
      {u // (u, v) ∈ completeArcs V \ F} :=
    { toFun := fun e => ⟨e.1.1.1, by obtain ⟨⟨⟨a, b⟩, h⟩, rfl⟩ := e; exact h⟩
      invFun := fun u => ⟨⟨(u.1, v), u.2⟩, rfl⟩
      left_inv := fun e => by obtain ⟨⟨⟨a, b⟩, h⟩, rfl⟩ := e; rfl
      right_inv := fun _ => rfl }
  have hin : (complementGraph F).inDeg v = Fintype.card {e : {e : V × V // e ∈ completeArcs V \ F} //
      (complementGraph F).head e = v} := by rw [Fintype.card_subtype]; rfl
  rw [hin, Fintype.card_congr e, Fintype.card_subtype]
  exact (card_filter_complement_add hF v).2

/-- The complement of an Eulerian set of arcs without loops is Eulerian. -/
lemma isEulerian_complementGraph {F : Finset (V × V)} (hF : ∀ e ∈ F, e.1 ≠ e.2) (hE : IsEulerianArcSet F) :
    (complementGraph F).IsEulerian := by
  intro v
  have h1 := outDeg_complementGraph hF v
  have h2 := inDeg_complementGraph hF v
  rw [hE v] at h1
  omega

open scoped Classical in
/-- **Eulerian circuits of `K_V^* - F`** (the form of the BEST theorem used in Lemma 5.1 of the paper, for a general
finite vertex set). Let `F` be an Eulerian set of arcs without loops on a nonempty finite set `V`, with out-degrees
`d_v ≤ |V| - 2`. Then `ec(K_V^* - F) |V|^2 = det (|V| I - L_F) ∏_v (|V| - 2 - d_v)!`. -/
theorem numEulerianCircuits_complement {R : Type*} [CommRing R] [Nonempty V] {F : Finset (V × V)}
    (hF : ∀ e ∈ F, e.1 ≠ e.2) (hE : IsEulerianArcSet F)
    (hd : ∀ v, #(univ.filter fun w => (v, w) ∈ F) + 2 ≤ Fintype.card V) :
    ((complementGraph F).numEulerianCircuits : R) * (Fintype.card V : R) ^ 2 =
      ((Fintype.card V : R) • (1 : Matrix V V R) - outLaplacian R (arcSetHead F)).det *
        ∏ v, ((Fintype.card V - 2 - #(univ.filter fun w => (v, w) ∈ F))! : R) := by
  obtain ⟨r⟩ := ‹Nonempty V›
  have hdeg : ∀ v, (complementGraph F).outDeg v - 1 = Fintype.card V - 2 - #(univ.filter fun w => (v, w) ∈ F) :=
    fun v => by have := outDeg_complementGraph hF v; omega
  have hpos : ∀ v, 1 ≤ (complementGraph F).outDeg v := fun v => by
    have := outDeg_complementGraph hF v; have := hd v; omega
  rw [numEulerianCircuits_eq (isEulerian_complementGraph hF hE) hpos r, numArborescences_complementGraph,
    ← natCast_sq_mul_card_isArborescence_eq_det (R := R) hF hE r]
  simp only [hdeg]
  push_cast
  ring

open scoped Classical in
/-- **Eulerian circuits of `K_n^* - F`** (the form of the BEST theorem used in Lemma 5.1 of the paper). Let `n ≥ 2`
and let `F` be an Eulerian set of arcs without loops on `Fin n` whose out-degrees satisfy `d_v ≤ n - 2`. Then the
number of Eulerian circuits of `K_n^* - F` satisfies `ec(K_n^* - F) n^2 = det (n I - L_F) ∏_v (n - 2 - d_v)!`. -/
theorem numEulerianCircuits_complement_fin {R : Type*} [CommRing R] {n : ℕ} (hn : 2 ≤ n)
    {F : Finset (Fin n × Fin n)} (hF : ∀ e ∈ F, e.1 ≠ e.2) (hE : IsEulerianArcSet F)
    (hd : ∀ v, #(univ.filter fun w => (v, w) ∈ F) ≤ n - 2) :
    ((complementGraph F).numEulerianCircuits : R) * (n : R) ^ 2 =
      ((n : R) • (1 : Matrix (Fin n) (Fin n) R) - outLaplacian R (arcSetHead F)).det *
        ∏ v, ((n - 2 - #(univ.filter fun w => (v, w) ∈ F))! : R) := by
  have : Nonempty (Fin n) := ⟨⟨0, by omega⟩⟩
  have h := numEulerianCircuits_complement (R := R) hF hE (fun v => by rw [Fintype.card_fin]; have := hd v; omega)
  simpa using h

end Complement

end AlonTarsiOrders
