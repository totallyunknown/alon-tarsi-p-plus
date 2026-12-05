/-
Copyright (c) 2026 Nils Juenemann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Nils Juenemann
-/
import Mathlib

/-!
# Inversion counts and signs of segment rearrangements (Section 7, Theorem 7.4, Step 3)

Sign bookkeeping for the proof of the pairing formula (Theorem 7.4 of the paper). For a list `l` over a linear
order, `invCount l` is the number of inversions (pairs of positions `s < t` with `l[t] < l[s]`).

* `sign_eq_neg_one_pow_invCount`: the sign of a permutation `σ` of `Fin n` is `(-1)^(inversions of σ)`;
* `neg_one_pow_invCount_map`: for an enumeration `u` of `Fin n` (a duplicate-free list of length `n`) and a
  permutation `Θ`, `(-1)^inv(Θ u) = sgn Θ · (-1)^inv(u)` (the sign of a permutation computed in two orders);
* `invCount_flatMap_perm_parity`: if a list of consecutive segments is rearranged (the segments are moved as wholes),
  the inversion parity changes by the number of pairs of odd-length segments whose relative order is reversed,
  which is the inversion parity of the keys of the odd segments (the Koszul sign of Step 3 in the paper).
-/

namespace AlonTarsiOrders

open Finset Equiv

section Inversions

variable {α β : Type*} [LinearOrder α] [LinearOrder β]

/-- The number of inversions of a list: pairs of positions `s < t` with `l[t] < l[s]`. -/
def invCount : List α → ℕ
  | [] => 0
  | a :: l => l.countP (fun b => b < a) + invCount l

@[simp] lemma invCount_nil : invCount ([] : List α) = 0 := rfl

@[simp] lemma invCount_cons (a : α) (l : List α) :
    invCount (a :: l) = l.countP (fun b => b < a) + invCount l := rfl

/-- The inversions between two lists: pairs `(a, b)`, `a` from the first, `b` from the second list, `b < a`. -/
def crossCount (l₁ l₂ : List α) : ℕ := (l₁.map fun a => l₂.countP (fun b => b < a)).sum

@[simp] lemma crossCount_nil_left (l : List α) : crossCount [] l = 0 := rfl

@[simp] lemma crossCount_cons_left (a : α) (l₁ l₂ : List α) :
    crossCount (a :: l₁) l₂ = l₂.countP (fun b => b < a) + crossCount l₁ l₂ := by
  simp [crossCount]

lemma crossCount_append_left (l₁ l₂ m : List α) :
    crossCount (l₁ ++ l₂) m = crossCount l₁ m + crossCount l₂ m := by
  simp [crossCount]

lemma crossCount_append_right (l m₁ m₂ : List α) :
    crossCount l (m₁ ++ m₂) = crossCount l m₁ + crossCount l m₂ := by
  induction l with
  | nil => simp
  | cons a l ih => simp only [crossCount_cons_left, List.countP_append, ih]; omega

lemma invCount_append (l₁ l₂ : List α) :
    invCount (l₁ ++ l₂) = invCount l₁ + invCount l₂ + crossCount l₁ l₂ := by
  induction l₁ with
  | nil => simp
  | cons a l ih => simp only [List.cons_append, invCount_cons, List.countP_append, ih, crossCount_cons_left]; omega

lemma crossCount_perm_right {l m₁ m₂ : List α} (h : m₁.Perm m₂) : crossCount l m₁ = crossCount l m₂ := by
  unfold crossCount
  congr 1
  exact List.map_congr_left fun a _ => h.countP_eq _

lemma crossCount_eq_zero {l₁ l₂ : List α} (h : ∀ a ∈ l₁, ∀ b ∈ l₂, a < b) : crossCount l₁ l₂ = 0 := by
  induction l₁ with
  | nil => rfl
  | cons a l ih =>
    rw [crossCount_cons_left, ih fun a' ha' => h a' (List.mem_cons_of_mem _ ha'), add_zero,
      List.countP_eq_zero]
    intro b hb
    simpa using (h a List.mem_cons_self b hb).le

omit [LinearOrder α] in
lemma sum_map_ite (l : List α) (p : α → Bool) :
    (l.map fun b => if p b = true then 1 else 0).sum = l.countP p := by
  induction l with
  | nil => rfl
  | cons a l ih => cases h : p a <;> simp [h, ih]; omega

/-- For lists without common elements, every pair `(a, b)` is an inversion in exactly one order. -/
lemma crossCount_add_crossCount {l₁ l₂ : List α} (h : ∀ a ∈ l₁, a ∉ l₂) :
    crossCount l₁ l₂ + crossCount l₂ l₁ = l₁.length * l₂.length := by
  induction l₁ with
  | nil => simp [crossCount]
  | cons a l ih =>
    have h2 : crossCount l₂ (a :: l) = l₂.countP (fun b => a < b) + crossCount l₂ l := by
      clear h ih
      induction l₂ with
      | nil => rfl
      | cons b l₂ ih2 =>
        simp only [crossCount_cons_left, List.countP_cons, ih2, decide_eq_true_eq]
        split_ifs <;> omega
    have hl : l₂.countP (fun b => b < a) + l₂.countP (fun b => a < b) = l₂.length := by
      rw [List.length_eq_countP_add_countP (fun b => decide (b < a))]
      congr 1
      refine List.countP_congr fun b hb => ?_
      have hba : b ≠ a := fun e => h a List.mem_cons_self (e ▸ hb)
      simp only [decide_eq_true_eq, not_lt]
      exact ⟨fun h' => h'.le, fun h' => lt_of_le_of_ne h' hba.symm⟩
    rw [crossCount_cons_left, h2, List.length_cons, Nat.add_mul, one_mul,
      ← ih fun a' ha' => h a' (List.mem_cons_of_mem _ ha')]
    omega

/-- A strictly increasing list has no inversions. -/
lemma invCount_eq_zero_of_pairwise {l : List α} (h : l.Pairwise (· < ·)) : invCount l = 0 := by
  induction l with
  | nil => rfl
  | cons a l ih =>
    rw [List.pairwise_cons] at h
    rw [invCount_cons, ih h.2, add_zero, List.countP_eq_zero]
    intro b hb
    simpa using (h.1 b hb).le

/-- Inversions are invariant under strictly monotone maps. -/
lemma invCount_map {f : α → β} (hf : StrictMono f) (l : List α) : invCount (l.map f) = invCount l := by
  induction l with
  | nil => rfl
  | cons a l ih =>
    simp only [List.map_cons, invCount_cons, ih, List.countP_map]
    congr 1
    exact List.countP_congr fun b _ => by simp [Function.comp, hf.lt_iff_lt]

/-- Inversions of a concatenation of lists that are increasing from block to block. -/
lemma invCount_flatten_ofFn {N : ℕ} (row : Fin N → List α)
    (h : ∀ v w : Fin N, v < w → ∀ a ∈ row v, ∀ b ∈ row w, a < b) :
    invCount (List.ofFn row).flatten = ∑ v, invCount (row v) := by
  induction N with
  | zero => simp
  | succ N ih =>
    rw [List.ofFn_succ, List.flatten_cons, invCount_append, Fin.sum_univ_succ,
      ih (fun v => row v.succ) fun v w hvw => h _ _ (Fin.succ_lt_succ_iff.2 hvw),
      crossCount_eq_zero, add_zero]
    intro a ha b hb
    obtain ⟨l, hl, hbl⟩ := List.mem_flatten.1 hb
    obtain ⟨w, rfl⟩ := List.mem_ofFn.1 hl
    exact h 0 w.succ (Fin.succ_pos w) a ha b hbl

end Inversions

/-! ## Signs of permutations of `Fin n` -/

section Sign

variable {n : ℕ}

/-- Mathlib's `signAux` (a product over the pairs `b < a`) agrees with the sign. -/
lemma sign_eq_signAux (σ : Perm (Fin n)) : Perm.sign σ = Perm.signAux σ := by
  induction σ using Perm.swap_induction_on with
  | one => simp [Perm.signAux_one]
  | swap_mul f x y hxy ih => rw [Perm.sign_mul, Perm.signAux_mul, ih, Perm.sign_swap hxy, Perm.signAux_swap hxy]

lemma countP_ofFn {α : Type*} (g : Fin n → α) (p : α → Bool) :
    (List.ofFn g).countP p = #{i | p (g i)} := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [List.ofFn_succ, List.countP_cons, ih, Fin.card_filter_univ_succ]
    split_ifs <;> simp_all

/-- The inversions of `List.ofFn f`, counted by their first position. -/
lemma invCount_ofFn {α : Type*} [LinearOrder α] (f : Fin n → α) :
    invCount (List.ofFn f) = ∑ a, #{b | a < b ∧ f b < f a} := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [List.ofFn_succ, invCount_cons, ih, Fin.sum_univ_succ]
    congr 1
    · rw [countP_ofFn, Fin.card_filter_univ_succ]
      simp [Fin.succ_pos]
    · refine Finset.sum_congr rfl fun a _ => ?_
      rw [Fin.card_filter_univ_succ]
      simp [Fin.succ_lt_succ_iff]

/-- The sign of a permutation of `Fin n` is `(-1)^(number of inversions)`. -/
theorem sign_eq_neg_one_pow_invCount (σ : Perm (Fin n)) :
    ((Perm.sign σ : ℤˣ) : ℤ) = (-1) ^ invCount (List.ofFn σ) := by
  rw [sign_eq_signAux, Perm.signAux, Units.coe_prod]
  simp only [apply_ite Units.val, Units.val_neg, Units.val_one]
  rw [Finset.prod_ite, prod_const_one, mul_one, prod_const, invCount_ofFn, ← card_sigma]
  congr 1
  refine Finset.card_bij' (fun x _ => ⟨x.2, x.1⟩) (fun x _ => ⟨x.2, x.1⟩) ?_ ?_ ?_ ?_
  · rintro ⟨a, b⟩ hx
    simp only [mem_filter, Perm.mem_finPairsLT] at hx
    simp only [mem_sigma, mem_univ, mem_filter, true_and]
    exact ⟨hx.1, lt_of_le_of_ne hx.2 (fun e => hx.1.ne (σ.injective e).symm)⟩
  · rintro ⟨a, b⟩ hx
    simp only [mem_sigma, mem_univ, mem_filter, true_and] at hx
    simp only [mem_filter, Perm.mem_finPairsLT]
    exact ⟨hx.1, hx.2.le⟩
  · intro x _; rfl
  · intro x _; rfl

/-- A duplicate-free list of length `n` over `Fin n` is `List.ofFn e` for a permutation `e`. -/
lemma exists_perm_ofFn {u : List (Fin n)} (hu : u.Nodup) (hl : u.length = n) :
    ∃ e : Perm (Fin n), List.ofFn e = u := by
  have hinj : Function.Injective fun s : Fin n => u.get (s.cast hl.symm) := by
    intro s t hst
    have := (List.Nodup.get_inj_iff hu).1 hst
    exact Fin.ext (by simpa [Fin.ext_iff] using this)
  refine ⟨Equiv.ofBijective _ (Finite.injective_iff_bijective.1 hinj), ?_⟩
  apply List.ext_get (by simp [hl])
  intro i h1 h2
  simp

/-- The sign of `Θ` computed in the order of an enumeration `u` of `Fin n`:
`(-1)^inv(Θ u) = sgn Θ · (-1)^inv(u)`. -/
theorem neg_one_pow_invCount_map {u : List (Fin n)} (hu : u.Nodup) (hl : u.length = n) (Θ : Perm (Fin n)) :
    (-1 : ℤ) ^ invCount (u.map Θ) = ((Perm.sign Θ : ℤˣ) : ℤ) * (-1) ^ invCount u := by
  obtain ⟨e, rfl⟩ := exists_perm_ofFn hu hl
  rw [List.map_ofFn, show (⇑Θ ∘ ⇑e : Fin n → Fin n) = ⇑(Θ * e) from rfl, ← sign_eq_neg_one_pow_invCount,
    ← sign_eq_neg_one_pow_invCount, Perm.sign_mul, Units.val_mul]

end Sign

/-! ## Moving segments as wholes -/

section Segments

variable {τ α κ : Type*} [LinearOrder α] [LinearOrder κ]

/-- **Koszul sign of a segment rearrangement.** Let `T₁` and `T₂` be two orderings of the same tokens, each token `t`
standing for the segment `seg t`, and let `p` select the tokens of odd length. Concatenating the segments in the two
orders changes the inversion parity by the inversion parities of the keys of the odd tokens in the two orders
(provided all entries are distinct and the odd tokens have distinct keys). -/
theorem invCount_flatMap_perm_parity (seg : τ → List α) (key : τ → κ) (p : τ → Bool)
    (hp : ∀ t, p t = true ↔ Odd (seg t).length) {T₁ T₂ : List τ} (h : T₁.Perm T₂)
    (hnd : (T₁.flatMap seg).Nodup) (hk : ((T₁.filter p).map key).Nodup) :
    (invCount (T₁.flatMap seg) + invCount (T₂.flatMap seg)) % 2 =
      (invCount ((T₁.filter p).map key) + invCount ((T₂.filter p).map key)) % 2 := by
  induction h with
  | nil => simp
  | cons x h ih =>
    rename_i l₁ l₂
    simp only [List.flatMap_cons, invCount_append] at hnd ⊢
    have hp' := (h.flatMap_right seg)
    rw [crossCount_perm_right hp'.symm]
    have hnd' : (l₁.flatMap seg).Nodup := (List.nodup_append.1 hnd).2.1
    by_cases hx : p x = true
    · simp only [List.filter_cons, hx, ite_true, List.map_cons, invCount_cons] at hk ⊢
      rw [((h.filter p).map key).countP_eq]
      have := ih hnd' (List.nodup_cons.1 hk).2
      omega
    · simp only [List.filter_cons, hx, Bool.false_eq_true, ite_false] at hk ⊢
      have := ih hnd' hk
      omega
  | swap x y l =>
    simp only [List.flatMap_cons, ← List.append_assoc, invCount_append, crossCount_append_left] at hnd ⊢
    have hd : ∀ a ∈ seg y, a ∉ seg x := by
      intro a hay hax
      have h1 := (List.nodup_append.1 hnd).1
      exact (List.nodup_append.1 h1).2.2 a hay a hax rfl
    have hc := crossCount_add_crossCount hd
    have hpar : (seg y).length * (seg x).length % 2 = if p x = true ∧ p y = true then 1 else 0 := by
      rw [Nat.mul_mod]
      have hx := hp x; have hy := hp y
      rcases Nat.even_or_odd (seg x).length with hex | hox <;>
        rcases Nat.even_or_odd (seg y).length with hey | hoy
      · rw [Nat.even_iff.1 hex, Nat.even_iff.1 hey]
        simp [show p x ≠ true from fun h => (Nat.not_odd_iff_even.2 hex) (hx.1 h)]
      · rw [Nat.even_iff.1 hex, Nat.odd_iff.1 hoy]
        simp [show p x ≠ true from fun h => (Nat.not_odd_iff_even.2 hex) (hx.1 h)]
      · rw [Nat.odd_iff.1 hox, Nat.even_iff.1 hey]
        simp [show p y ≠ true from fun h => (Nat.not_odd_iff_even.2 hey) (hy.1 h)]
      · rw [Nat.odd_iff.1 hox, Nat.odd_iff.1 hoy]
        simp [hx.2 hox, hy.2 hoy]
    generalize (seg y).length * (seg x).length = m at hc hpar
    by_cases hx : p x = true <;> by_cases hy : p y = true
    · simp only [List.filter_cons, hx, hy, ite_true, List.map_cons, invCount_cons, List.countP_cons] at hk ⊢
      simp only [hx, hy, and_self, ite_true] at hpar
      have hne : key x ≠ key y := fun e => (List.nodup_cons.1 hk).1 (by simp [e])
      rcases lt_or_gt_of_ne hne with hlt | hlt
      · simp only [hlt, decide_true, ite_true, not_lt.2 hlt.le, decide_false, Bool.false_eq_true, ite_false]
        omega
      · simp only [hlt, decide_true, ite_true, not_lt.2 hlt.le, decide_false, Bool.false_eq_true, ite_false]
        omega
    all_goals
      simp only [List.filter_cons, hx, hy, ite_true, ite_false, Bool.false_eq_true, List.map_cons,
        invCount_cons] at hk ⊢
      simp [hx, hy] at hpar
      omega
  | trans h₁ h₂ ih₁ ih₂ =>
    have hnd₂ := ((h₁.flatMap_right seg).nodup_iff).1 hnd
    have hk₂ := (((h₁.filter p).map key).nodup_iff).1 hk
    have := ih₁ hnd hk
    have := ih₂ hnd₂ hk₂
    omega

end Segments

end AlonTarsiOrders
