/-
Copyright (c) 2026 Nils Juenemann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Nils Juenemann
-/
import Mathlib

/-!
# The singleton rows (Lemma 3.5)

A row of the left core `P_c` (Section 3.3) has `s` singletons, `f_3` three-sets, `f_5` five-sets, `h_4` four-sets,
`h_6` six-sets and `n_2` pairs (the whole index set and the seven-sets do not occur in `P_c`), and the kind count
(display (3.3)) reads `s + 3 f_3 + 5 f_5 + 4 h_4 + 6 h_6 + 2 n_2 = 8` with `s + f` even, `f = f_3 + f_5`.

* `singleton_rows` (**Lemma 3.5**): the solutions with `1 ≤ s ≤ 7` are exactly the `13` types of the table.
* `singletonRowTable_aL_aR`: the columns `a_L = (s + f)/2 - 1` and `a_R = (s - f)/2 + 1 - h` of the table.
* `singleton_rows_i` to `singleton_rows_iv`: the consequences (i) to (iv).
* `singleton_free_rows`: the solutions with `s = 0` are the six types `2+2+2+2`, `6+2`, `4+2+2`, `4+4`, `3+3+2`,
  `5+3`.
-/

namespace AlonTarsiPPlus

/-- A row type: the numbers of singletons, three-sets, five-sets, four-sets, six-sets and pairs. -/
structure RowType where
  s : ℕ
  f3 : ℕ
  f5 : ℕ
  h4 : ℕ
  h6 : ℕ
  n2 : ℕ
  deriving DecidableEq, Repr

namespace RowType

/-- The number `f = f_3 + f_5` of high fermions. -/
def f (t : RowType) : ℕ := t.f3 + t.f5

/-- The number `h = h_4 + h_6` of high bosons. -/
def h (t : RowType) : ℕ := t.h4 + t.h6

/-- The kind count (3.3): `s + 3 f_3 + 5 f_5 + 4 h_4 + 6 h_6 + 2 n_2 = 8` and `s + f` even. -/
def KindCount (t : RowType) : Prop :=
  t.s + 3 * t.f3 + 5 * t.f5 + 4 * t.h4 + 6 * t.h6 + 2 * t.n2 = 8 ∧ (t.s + t.f) % 2 = 0

instance (t : RowType) : Decidable t.KindCount := by unfold KindCount; infer_instance

/-- `a_L = (s + f)/2 - 1`, as an integer. -/
def aL (t : RowType) : ℤ := ((t.s : ℤ) + t.f) / 2 - 1

/-- `a_R = (s - f)/2 + 1 - h`, as an integer. -/
def aR (t : RowType) : ℤ := ((t.s : ℤ) - t.f) / 2 + 1 - t.h

end RowType

open RowType

/-- The table of Lemma 3.5: `(s, f_3, f_5, h_4, h_6, n_2)` with the listed values `(a_L, a_R)`. -/
def singletonRowTable : List (RowType × ℤ × ℤ) :=
  [(⟨1, 0, 1, 0, 0, 1⟩, 0, 1),  -- 1+5+2
   (⟨1, 1, 0, 0, 0, 2⟩, 0, 1),  -- 1+3+2+2
   (⟨1, 1, 0, 1, 0, 0⟩, 0, 0),  -- 1+3+4
   (⟨2, 0, 0, 0, 0, 3⟩, 0, 2),  -- 1+1+2+2+2
   (⟨2, 0, 0, 0, 1, 0⟩, 0, 1),  -- 1+1+6
   (⟨2, 0, 0, 1, 0, 1⟩, 0, 1),  -- 1+1+4+2
   (⟨2, 2, 0, 0, 0, 0⟩, 1, 1),  -- 1+1+3+3
   (⟨3, 0, 1, 0, 0, 0⟩, 1, 2),  -- 1+1+1+5
   (⟨3, 1, 0, 0, 0, 1⟩, 1, 2),  -- 1+1+1+3+2
   (⟨4, 0, 0, 0, 0, 2⟩, 1, 3),  -- 1^4+2+2
   (⟨4, 0, 0, 1, 0, 0⟩, 1, 2),  -- 1^4+4
   (⟨5, 1, 0, 0, 0, 0⟩, 2, 3),  -- 1^5+3
   (⟨6, 0, 0, 0, 0, 1⟩, 2, 4)]  -- 1^6+2

/-- The `13` singleton row types. -/
def singletonRowTypes : List RowType := singletonRowTable.map Prod.fst

/-- The bounded form of Lemma 3.5, checked by evaluation. -/
theorem singleton_rows_bounded :
    ∀ s ∈ List.range 8, ∀ f3 ∈ List.range 3, ∀ f5 ∈ List.range 2, ∀ h4 ∈ List.range 3, ∀ h6 ∈ List.range 2,
      ∀ n2 ∈ List.range 5,
      ((⟨s, f3, f5, h4, h6, n2⟩ : RowType).KindCount ∧ 1 ≤ s) →
        (⟨s, f3, f5, h4, h6, n2⟩ : RowType) ∈ singletonRowTypes := by
  decide

/-- **Lemma 3.5.** The solutions of the kind count `s + 3 f_3 + 5 f_5 + 4 h_4 + 6 h_6 + 2 n_2 = 8`, `s + f` even,
with `1 ≤ s ≤ 7` are exactly the `13` types of `singletonRowTypes`. -/
theorem singleton_rows (t : RowType) : (t.KindCount ∧ 1 ≤ t.s ∧ t.s ≤ 7) ↔ t ∈ singletonRowTypes := by
  constructor
  · rintro ⟨⟨heq, hev⟩, h1, h7⟩
    obtain ⟨s, f3, f5, h4, h6, n2⟩ := t
    simp only at heq h1 h7
    exact singleton_rows_bounded s (List.mem_range.2 (by omega)) f3 (List.mem_range.2 (by omega)) f5
      (List.mem_range.2 (by omega)) h4 (List.mem_range.2 (by omega)) h6 (List.mem_range.2 (by omega)) n2
      (List.mem_range.2 (by omega)) ⟨⟨heq, hev⟩, h1⟩
  · intro ht
    have : ∀ t ∈ singletonRowTypes, t.KindCount ∧ 1 ≤ t.s ∧ t.s ≤ 7 := by decide
    exact this t ht

/-- The columns `a_L = (s + f)/2 - 1` and `a_R = (s - f)/2 + 1 - h` of the table of Lemma 3.5, with `s + f` and
`s - f` even. -/
theorem singletonRowTable_aL_aR :
    ∀ x ∈ singletonRowTable, x.1.aL = x.2.1 ∧ x.1.aR = x.2.2 ∧ ((x.1.s : ℤ) + x.1.f) % 2 = 0 ∧
      ((x.1.s : ℤ) - x.1.f) % 2 = 0 := by
  decide

/-- **Lemma 3.5 (i).** `h ≤ 1`, `f ≤ 2`, and `f ≤ 1` if `h = 1`. -/
theorem singleton_rows_i : ∀ t ∈ singletonRowTypes, t.h ≤ 1 ∧ t.f ≤ 2 ∧ (t.h = 1 → t.f ≤ 1) := by
  decide

/-- **Lemma 3.5 (ii).** `a_L` and `a_R` are integers (`s + f` and `s - f` are even), `0 ≤ a_L ≤ 2` and
`0 ≤ a_R ≤ 4`; if `h = 1`, then `a_L ≤ 1` and `a_R ≤ 2`. -/
theorem singleton_rows_ii : ∀ t ∈ singletonRowTypes,
    ((t.s : ℤ) + t.f) % 2 = 0 ∧ ((t.s : ℤ) - t.f) % 2 = 0 ∧
      0 ≤ t.aL ∧ t.aL ≤ 2 ∧ 0 ≤ t.aR ∧ t.aR ≤ 4 ∧ (t.h = 1 → t.aL ≤ 1 ∧ t.aR ≤ 2) := by
  decide

/-- **Lemma 3.5 (iii).** `n_2 + 2 h_4 + h_6 ≤ (3 s + f_3)/2` (multiplied by `2`). -/
theorem singleton_rows_iii : ∀ t ∈ singletonRowTypes, 2 * (t.n2 + 2 * t.h4 + t.h6) ≤ 3 * t.s + t.f3 := by
  decide

/-- **Lemma 3.5 (iv).** The only type with two high fermions is `1+1+3+3`, the only type with a high boson and a high
fermion is `1+3+4`, the only type with a six-set boson is `1+1+6`, and the high fermions of the first two are
three-sets. -/
theorem singleton_rows_iv : ∀ t ∈ singletonRowTypes,
    (t.f = 2 → t = ⟨2, 2, 0, 0, 0, 0⟩) ∧ (1 ≤ t.h ∧ 1 ≤ t.f → t = ⟨1, 1, 0, 1, 0, 0⟩) ∧
      (1 ≤ t.h6 → t = ⟨2, 0, 0, 0, 1, 0⟩) := by
  decide

/-- The six singleton-free types `2+2+2+2`, `6+2`, `4+2+2`, `4+4`, `3+3+2`, `5+3`. -/
def singletonFreeTypes : List RowType :=
  [⟨0, 0, 0, 0, 0, 4⟩, ⟨0, 0, 0, 0, 1, 1⟩, ⟨0, 0, 0, 1, 0, 2⟩, ⟨0, 0, 0, 2, 0, 0⟩, ⟨0, 2, 0, 0, 0, 1⟩,
    ⟨0, 1, 1, 0, 0, 0⟩]

/-- **Lemma 3.5**, last statement: the rows with `s = 0` are of the types `2+2+2+2`, `6+2`, `4+2+2`, `4+4`, `3+3+2`
and `5+3`. -/
theorem singleton_free_rows (t : RowType) : (t.KindCount ∧ t.s = 0) ↔ t ∈ singletonFreeTypes := by
  constructor
  · rintro ⟨⟨heq, hev⟩, h0⟩
    obtain ⟨s, f3, f5, h4, h6, n2⟩ := t
    simp only at heq h0
    subst h0
    have key : ∀ f3 ∈ List.range 3, ∀ f5 ∈ List.range 2, ∀ h4 ∈ List.range 3, ∀ h6 ∈ List.range 2,
        ∀ n2 ∈ List.range 5,
        (⟨0, f3, f5, h4, h6, n2⟩ : RowType).KindCount → (⟨0, f3, f5, h4, h6, n2⟩ : RowType) ∈ singletonFreeTypes := by
      decide
    exact key f3 (List.mem_range.2 (by omega)) f5 (List.mem_range.2 (by omega)) h4 (List.mem_range.2 (by omega))
      h6 (List.mem_range.2 (by omega)) n2 (List.mem_range.2 (by omega)) ⟨heq, hev⟩
  · intro ht
    have : ∀ t ∈ singletonFreeTypes, t.KindCount ∧ t.s = 0 := by decide
    exact this t ht

end AlonTarsiPPlus
