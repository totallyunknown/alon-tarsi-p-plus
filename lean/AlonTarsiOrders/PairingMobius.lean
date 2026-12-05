/-
Copyright (c) 2026 Nils Juenemann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Nils Juenemann
-/
import Mathlib

/-!
# The Möbius function of the partition lattice (Section 7, Theorem 7.4, Step 1)

For a finite set `S` and a map `r`, the sum of `μ(τ) = ∏_{B ∈ τ} (-1)^{|B|-1} (|B|-1)!` over the partitions `τ` of
`S` on whose blocks `r` is constant is `1` if `r` is injective on `S` and `0` otherwise (`mobius_sum_on`). This is
`Σ_{τ ≤ ker r} μ(0̂, τ) = [ker r = 0̂]` in the partition lattice, used in Step 1 of the proof of Theorem 7.4 of the
paper.

Proof: induction on `S`. The partitions of `insert x S` arise from the partitions `τ'` of `S` by adding `{x}` as a
block (`extendSingleton`) or by adding `x` to a block `C` of `τ'` (`extendInto`); this is a bijection
(`sum_finpartition_insert`). The second operation multiplies `μ` by `-|C|`, and the blocks `C` that can absorb `x`
(those with `r = r(x)`) partition the fibre of `r(x)` in `S`. Hence the sum for `insert x S` is
`(1 - #{y ∈ S : r y = r x})` times the sum for `S`.
-/

namespace AlonTarsiOrders

open Finset
open scoped Nat

variable {ι : Type*} [DecidableEq ι] {x : ι} {S : Finset ι}

/-! ## Adding and removing a point -/

/-- The partition of `S` obtained from a partition of `insert x S` by removing `x`. -/
def restrictPart (hx : x ∉ S) (τ : Finpartition (insert x S)) : Finpartition S :=
  Finpartition.ofExistsUnique ((τ.parts.image (·.erase x)).erase ∅)
    (by
      intro p hp a ha
      obtain ⟨-, hp⟩ := mem_erase.1 hp
      obtain ⟨d, hd, rfl⟩ := mem_image.1 hp
      rcases mem_insert.1 (τ.subset hd (mem_of_mem_erase ha)) with h | h
      · exact absurd h (ne_of_mem_erase ha)
      · exact h)
    (by
      intro a ha
      have hax : a ≠ x := by rintro rfl; exact hx ha
      have hm := τ.mem_part_self.2 (mem_insert_of_mem ha)
      refine ⟨(τ.part a).erase x, ⟨mem_erase.2 ⟨ne_empty_of_mem (mem_erase.2 ⟨hax, hm⟩),
        mem_image_of_mem _ (τ.part_mem.2 (mem_insert_of_mem ha))⟩, mem_erase.2 ⟨hax, hm⟩⟩, ?_⟩
      rintro t ⟨ht, hat⟩
      obtain ⟨-, ht⟩ := mem_erase.1 ht
      obtain ⟨d, hd, rfl⟩ := mem_image.1 ht
      rw [τ.part_eq_of_mem hd (mem_of_mem_erase hat)])
    (by simp)

lemma mem_restrictPart (hx : x ∉ S) (τ : Finpartition (insert x S)) {B : Finset ι} :
    B ∈ (restrictPart hx τ).parts ↔ B ≠ ∅ ∧ ∃ d ∈ τ.parts, d.erase x = B := by
  show B ∈ (τ.parts.image (·.erase x)).erase ∅ ↔ _
  simp only [mem_erase, mem_image, ne_eq]

/-- Adding `{x}` as a block. -/
def extendSingleton (hx : x ∉ S) (τ : Finpartition S) : Finpartition (insert x S) :=
  Finpartition.ofExistsUnique (insert {x} τ.parts)
    (by
      intro p hp
      rcases mem_insert.1 hp with rfl | hp
      · exact singleton_subset_iff.2 (mem_insert_self x S)
      · exact (τ.subset hp).trans (subset_insert x S))
    (by
      intro a ha
      rcases mem_insert.1 ha with rfl | ha
      · refine ⟨{a}, ⟨mem_insert_self _ _, mem_singleton_self a⟩, ?_⟩
        rintro t ⟨ht, hat⟩
        rcases mem_insert.1 ht with rfl | ht
        · rfl
        · exact absurd (τ.subset ht hat) hx
      · refine ⟨τ.part a, ⟨mem_insert_of_mem (τ.part_mem.2 ha), τ.mem_part_self.2 ha⟩, ?_⟩
        rintro t ⟨ht, hat⟩
        rcases mem_insert.1 ht with rfl | ht
        · rw [mem_singleton.1 hat] at ha; exact absurd ha hx
        · exact (τ.part_eq_of_mem ht hat).symm)
    (by
      simp only [mem_insert, not_or]
      exact ⟨(singleton_ne_empty x).symm, τ.empty_notMem_parts⟩)

lemma extendSingleton_parts (hx : x ∉ S) (τ : Finpartition S) :
    (extendSingleton hx τ).parts = insert {x} τ.parts := rfl

/-- Adding `x` to the block `C`. -/
def extendInto (hx : x ∉ S) (τ : Finpartition S) {C : Finset ι} (hC : C ∈ τ.parts) : Finpartition (insert x S) :=
  Finpartition.ofExistsUnique (insert (insert x C) (τ.parts.erase C))
    (by
      intro p hp
      rcases mem_insert.1 hp with rfl | hp
      · exact insert_subset_insert x (τ.subset hC)
      · exact (τ.subset (mem_of_mem_erase hp)).trans (subset_insert x S))
    (by
      intro a ha
      by_cases haC : a = x ∨ a ∈ C
      · refine ⟨insert x C, ⟨mem_insert_self _ _, mem_insert.2 haC⟩, ?_⟩
        rintro t ⟨ht, hat⟩
        rcases mem_insert.1 ht with rfl | ht
        · rfl
        · obtain ⟨htC, ht'⟩ := mem_erase.1 ht
          rcases haC with rfl | haC
          · exact absurd (τ.subset ht' hat) hx
          · exact absurd (τ.eq_of_mem_parts ht' hC hat haC) htC
      · rw [not_or] at haC
        have haS : a ∈ S := (mem_insert.1 ha).resolve_left haC.1
        have hne : τ.part a ≠ C := fun h => haC.2 (h ▸ τ.mem_part_self.2 haS)
        refine ⟨τ.part a, ⟨mem_insert_of_mem (mem_erase.2 ⟨hne, τ.part_mem.2 haS⟩), τ.mem_part_self.2 haS⟩, ?_⟩
        rintro t ⟨ht, hat⟩
        rcases mem_insert.1 ht with rfl | ht
        · exact absurd (mem_insert.1 hat) (not_or.2 haC)
        · exact (τ.part_eq_of_mem (mem_of_mem_erase ht) hat).symm)
    (by
      simp only [mem_insert, not_or]
      exact ⟨(insert_ne_empty x C).symm, fun h => τ.empty_notMem_parts (mem_of_mem_erase h)⟩)

lemma extendInto_parts (hx : x ∉ S) (τ : Finpartition S) {C : Finset ι} (hC : C ∈ τ.parts) :
    (extendInto hx τ hC).parts = insert (insert x C) (τ.parts.erase C) := rfl

lemma restrict_extendSingleton (hx : x ∉ S) (τ : Finpartition S) :
    restrictPart hx (extendSingleton hx τ) = τ := by
  apply Finpartition.ext
  ext B
  rw [mem_restrictPart, extendSingleton_parts]
  constructor
  · rintro ⟨hB, d, hd, rfl⟩
    rcases mem_insert.1 hd with rfl | hd
    · simp at hB
    · rwa [erase_eq_of_notMem (fun h => hx (τ.subset hd h))]
  · intro hB
    exact ⟨τ.ne_empty hB, B, mem_insert_of_mem hB, erase_eq_of_notMem (fun h => hx (τ.subset hB h))⟩

lemma restrict_extendInto (hx : x ∉ S) (τ : Finpartition S) {C : Finset ι} (hC : C ∈ τ.parts) :
    restrictPart hx (extendInto hx τ hC) = τ := by
  apply Finpartition.ext
  ext B
  rw [mem_restrictPart, extendInto_parts]
  constructor
  · rintro ⟨hB, d, hd, rfl⟩
    rcases mem_insert.1 hd with rfl | hd
    · rwa [erase_insert (fun h => hx (τ.subset hC h))]
    · rw [erase_eq_of_notMem (fun h => hx (τ.subset (mem_of_mem_erase hd) h))]
      exact mem_of_mem_erase hd
  · intro hB
    refine ⟨τ.ne_empty hB, ?_⟩
    by_cases hBC : B = C
    · subst hBC
      exact ⟨insert x B, mem_insert_self _ _, erase_insert (fun h => hx (τ.subset hB h))⟩
    · exact ⟨B, mem_insert_of_mem (mem_erase.2 ⟨hBC, hB⟩), erase_eq_of_notMem (fun h => hx (τ.subset hB h))⟩

/-- The partitions of `insert x S` restricting to `τ'` are `τ'` with `{x}` added and `τ'` with `x` added to a
block. -/
lemma fibre_restrict (hx : x ∉ S) (τ' : Finpartition S) :
    univ.filter (fun τ => restrictPart hx τ = τ') =
      insert (extendSingleton hx τ') (τ'.parts.attach.image fun C => extendInto hx τ' C.2) := by
  ext τ
  simp only [mem_filter, mem_univ, true_and, mem_insert, mem_image, mem_attach]
  constructor
  · rintro rfl
    by_cases hP : τ.part x = {x}
    · left
      apply Finpartition.ext
      ext B
      rw [extendSingleton_parts, mem_insert, mem_restrictPart]
      constructor
      · intro hB
        by_cases hxB : x ∈ B
        · left; rw [← hP, τ.part_eq_of_mem hB hxB]
        · right
          exact ⟨τ.ne_empty hB, B, hB, erase_eq_of_notMem hxB⟩
      · rintro (rfl | ⟨hB, d, hd, rfl⟩)
        · rw [← hP]; exact τ.part_mem.2 (mem_insert_self x S)
        · by_cases hxd : x ∈ d
          · rw [← τ.part_eq_of_mem hd hxd, hP, erase_singleton] at hB
            exact absurd rfl hB
          · rwa [erase_eq_of_notMem hxd]
    · right
      have hxP : x ∈ τ.part x := τ.mem_part_self.2 (mem_insert_self x S)
      have hPmem : τ.part x ∈ τ.parts := τ.part_mem.2 (mem_insert_self x S)
      have hCne : (τ.part x).erase x ≠ ∅ := by
        intro h
        apply hP
        rw [← insert_erase hxP, h]; rfl
      have hC : (τ.part x).erase x ∈ (restrictPart hx τ).parts :=
        (mem_restrictPart hx τ).2 ⟨hCne, _, hPmem, rfl⟩
      refine ⟨⟨_, hC⟩, ?_⟩
      apply Finpartition.ext
      ext B
      simp only [extendInto_parts, mem_insert, mem_erase, mem_restrictPart]
      rw [insert_erase hxP]
      constructor
      · rintro (rfl | ⟨hBC, hB, d, hd, rfl⟩)
        · exact hPmem
        · by_cases hxd : x ∈ d
          · rw [τ.part_eq_of_mem hd hxd] at hBC
            exact absurd rfl hBC
          · rwa [erase_eq_of_notMem hxd]
      · intro hB
        by_cases hxB : x ∈ B
        · left; exact (τ.part_eq_of_mem hB hxB).symm
        · right
          refine ⟨fun h => ?_, τ.ne_empty hB, B, hB, erase_eq_of_notMem hxB⟩
          obtain ⟨b, hb⟩ := τ.nonempty_of_mem_parts hB
          have hb' : b ∈ τ.part x := mem_of_mem_erase (h ▸ hb)
          have := τ.eq_of_mem_parts hB hPmem hb hb'
          exact hxB (this ▸ hxP)
  · rintro (rfl | ⟨⟨C, hC⟩, rfl⟩)
    · exact restrict_extendSingleton hx τ'
    · exact restrict_extendInto hx τ' hC

/-- Summing over the partitions of `insert x S` by their restriction to `S`. -/
theorem sum_finpartition_insert {M : Type*} [AddCommMonoid M] (hx : x ∉ S) (G : Finpartition (insert x S) → M) :
    ∑ τ, G τ = ∑ τ' : Finpartition S,
      (G (extendSingleton hx τ') + ∑ C ∈ τ'.parts.attach, G (extendInto hx τ' C.2)) := by
  rw [← Finset.sum_fiberwise univ (restrictPart hx) G]
  refine sum_congr rfl fun τ' _ => ?_
  rw [fibre_restrict hx τ', sum_insert, sum_image]
  · rintro ⟨C₁, hC₁⟩ - ⟨C₂, hC₂⟩ - h
    have h' : extendInto hx τ' hC₁ = extendInto hx τ' hC₂ := h
    have hm : insert x C₁ ∈ (extendInto hx τ' hC₂).parts := by
      rw [← h', extendInto_parts]; exact mem_insert_self _ _
    rw [extendInto_parts, mem_insert] at hm
    rcases hm with hm | hm
    · have e : (insert x C₁).erase x = (insert x C₂).erase x := by rw [hm]
      rw [erase_insert (fun h => hx (τ'.subset hC₁ h)), erase_insert (fun h => hx (τ'.subset hC₂ h))] at e
      exact Subtype.ext e
    · exact absurd (τ'.subset (mem_of_mem_erase hm) (mem_insert_self x C₁)) hx
  · simp only [mem_image, mem_attach, true_and, not_exists]
    rintro ⟨C, hC⟩ h
    have h' : extendInto hx τ' hC = extendSingleton hx τ' := h
    have hm : {x} ∈ (extendInto hx τ' hC).parts := by
      rw [h', extendSingleton_parts]; exact mem_insert_self _ _
    rw [extendInto_parts, mem_insert] at hm
    rcases hm with hm | hm
    · obtain ⟨c, hc⟩ := τ'.nonempty_of_mem_parts hC
      have : c ∈ ({x} : Finset ι) := hm ▸ mem_insert_of_mem hc
      rw [mem_singleton.1 this] at hc
      exact hx (τ'.subset hC hc)
    · exact hx (τ'.subset (mem_of_mem_erase hm) (mem_singleton_self x))

/-! ## The Möbius sum -/

variable {α : Type*} [DecidableEq α]

/-- `μ(τ) = ∏_{B ∈ τ} (-1)^{|B|-1} (|B|-1)!`. -/
def mobOn {S : Finset ι} (τ : Finpartition S) : ℤ := ∏ B ∈ τ.parts, (-1) ^ (#B - 1) * ((#B - 1)! : ℤ)

/-- `r` is constant on the blocks of `τ`. -/
def CompatOn (r : ι → α) {S : Finset ι} (τ : Finpartition S) : Prop :=
  ∀ B ∈ τ.parts, ∀ i ∈ B, ∀ j ∈ B, r i = r j

instance (r : ι → α) {S : Finset ι} (τ : Finpartition S) : Decidable (CompatOn r τ) := by
  unfold CompatOn; infer_instance

lemma mobOn_extendSingleton (hx : x ∉ S) (τ : Finpartition S) : mobOn (extendSingleton hx τ) = mobOn τ := by
  rw [mobOn, extendSingleton_parts, prod_insert (fun h => hx (τ.subset h (mem_singleton_self x)))]
  simp [mobOn]

lemma mobOn_extendInto (hx : x ∉ S) (τ : Finpartition S) {C : Finset ι} (hC : C ∈ τ.parts) :
    mobOn (extendInto hx τ hC) = -(#C : ℤ) * mobOn τ := by
  have hxC : x ∉ C := fun h => hx (τ.subset hC h)
  rw [mobOn, extendInto_parts, prod_insert (fun h => hx (τ.subset (mem_of_mem_erase h) (mem_insert_self x C))),
    mobOn, ← mul_prod_erase _ _ hC, card_insert_of_notMem hxC]
  obtain ⟨m, hm⟩ : ∃ m, #C = m + 1 := Nat.exists_eq_add_one.2 (card_pos.2 (τ.nonempty_of_mem_parts hC))
  rw [hm]
  simp only [Nat.add_sub_cancel, Nat.factorial_succ, pow_succ]
  push_cast
  ring

omit [DecidableEq α] in
lemma compatOn_extendSingleton (r : ι → α) (hx : x ∉ S) (τ : Finpartition S) :
    CompatOn r (extendSingleton hx τ) ↔ CompatOn r τ := by
  unfold CompatOn
  rw [extendSingleton_parts, forall_mem_insert]
  simp only [mem_singleton, forall_eq, true_and]

omit [DecidableEq α] in
lemma compatOn_extendInto (r : ι → α) (hx : x ∉ S) (τ : Finpartition S) {C : Finset ι} (hC : C ∈ τ.parts) :
    CompatOn r (extendInto hx τ hC) ↔ CompatOn r τ ∧ ∀ c ∈ C, r c = r x := by
  unfold CompatOn
  rw [extendInto_parts, forall_mem_insert]
  constructor
  · rintro ⟨h1, h2⟩
    have hc : ∀ c ∈ C, r c = r x := fun c hc => h1 c (mem_insert_of_mem hc) x (mem_insert_self x C)
    refine ⟨fun B hB i hi j hj => ?_, hc⟩
    by_cases hBC : B = C
    · subst hBC; rw [hc i hi, hc j hj]
    · exact h2 B (mem_erase.2 ⟨hBC, hB⟩) i hi j hj
  · rintro ⟨h1, h2⟩
    refine ⟨fun i hi j hj => ?_, fun B hB => h1 B (mem_of_mem_erase hB)⟩
    have hv : ∀ l ∈ insert x C, r l = r x := by
      intro l hl
      rcases mem_insert.1 hl with rfl | hl
      · rfl
      · exact h2 l hl
    rw [hv i hi, hv j hj]

/-- The blocks on which `r` takes the value `r x` partition the fibre of `r x`. -/
lemma sum_card_fibre (r : ι → α) (τ : Finpartition S) (hτ : CompatOn r τ) (x : ι) :
    ∑ C ∈ τ.parts, (if ∀ c ∈ C, r c = r x then (#C : ℤ) else 0) = #{y ∈ S | r y = r x} := by
  have hS : S.filter (fun y => r y = r x) = τ.parts.biUnion fun C => C.filter fun y => r y = r x := by
    conv_lhs => rw [← τ.biUnion_parts]
    rw [filter_biUnion]
    rfl
  rw [hS, card_biUnion]
  · push_cast
    refine sum_congr rfl fun C hC => ?_
    split_ifs with h
    · rw [filter_true_of_mem h]
    · obtain ⟨c, hc, hrc⟩ := not_forall₂.1 h
      rw [filter_false_of_mem fun y hy hry => hrc ((hτ C hC c hc y hy).trans hry), card_empty, Nat.cast_zero]
  · intro C hC D hD hCD
    exact Disjoint.mono (filter_subset _ _) (filter_subset _ _) (τ.disjoint hC hD hCD)

/-- **The Möbius function of the partition lattice.** `Σ_{τ} [r constant on the blocks of τ] μ(τ)` over the
partitions `τ` of `S` is `1` if `r` is injective on `S` and `0` otherwise. -/
theorem mobius_sum_on (r : ι → α) (S : Finset ι) :
    ∑ τ : Finpartition S, (if CompatOn r τ then mobOn τ else 0) = if Set.InjOn r S then 1 else 0 := by
  induction S using Finset.induction_on with
  | empty =>
    have : Unique (Finpartition (∅ : Finset ι)) := (inferInstance : Unique (Finpartition (⊥ : Finset ι)))
    rw [Fintype.sum_unique]
    have hp : (default : Finpartition (∅ : Finset ι)).parts = ∅ := Finpartition.parts_eq_empty_iff.2 rfl
    simp [CompatOn, mobOn, hp]
  | insert x S hx ih =>
    rw [sum_finpartition_insert hx]
    set m : ℤ := ((#{y ∈ S | r y = r x} : ℕ) : ℤ)
    have hstep : ∀ τ' : Finpartition S,
        ((if CompatOn r (extendSingleton hx τ') then mobOn (extendSingleton hx τ') else 0) +
          ∑ C ∈ τ'.parts.attach, (if CompatOn r (extendInto hx τ' C.2) then mobOn (extendInto hx τ' C.2) else 0)) =
        (if CompatOn r τ' then mobOn τ' else 0) * (1 - m) := by
      intro τ'
      simp only [compatOn_extendSingleton, mobOn_extendSingleton, compatOn_extendInto, mobOn_extendInto]
      by_cases hc : CompatOn r τ'
      · simp only [hc, true_and, ite_true]
        rw [sum_attach τ'.parts fun C => if ∀ c ∈ C, r c = r x then -(#C : ℤ) * mobOn τ' else 0]
        have : ∀ C ∈ τ'.parts, (if ∀ c ∈ C, r c = r x then -(#C : ℤ) * mobOn τ' else 0) =
            -mobOn τ' * (if ∀ c ∈ C, r c = r x then (#C : ℤ) else 0) := by
          intro C _; split_ifs <;> ring
        rw [sum_congr rfl this, ← mul_sum, sum_card_fibre r τ' hc x]
        ring
      · simp [hc]
    rw [sum_congr rfl fun τ' _ => hstep τ', ← sum_mul, ih]
    have hiff : Set.InjOn r ↑(insert x S) ↔ Set.InjOn r S ∧ r x ∉ r '' S := by
      rw [coe_insert]; exact Set.injOn_insert (fun h => hx h)
    by_cases hinj : Set.InjOn r S
    · by_cases he : r x ∈ r '' S
      · obtain ⟨y, hy, hyx⟩ := he
        have hm : m = 1 := by
          have h1 : #{y ∈ S | r y = r x} = 1 := by
            refine card_eq_one.2 ⟨y, eq_singleton_iff_unique_mem.2 ⟨mem_filter.2 ⟨hy, hyx⟩, fun z hz => ?_⟩⟩
            obtain ⟨hz, hzx⟩ := mem_filter.1 hz
            exact hinj hz hy (hzx.trans hyx.symm)
          simp [m, h1]
        rw [ite_eq_left hinj, ite_eq_right (fun h => (hiff.1 h).2 ⟨y, hy, hyx⟩), hm]
        ring
      · have hm : m = 0 := by
          have : #{y ∈ S | r y = r x} = 0 :=
            card_eq_zero.2 (filter_eq_empty_iff.2 fun y hy hyx => he ⟨y, hy, hyx⟩)
          simp [m, this]
        rw [ite_eq_left hinj, ite_eq_left (hiff.2 ⟨hinj, he⟩), hm]
        ring
    · rw [ite_eq_right hinj, ite_eq_right (fun h => hinj (hiff.1 h).1), zero_mul]

end AlonTarsiOrders
