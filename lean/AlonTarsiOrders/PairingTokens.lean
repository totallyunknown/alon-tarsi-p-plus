/-
Copyright (c) 2026 Nils Juenemann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Nils Juenemann
-/
import Mathlib
import Common.WeightedPermanent
import AlonTarsiOrders.PairingAlgebra

/-!
# Tokens, signs and bijections (Section 7, Theorem 7.4, Steps 2 to 4)

Fix row partitions `(τ_v)_{v < N}` of `I = Fin q`. A tuple `π : I → Perm (Fin N)` is compatible with `(τ_v)`
(`CompatTuple`) if `π_i(v) = π_j(v)` whenever `i, j` share a block of `τ_v`. A pair `(v, B)` with `B ∈ τ_v` is a
token sent by row `v`; a compatible tuple sends it to the column `π_i(v)`, `i ∈ B`, and the types of the tokens
received by a column `c` form a partition `σ_c` of `I` (`Recv`, `existsUnique_recv`). This file proves
(`tokens_sum`, Steps 2 to 4 of the proof of Theorem 7.4 in the paper)

`∏_v ε(τ_v) Σ_{π compatible} ∏_i sgn π_i = Σ_{(σ_c)} ∏_c ε(σ_c) w(τ, σ)`,

where `w(τ, σ)` (`wordPairing`) is the pairing of the word products of the two tuples of partitions. The proof:

* `compatSum_eq_zero_of_not_nodup` (Step 4, odd blocks): if an odd block is sent twice, swapping the values of the
  two rows in all `π_i`, `i ∈ B`, is a sign-reversing involution;
* `sign_compat` (Step 3): `∏_i sgn π_i = ∏_v ε(τ_v) ∏_c ε(σ_c) κ(τ) κ(σ)`, via the permutation
  `Θ(v, i) = (π_i(v), i)` of `Fin N × Fin q`, computed in the row order and in the column order of the tokens;
* `card_recv` (Steps 2 and 4, even blocks): the compatible tuples with given `(σ_c)` correspond to the families of
  bijections, for every block `B`, from the rows sending `B` to the columns receiving `B`.
-/

namespace AlonTarsiOrders

open Finset Equiv WeightedPermanent
open scoped Nat

variable {q N : ℕ}

/-- `r` is constant on every block of `τ`, i.e. `τ` refines the partition into the fibres of `r`. -/
def Compat {α : Type*} (r : Fin q → α) (τ : SetPartition q) : Prop :=
  ∀ B ∈ τ.parts, ∀ i ∈ B, ∀ j ∈ B, r i = r j

instance {α : Type*} [DecidableEq α] (r : Fin q → α) (τ : SetPartition q) : Decidable (Compat r τ) := by
  unfold Compat; infer_instance

/-- The tuples compatible with `(τ_v)`: in every row `v`, `π_i(v) = π_j(v)` whenever `i` and `j` lie in a common
block of `τ_v`. -/
def CompatTuple (τ : Fin N → SetPartition q) (π : Fin q → Perm (Fin N)) : Prop :=
  ∀ v, Compat (fun i => π i v) (τ v)

instance (τ : Fin N → SetPartition q) (π : Fin q → Perm (Fin N)) : Decidable (CompatTuple τ π) := by
  unfold CompatTuple; infer_instance

/-- The signed number of tuples compatible with `(τ_v)`. -/
noncomputable def compatSum (τ : Fin N → SetPartition q) : ℤ :=
  ∑ π : Fin q → Perm (Fin N), if CompatTuple τ π then ∏ i, sgnW (π i) else 0

/-- `(σ_c)` are the received partitions of a compatible tuple: `B ∈ σ_c` iff some row `v` sends the token `(v, B)`
to the column `c`. -/
def Recv (τ : Fin N → SetPartition q) (π : Fin q → Perm (Fin N)) (σ : Fin N → SetPartition q) : Prop :=
  ∀ c B, B ∈ (σ c).parts ↔ ∃ v, B ∈ (τ v).parts ∧ ∀ i ∈ B, π i v = c

instance (τ : Fin N → SetPartition q) (π : Fin q → Perm (Fin N)) (σ : Fin N → SetPartition q) :
    Decidable (Recv τ π σ) := by
  unfold Recv; infer_instance

variable (O : BlockOrder q)

/-! ## Blocks, words and tokens -/

lemma mem_partBlocks {τ : SetPartition q} {B : Finset (Fin q)} : B ∈ partBlocks O τ ↔ B ∈ τ.parts := by
  simp [partBlocks, O.complete]

lemma partBlocks_nodup (τ : SetPartition q) : (partBlocks O τ).Nodup := O.nodup.filter _

lemma count_partBlocks (τ : SetPartition q) (B : Finset (Fin q)) :
    (partBlocks O τ).count B = if B ∈ τ.parts then 1 else 0 := by
  split_ifs with h
  · exact List.count_eq_one_of_mem (partBlocks_nodup O τ) ((mem_partBlocks O).2 h)
  · exact List.count_eq_zero_of_not_mem fun h' => h ((mem_partBlocks O).1 h')

/-- The number of rows sending a block `B`. -/
def rowCount (τ : Fin N → SetPartition q) (B : Finset (Fin q)) : ℕ := #{v | B ∈ (τ v).parts}

lemma count_flatBlocks (τ : Fin N → SetPartition q) (B : Finset (Fin q)) :
    (flatBlocks O τ).count B = rowCount τ B := by
  rw [flatBlocks, List.count_flatten, List.map_ofFn, List.sum_ofFn, rowCount, card_filter]
  simp only [Function.comp_def, count_partBlocks]

/-! ## Step 4, odd blocks: cancellation -/

/-- **Step 4, odd blocks.** If an odd block is sent by two rows, the signed number of compatible tuples is `0`. -/
lemma compatSum_eq_zero_of_not_nodup (τ : Fin N → SetPartition q) (h : ¬ (oddPart (flatBlocks O τ)).Nodup) :
    compatSum τ = 0 := by
  obtain ⟨B, hBodd, v₁, hv₁, v₂, hv₂, hne⟩ : ∃ B : Finset (Fin q), Odd #B ∧
      ∃ v₁, B ∈ (τ v₁).parts ∧ ∃ v₂, B ∈ (τ v₂).parts ∧ v₁ ≠ v₂ := by
    rw [List.nodup_iff_count_le_one] at h
    obtain ⟨B, hB⟩ := not_forall.1 h
    rw [not_le] at hB
    by_cases hodd : Odd #B
    · rw [oddPart, List.count_filter (by simpa using hodd), count_flatBlocks, rowCount] at hB
      obtain ⟨v₁, hv₁, v₂, hv₂, hne⟩ := Finset.one_lt_card.1 hB
      exact ⟨B, hodd, v₁, (mem_filter.1 hv₁).2, v₂, (mem_filter.1 hv₂).2, hne⟩
    · exfalso
      rw [List.count_eq_zero.2 (fun hm => hodd (by simpa [oddPart] using (List.mem_filter.1 hm).2))] at hB
      omega
  -- the involution: swap the values of rows `v₁` and `v₂` in every `π_i` with `i ∈ B`
  let f : (Fin q → Perm (Fin N)) → (Fin q → Perm (Fin N)) :=
    fun π i => if i ∈ B then π i * swap v₁ v₂ else π i
  have hff : ∀ π, f (f π) = π := by
    intro π; funext i
    simp only [f]
    split_ifs <;> simp [mul_assoc]
  have hcompat : ∀ π, CompatTuple τ π → CompatTuple τ (f π) := by
    intro π hπ v C hC i hi j hj
    simp only [f]
    by_cases hv : v = v₁ ∨ v = v₂
    · have hBv : B ∈ (τ v).parts := by rcases hv with rfl | rfl <;> assumption
      have hij : i ∈ B ↔ j ∈ B := by
        constructor <;> intro hm
        · rw [(τ v).eq_of_mem_parts hBv hC hm hi]; exact hj
        · rw [(τ v).eq_of_mem_parts hBv hC hm hj]; exact hi
      by_cases hiB : i ∈ B
      · have hjB := hij.1 hiB
        rw [ite_eq_left hiB, ite_eq_left hjB, Perm.mul_apply, Perm.mul_apply]
        have hBw : B ∈ (τ (swap v₁ v₂ v)).parts := by
          rcases hv with rfl | rfl
          · rw [swap_apply_left]; exact hv₂
          · rw [swap_apply_right]; exact hv₁
        exact hπ _ B hBw i hiB j hjB
      · rw [ite_eq_right hiB, ite_eq_right (fun h => hiB (hij.2 h))]
        exact hπ v C hC i hi j hj
    · have hfix : swap v₁ v₂ v = v := by
        rw [not_or] at hv
        exact swap_apply_of_ne_of_ne hv.1 hv.2
      have e : ∀ l, (if l ∈ B then π l * swap v₁ v₂ else π l) v = π l v := by
        intro l; split_ifs <;> simp [hfix]
      rw [e, e]
      exact hπ v C hC i hi j hj
  have hsign : ∀ π, ∏ i, sgnW (f π i) = -∏ i, sgnW (π i) := by
    intro π
    have : ∀ i, sgnW (f π i) = sgnW (π i) * if i ∈ B then -1 else 1 := by
      intro i
      simp only [f]
      split_ifs
      · simp [sgnW, Perm.sign_mul, Perm.sign_swap hne]
      · rw [mul_one]
    rw [prod_congr rfl fun i _ => this i, prod_mul_distrib, prod_ite_mem, univ_inter, prod_const,
      hBodd.neg_one_pow]
    ring
  unfold compatSum
  refine sum_involution (fun π _ => f π) ?_ ?_ (fun _ _ => mem_univ _) (fun π _ => hff π)
  · intro π _
    by_cases hπ : CompatTuple τ π
    · rw [ite_eq_left hπ, ite_eq_left (hcompat π hπ), hsign]; ring
    · rw [ite_eq_right hπ, ite_eq_right (fun h => hπ (hff π ▸ hcompat _ h)), add_zero]
  · intro π _ hF heq
    obtain ⟨i, hi⟩ := hBodd.pos.ne'.symm |> fun h => Finset.card_pos.1 hBodd.pos
    have := congrFun heq i
    simp only [f, ite_eq_left hi] at this
    have h1 := congrArg (fun g : Perm (Fin N) => g v₁) this
    simp only [Perm.mul_apply, swap_apply_left] at h1
    exact hne ((π i).injective h1).symm

lemma wordPairing_eq_zero_of_not_nodup {a : List (Finset (Fin q))} (h : ¬ (oddPart a).Nodup)
    (b : List (Finset (Fin q))) : wordPairing O a b = 0 := by
  rw [wordPairing, ite_eq_right (fun h' => h h'.1)]

/-! ## Step 2: the received partitions -/

/-- The received partitions of a compatible tuple exist and are unique. -/
lemma existsUnique_recv {τ : Fin N → SetPartition q} {π : Fin q → Perm (Fin N)} (hπ : CompatTuple τ π) :
    ∃! σ : Fin N → SetPartition q, Recv τ π σ := by
  have key : ∀ (c : Fin N) (i : Fin q), ∃! t, t ∈ univ.filter (fun B : Finset (Fin q) =>
      ∃ v, B ∈ (τ v).parts ∧ ∀ j ∈ B, π j v = c) ∧ i ∈ t := by
    intro c i
    have hm := (τ ((π i).symm c)).part_mem.2 (mem_univ i)
    have hs := (τ ((π i).symm c)).mem_part_self.2 (mem_univ i)
    refine ⟨(τ ((π i).symm c)).part i, ⟨mem_filter.2 ⟨mem_univ _, (π i).symm c, hm, fun j hj => ?_⟩, hs⟩, ?_⟩
    · have e := hπ _ _ hm j hj i hs
      simp only at e
      rw [e]; simp
    · rintro t ⟨ht, hit⟩
      obtain ⟨-, v', ht', hc'⟩ := mem_filter.1 ht
      have : v' = (π i).symm c := by rw [← hc' i hit]; simp
      subst this
      exact ((τ _).part_eq_of_mem ht' hit).symm
  refine ⟨fun c => Finpartition.ofExistsUnique _ (fun _ _ => subset_univ _) (fun i _ => key c i) ?_, ?_, ?_⟩
  · intro h
    obtain ⟨-, v, hv, -⟩ := mem_filter.1 h
    exact (τ v).empty_notMem_parts hv
  · intro c B
    simp
  · intro σ' h'
    funext c
    apply Finpartition.ext
    ext B
    rw [h' c B]
    simp

/-! ## Step 3: the sign -/

lemma shuffleSign_sq (τ : SetPartition q) : shuffleSign O τ * shuffleSign O τ = 1 := by
  rw [shuffleSign, ← pow_add, ← two_mul, pow_mul, neg_one_sq, one_pow]

lemma koszul_sq (a : List (Finset (Fin q))) : koszul O a * koszul O a = 1 := by
  rw [koszul, ← pow_add, ← two_mul, pow_mul, neg_one_sq, one_pow]


section Sign

lemma partWord_nodup (τ : SetPartition q) : (partWord O τ).Nodup := by
  refine List.nodup_flatMap.2 ⟨fun B _ => sort_nodup _ _, ?_⟩
  refine (partBlocks_nodup O τ).imp_of_mem fun {B C} hB hC hne => ?_
  intro i hiB hiC
  rw [mem_partBlocks] at hB hC
  exact hne (τ.eq_of_mem_parts hB hC ((mem_sort _).1 hiB) ((mem_sort _).1 hiC))

lemma mem_partWord (τ : SetPartition q) (i : Fin q) : i ∈ partWord O τ := by
  refine List.mem_flatMap.2 ⟨τ.part i, (mem_partBlocks O).2 (τ.part_mem.2 (mem_univ i)), ?_⟩
  exact (mem_sort _).2 (τ.mem_part_self.2 (mem_univ i))

lemma length_partWord (τ : SetPartition q) : (partWord O τ).length = q := by
  rw [← List.toFinset_card_of_nodup (partWord_nodup O τ)]
  have : (partWord O τ).toFinset = univ := eq_univ_of_forall fun i => List.mem_toFinset.2 (mem_partWord O τ i)
  rw [this, card_univ, Fintype.card_fin]

/-- `ε(τ)` is the sign of the permutation of `Fin q` written as the word of `τ` (the blocks of `τ` in block order,
each in increasing order). -/
theorem exists_sign_eq_shuffleSign (τ : SetPartition q) :
    ∃ e : Perm (Fin q), List.ofFn e = partWord O τ ∧ ((Perm.sign e : ℤˣ) : ℤ) = shuffleSign O τ := by
  obtain ⟨e, he⟩ := exists_perm_ofFn (partWord_nodup O τ) (length_partWord O τ)
  exact ⟨e, he, by rw [sign_eq_neg_one_pow_invCount, he, shuffleSign]⟩

/-- The cells `Fin N × Fin q` in lexicographic order, `(v, i) ↦ q v + i`. -/
def cellEnc : Fin N × Fin q ≃ Fin (N * q) := finProdFinEquiv

lemma cellEnc_val (v : Fin N) (i : Fin q) : ((cellEnc (v, i) : Fin (N * q)) : ℕ) = i + q * v := rfl

lemma cellEnc_lt {v w : Fin N} (h : v < w) (i j : Fin q) : cellEnc (v, i) < cellEnc (w, j) := by
  rw [Fin.lt_def, cellEnc_val, cellEnc_val]
  have h1 : q * ((v : ℕ) + 1) ≤ q * w := Nat.mul_le_mul_left q (Fin.lt_def.1 h)
  have h2 := i.2
  rw [Nat.mul_succ] at h1
  omega

lemma cellEnc_strictMono (v : Fin N) : StrictMono fun i : Fin q => cellEnc (v, i) := by
  intro i j h
  rw [Fin.lt_def, cellEnc_val, cellEnc_val]
  have := Fin.lt_def.1 h
  omega

/-- The segment of a token `(c, B)`: the cells `(c, i)`, `i ∈ B` increasing. -/
def tokenSeg (t : Fin N × Finset (Fin q)) : List (Fin (N * q)) :=
  (t.2.sort (· ≤ ·)).map fun i => cellEnc (t.1, i)

/-- The tokens of `(τ_v)`: the pairs `(v, B)`, `B ∈ τ_v`, by rows and within a row in block order. -/
def tokens (τ : Fin N → SetPartition q) : List (Fin N × Finset (Fin q)) :=
  (List.ofFn fun v => (partBlocks O (τ v)).map (Prod.mk v)).flatten

lemma mem_tokens {τ : Fin N → SetPartition q} {t : Fin N × Finset (Fin q)} :
    t ∈ tokens O τ ↔ t.2 ∈ (τ t.1).parts := by
  obtain ⟨v, B⟩ := t
  simp only [tokens, List.mem_flatten, List.mem_ofFn]
  constructor
  · rintro ⟨l, ⟨w, rfl⟩, hl⟩
    obtain ⟨C, hC, hCe⟩ := List.mem_map.1 hl
    simp only [Prod.mk.injEq] at hCe
    obtain ⟨rfl, rfl⟩ := hCe
    exact (mem_partBlocks O).1 hC
  · intro h
    exact ⟨_, ⟨v, rfl⟩, List.mem_map.2 ⟨B, (mem_partBlocks O).2 h, rfl⟩⟩

lemma tokens_nodup (τ : Fin N → SetPartition q) : (tokens O τ).Nodup := by
  refine List.nodup_flatten.2 ⟨?_, ?_⟩
  · intro l hl
    obtain ⟨v, rfl⟩ := List.mem_ofFn.1 hl
    exact (partBlocks_nodup O (τ v)).map fun _ _ h => (Prod.mk.inj h).2
  · rw [List.pairwise_ofFn]
    intro v w hvw t ht ht'
    obtain ⟨B, -, rfl⟩ := List.mem_map.1 ht
    obtain ⟨B', -, h⟩ := List.mem_map.1 ht'
    exact hvw.ne (Prod.mk.inj h).1.symm

lemma tokens_map_snd (τ : Fin N → SetPartition q) : (tokens O τ).map Prod.snd = flatBlocks O τ := by
  simp [tokens, flatBlocks, List.map_flatten, List.map_ofFn, Function.comp_def]

lemma flatMap_flatten' {α β : Type*} (L : List (List α)) (f : α → List β) :
    L.flatten.flatMap f = (L.map fun l => l.flatMap f).flatten := by
  induction L with
  | nil => rfl
  | cons l L ih => simp [List.flatMap_append, ih]

lemma tokens_flatMap_seg (τ : Fin N → SetPartition q) :
    (tokens O τ).flatMap tokenSeg =
      (List.ofFn fun v => (partWord O (τ v)).map fun i => cellEnc (v, i)).flatten := by
  rw [tokens, flatMap_flatten', List.map_ofFn]
  congr 1
  refine List.ofFn_inj.2 (funext fun v => ?_)
  simp [partWord, tokenSeg, List.map_flatMap, List.flatMap_map]

lemma tokens_invCount (τ : Fin N → SetPartition q) :
    (-1 : ℤ) ^ invCount ((tokens O τ).flatMap tokenSeg) = ∏ v, shuffleSign O (τ v) := by
  rw [tokens_flatMap_seg, invCount_flatten_ofFn, ← prod_pow_eq_pow_sum]
  · refine prod_congr rfl fun v _ => ?_
    rw [invCount_map (cellEnc_strictMono v), shuffleSign]
  · intro v w hvw a ha b hb
    obtain ⟨i, -, rfl⟩ := List.mem_map.1 ha
    obtain ⟨j, -, rfl⟩ := List.mem_map.1 hb
    exact cellEnc_lt hvw i j

lemma tokens_flatMap_seg_nodup (τ : Fin N → SetPartition q) : ((tokens O τ).flatMap tokenSeg).Nodup := by
  rw [tokens_flatMap_seg]
  refine List.nodup_flatten.2 ⟨?_, ?_⟩
  · intro l hl
    obtain ⟨v, rfl⟩ := List.mem_ofFn.1 hl
    exact (partWord_nodup O (τ v)).map (cellEnc_strictMono v).injective
  · rw [List.pairwise_ofFn]
    intro v w hvw a ha hb
    obtain ⟨i, -, rfl⟩ := List.mem_map.1 ha
    obtain ⟨j, -, h⟩ := List.mem_map.1 hb
    exact (cellEnc_lt hvw i j).ne h.symm

lemma tokens_flatMap_seg_length (τ : Fin N → SetPartition q) : ((tokens O τ).flatMap tokenSeg).length = N * q := by
  rw [tokens_flatMap_seg, List.length_flatten, List.map_ofFn, List.sum_ofFn]
  simp [length_partWord]

/-- The column receiving a token. -/
noncomputable def tokenCol (π : Fin q → Perm (Fin N)) (t : Fin N × Finset (Fin q)) : Fin N :=
  if h : t.2.Nonempty then π (t.2.min' h) t.1 else t.1

lemma tokenCol_eq {τ : Fin N → SetPartition q} {π : Fin q → Perm (Fin N)} (hπ : CompatTuple τ π)
    {v : Fin N} {B : Finset (Fin q)} (hB : B ∈ (τ v).parts) {i : Fin q} (hi : i ∈ B) :
    tokenCol π (v, B) = π i v := by
  have hne := (τ v).nonempty_of_mem_parts hB
  rw [tokenCol, dite_eq_left hne]
  exact hπ v B hB _ (min'_mem _ _) i hi

/-- The permutation `Θ(v, i) = (π_i(v), i)` of the cells, with `sgn Θ = ∏_i sgn π_i`. -/
def cellPerm (π : Fin q → Perm (Fin N)) : Perm (Fin (N * q)) :=
  cellEnc.permCongr (Equiv.prodCongrLeft fun i => π i : Perm (Fin N × Fin q))

lemma cellPerm_apply (π : Fin q → Perm (Fin N)) (v : Fin N) (i : Fin q) :
    cellPerm π (cellEnc (v, i)) = cellEnc (π i v, i) := by
  simp [cellPerm, Equiv.permCongr_apply]

lemma sign_cellPerm (π : Fin q → Perm (Fin N)) : ((Perm.sign (cellPerm π) : ℤˣ) : ℤ) = ∏ i, sgnW (π i) := by
  rw [cellPerm, Perm.sign_permCongr, Perm.sign_prodCongrLeft, Units.coe_prod]
  rfl

theorem sign_compat {τ : Fin N → SetPartition q} {π : Fin q → Perm (Fin N)} {σ : Fin N → SetPartition q}
    (hπ : CompatTuple τ π) (hσ : Recv τ π σ) (hodd : (oddPart (flatBlocks O τ)).Nodup) :
    ∏ i, sgnW (π i) = (∏ v, shuffleSign O (τ v)) * (∏ c, shuffleSign O (σ c)) *
      (koszul O (flatBlocks O τ) * koszul O (flatBlocks O σ)) := by
  set R := (tokens O τ).flatMap tokenSeg
  set tok : Fin N × Finset (Fin q) → Fin N × Finset (Fin q) := fun t => (tokenCol π t, t.2)
  -- `Θ` maps the segment of each sent token onto the segment of the received token
  have hmap : R.map (cellPerm π) = ((tokens O τ).map tok).flatMap tokenSeg := by
    rw [List.flatMap_map, List.map_flatMap]
    refine congrArg List.flatten (List.map_congr_left fun t ht => ?_)
    obtain ⟨v, B⟩ := t
    have hB := (mem_tokens O).1 ht
    simp only [tokenSeg, List.map_map, tok]
    refine List.map_congr_left fun i hi => ?_
    simp only [Function.comp_apply, cellPerm_apply, tokenCol_eq hπ hB ((mem_sort _).1 hi)]
  -- the received tokens are a rearrangement of the column tokens
  have hperm : ((tokens O τ).map tok).Perm (tokens O σ) := by
    refine (List.perm_ext_iff_of_nodup ?_ (tokens_nodup O σ)).2 fun t => ?_
    · refine (tokens_nodup O τ).map_on fun t ht t' ht' h => ?_
      obtain ⟨v, B⟩ := t
      obtain ⟨v', B'⟩ := t'
      simp only [tok, Prod.mk.injEq] at h
      obtain ⟨h1, rfl⟩ := h
      have hB := (mem_tokens O).1 ht
      have hB' := (mem_tokens O).1 ht'
      obtain ⟨i, hi⟩ := (τ v).nonempty_of_mem_parts hB
      rw [tokenCol_eq hπ hB hi, tokenCol_eq hπ hB' hi] at h1
      exact Prod.ext ((π i).injective h1) rfl
    · obtain ⟨c, B⟩ := t
      rw [mem_tokens, List.mem_map]
      constructor
      · rintro ⟨⟨v, B'⟩, ht, he⟩
        simp only [tok, Prod.mk.injEq] at he
        obtain ⟨rfl, rfl⟩ := he
        have hB := (mem_tokens O).1 ht
        exact (hσ _ _).2 ⟨v, hB, fun i hi => (tokenCol_eq hπ hB hi).symm⟩
      · intro hB
        obtain ⟨v, hv, hvc⟩ := (hσ c B).1 hB
        obtain ⟨i, hi⟩ := (τ v).nonempty_of_mem_parts hv
        exact ⟨(v, B), (mem_tokens O).2 hv, by simp [tok, tokenCol_eq hπ hv hi, hvc i hi]⟩
  have hkeys : ∀ (ρ : Fin N → SetPartition q) (l : List (Fin N × Finset (Fin q))),
      l.map Prod.snd = flatBlocks O ρ →
        (l.filter fun t => decide (Odd #t.2)).map (fun t => O.idx t.2) = (oddPart (flatBlocks O ρ)).map O.idx := by
    intro ρ l hl
    rw [← hl, oddPart, List.filter_map, List.map_map]
    rfl
  have hk1 := hkeys τ ((tokens O τ).map tok) (by rw [List.map_map]; exact tokens_map_snd O τ)
  have hk2 := hkeys σ (tokens O σ) (tokens_map_snd O σ)
  have hnd : (((tokens O τ).map tok).flatMap tokenSeg).Nodup := by
    rw [← hmap]; exact (tokens_flatMap_seg_nodup O τ).map (cellPerm π).injective
  have hpar := invCount_flatMap_perm_parity tokenSeg (fun t => O.idx t.2) (fun t => decide (Odd #t.2))
    (fun t => by simp [tokenSeg]) hperm hnd (by rw [hk1]; exact hodd.map O.idx_injective)
  rw [hk1, hk2, ← hmap] at hpar
  have hΘ := neg_one_pow_invCount_map (tokens_flatMap_seg_nodup O τ) (tokens_flatMap_seg_length O τ) (cellPerm π)
  rw [sign_cellPerm, tokens_invCount] at hΘ
  have hsq : (∏ v, shuffleSign O (τ v)) * (∏ v, shuffleSign O (τ v)) = 1 := by
    rw [← prod_mul_distrib]; exact prod_eq_one fun v _ => shuffleSign_sq O _
  have hpar' : (-1 : ℤ) ^ invCount (R.map (cellPerm π)) * (∏ c, shuffleSign O (σ c)) =
      koszul O (flatBlocks O τ) * koszul O (flatBlocks O σ) := by
    rw [← tokens_invCount O σ, ← pow_add, koszul, koszul, ← pow_add, neg_one_pow_eq_pow_mod_two, hpar,
      ← neg_one_pow_eq_pow_mod_two]
  calc ∏ i, sgnW (π i) = (∏ i, sgnW (π i)) * ((∏ v, shuffleSign O (τ v)) * (∏ v, shuffleSign O (τ v))) := by
        rw [hsq, mul_one]
    _ = (∏ v, shuffleSign O (τ v)) * (-1 : ℤ) ^ invCount (R.map (cellPerm π)) := by rw [hΘ]; ring
    _ = _ := by
        rw [← hpar']
        have h1 : (∏ c, shuffleSign O (σ c)) * (∏ c, shuffleSign O (σ c)) = 1 := by
          rw [← prod_mul_distrib]; exact prod_eq_one fun v _ => shuffleSign_sq O _
        linear_combination (∏ v, shuffleSign O (τ v)) * (-1 : ℤ) ^ invCount (R.map (cellPerm π)) * h1.symm

end Sign

/-- Rows sending the block `B`. -/
abbrev SendRows (τ : Fin N → SetPartition q) (B : Finset (Fin q)) := {v : Fin N // B ∈ (τ v).parts}

lemma bij_symm_congr {τ σ : Fin N → SetPartition q} (β : ∀ B, SendRows τ B ≃ SendRows σ B)
    {B B' : Finset (Fin q)} (h : B = B') (c : Fin N) (h1 : B' ∈ (σ c).parts) (h2 : B ∈ (σ c).parts) :
    ((β B').symm ⟨c, h1⟩).1 = ((β B).symm ⟨c, h2⟩).1 := by
  subst h; rfl

lemma bij_congr {τ σ : Fin N → SetPartition q} (β : ∀ B, SendRows τ B ≃ SendRows σ B)
    {B B' : Finset (Fin q)} (h : B = B') (v : Fin N) (h1 : B ∈ (τ v).parts) (h2 : B' ∈ (τ v).parts) :
    (β B ⟨v, h1⟩).1 = (β B' ⟨v, h2⟩).1 := by
  subst h; rfl

/-- The tuple defined by a family of bijections between sending rows and receiving columns. -/
def tupleOfBij {τ σ : Fin N → SetPartition q} (β : ∀ B, SendRows τ B ≃ SendRows σ B) (i : Fin q) :
    Perm (Fin N) where
  toFun v := (β ((τ v).part i) ⟨v, (τ v).part_mem.2 (mem_univ i)⟩).1
  invFun c := ((β ((σ c).part i)).symm ⟨c, (σ c).part_mem.2 (mem_univ i)⟩).1
  left_inv v := by
    simp only
    set B := (τ v).part i
    have hB : B ∈ (τ v).parts := (τ v).part_mem.2 (mem_univ i)
    set c := (β B ⟨v, hB⟩).1
    have hc : B ∈ (σ c).parts := (β B ⟨v, hB⟩).2
    have he : (σ c).part i = B := (σ c).part_eq_of_mem hc ((τ v).mem_part_self.2 (mem_univ i))
    rw [bij_symm_congr β he.symm c _ hc]
    simp [c]
  right_inv c := by
    simp only
    set B := (σ c).part i
    have hB : B ∈ (σ c).parts := (σ c).part_mem.2 (mem_univ i)
    set v := ((β B).symm ⟨c, hB⟩).1
    have hv : B ∈ (τ v).parts := ((β B).symm ⟨c, hB⟩).2
    have he : (τ v).part i = B := (τ v).part_eq_of_mem hv ((σ c).mem_part_self.2 (mem_univ i))
    rw [bij_congr β he v _ hv]
    simp [v]

lemma tupleOfBij_apply {τ σ : Fin N → SetPartition q} (β : ∀ B, SendRows τ B ≃ SendRows σ B) {B : Finset (Fin q)}
    {v : Fin N} (hB : B ∈ (τ v).parts) {i : Fin q} (hi : i ∈ B) : tupleOfBij β i v = (β B ⟨v, hB⟩).1 :=
  bij_congr β ((τ v).part_eq_of_mem hB hi) v _ hB

/-- The bijections defined by a compatible tuple with received partitions `(σ_c)`. -/
def bijOfTuple {τ σ : Fin N → SetPartition q} (π : Fin q → Perm (Fin N)) (hπ : CompatTuple τ π)
    (hσ : Recv τ π σ) (B : Finset (Fin q)) : SendRows τ B ≃ SendRows σ B where
  toFun v := ⟨π (B.min' ((τ v.1).nonempty_of_mem_parts v.2)) v.1,
    (hσ _ B).2 ⟨v.1, v.2, fun i hi => hπ v.1 B v.2 i hi _ (min'_mem _ _)⟩⟩
  invFun c := ⟨(π (B.min' ((σ c.1).nonempty_of_mem_parts c.2))).symm c.1, by
    obtain ⟨v, hv, hvc⟩ := (hσ c.1 B).1 c.2
    have : (π (B.min' ((σ c.1).nonempty_of_mem_parts c.2))).symm c.1 = v := by
      rw [Equiv.symm_apply_eq]; exact (hvc _ (min'_mem _ _)).symm
    rw [this]; exact hv⟩
  left_inv v := by ext; simp
  right_inv c := by ext; simp

/-- **Steps 2 and 4, even blocks.** The compatible tuples with received partitions `(σ_c)` correspond to the
families of bijections from the rows sending `B` to the columns receiving `B`, one for every block `B`. -/
def recvEquiv (τ σ : Fin N → SetPartition q) :
    {π : Fin q → Perm (Fin N) // CompatTuple τ π ∧ Recv τ π σ} ≃ ∀ B, SendRows τ B ≃ SendRows σ B where
  toFun π := bijOfTuple π.1 π.2.1 π.2.2
  invFun β := ⟨tupleOfBij β, by
    constructor
    · intro v C hC i hi j hj
      simp only
      rw [tupleOfBij_apply β hC hi, tupleOfBij_apply β hC hj]
    · intro c B
      constructor
      · intro hB
        refine ⟨((β B).symm ⟨c, hB⟩).1, ((β B).symm ⟨c, hB⟩).2, fun i hi => ?_⟩
        rw [tupleOfBij_apply β ((β B).symm ⟨c, hB⟩).2 hi]
        simp
      · rintro ⟨v, hv, hvc⟩
        obtain ⟨i, hi⟩ := (τ v).nonempty_of_mem_parts hv
        have := hvc i hi
        rw [tupleOfBij_apply β hv hi] at this
        exact this ▸ (β B ⟨v, hv⟩).2⟩
  left_inv π := by
    obtain ⟨π, hπ, hσ⟩ := π
    ext i v
    simp only
    have hB := (τ v).part_mem.2 (mem_univ i)
    rw [tupleOfBij_apply _ hB ((τ v).mem_part_self.2 (mem_univ i))]
    simp only [bijOfTuple, Equiv.coe_fn_mk]
    have e := hπ v _ hB _ (min'_mem _ ((τ v).nonempty_of_mem_parts hB)) i
      ((τ v).mem_part_self.2 (mem_univ i))
    simp only at e
    rw [e]
  right_inv β := by
    funext B
    ext ⟨v, hv⟩
    simp only [bijOfTuple, Equiv.coe_fn_mk]
    rw [tupleOfBij_apply β hv (min'_mem _ _)]

theorem card_recv (τ σ : Fin N → SetPartition q) :
    #{π : Fin q → Perm (Fin N) | CompatTuple τ π ∧ Recv τ π σ} =
      ∏ B : Finset (Fin q), if rowCount τ B = rowCount σ B then (rowCount τ B)! else 0 := by
  rw [← Fintype.card_subtype, Fintype.card_congr (recvEquiv τ σ), Fintype.card_pi]
  refine prod_congr rfl fun B _ => ?_
  have h1 : Fintype.card (SendRows τ B) = rowCount τ B := by rw [Fintype.card_subtype]; rfl
  have h2 : Fintype.card (SendRows σ B) = rowCount σ B := by rw [Fintype.card_subtype]; rfl
  split_ifs with h
  · rw [Fintype.card_equiv (Fintype.equivOfCardEq (h1.trans (h.trans h2.symm))), h1]
  · rw [Fintype.card_eq_zero_iff]
    exact ⟨fun e => h (h1.symm.trans ((Fintype.card_congr e).trans h2))⟩

lemma count_oddPart (a : List (Finset (Fin q))) (B : Finset (Fin q)) :
    (oddPart a).count B = if Odd #B then a.count B else 0 := by
  induction a with
  | nil => simp [oddPart]
  | cons b a ih =>
    simp only [oddPart] at ih ⊢
    by_cases hb : Odd #b
    · rw [List.filter_cons_of_pos (by simpa using hb), List.count_cons, ih, List.count_cons]
      split_ifs with h1 h2 <;> simp_all [← Nat.not_even_iff_odd]
    · rw [List.filter_cons_of_neg (by simpa using hb), ih, List.count_cons]
      split_ifs with h1 h2 <;> simp_all [← Nat.not_even_iff_odd]

lemma evenCnt_apply (a : List (Finset (Fin q))) (B : Finset (Fin q)) :
    evenCnt a B = if Odd #B then 0 else a.count B := by
  induction a with
  | nil => simp [evenCnt]
  | cons b a ih =>
    simp only [evenCnt] at ih ⊢
    by_cases hb : Odd #b
    · rw [List.filter_cons_of_neg (by simpa using hb), ih, List.count_cons]
      split_ifs with h1 h2 <;> simp_all [← Nat.not_even_iff_odd]
    · rw [List.filter_cons_of_pos (by simpa using hb), List.map_cons, List.sum_cons, Finsupp.add_apply, ih,
        List.count_cons, Finsupp.single_apply]
      split_ifs with h1 h2 h3 <;> simp_all [← Nat.not_even_iff_odd]
      omega

lemma factWeight_evenCnt (a : List (Finset (Fin q))) :
    factWeight (evenCnt a) = ∏ B : Finset (Fin q), if Odd #B then 1 else ((a.count B)! : ℤ) := by
  rw [factWeight, Finsupp.prod_fintype _ _ (fun _ => by simp)]
  refine prod_congr rfl fun B _ => ?_
  rw [evenCnt_apply]
  split_ifs <;> simp

/-- The pairing of the word products in terms of the numbers of rows sending each block. -/
lemma wordPairing_eq (τ σ : Fin N → SetPartition q) (hodd : (oddPart (flatBlocks O τ)).Nodup) :
    wordPairing O (flatBlocks O τ) (flatBlocks O σ) = koszul O (flatBlocks O τ) * koszul O (flatBlocks O σ) *
      ∏ B : Finset (Fin q), if rowCount τ B = rowCount σ B then ((rowCount τ B)! : ℤ) else 0 := by
  have hca := count_flatBlocks O τ
  have hcb := count_flatBlocks O σ
  set a := flatBlocks O τ
  set b := flatBlocks O σ
  have hle : ∀ {l : List (Finset (Fin q))}, (oddPart l).Nodup → ∀ B, Odd #B → l.count B ≤ 1 := by
    intro l hl B hB
    have := List.nodup_iff_count_le_one.1 hl B
    rwa [count_oddPart, ite_eq_left hB] at this
  unfold wordPairing
  by_cases hE : ∀ B, a.count B = b.count B
  · have hbn : (oddPart b).Nodup := by
      refine List.nodup_iff_count_le_one.2 fun B => ?_
      rw [count_oddPart]
      split_ifs with hB
      · rw [← hE]; exact hle hodd B hB
      · omega
    have hT : (oddPart a).toFinset = (oddPart b).toFinset := by
      ext B
      simp only [List.mem_toFinset, ← List.count_pos_iff, count_oddPart, hE]
    have hev : evenCnt a = evenCnt b := by
      ext B; rw [evenCnt_apply, evenCnt_apply, hE]
    rw [ite_eq_left ⟨hodd, hbn, hT, hev⟩, factWeight_evenCnt]
    congr 1
    refine prod_congr rfl fun B _ => ?_
    rw [ite_eq_left (show rowCount τ B = rowCount σ B by rw [← hca, ← hcb, hE]), ← hca]
    split_ifs with hB
    · have := hle hodd B hB
      interval_cases h : a.count B <;> simp
    · rfl
  · obtain ⟨B, hB⟩ := not_forall.1 hE
    rw [prod_eq_zero (mem_univ B) (ite_eq_right (by rwa [← hca, ← hcb])), mul_zero, ite_eq_right]
    rintro ⟨-, hbn, hT, hev⟩
    apply hB
    by_cases hBo : Odd #B
    · have h1 := hle hodd B hBo
      have h2 := hle hbn B hBo
      have h3 : 0 < a.count B ↔ 0 < b.count B := by
        have := congrArg (B ∈ ·) hT
        simp only [List.mem_toFinset, ← List.count_pos_iff, count_oddPart, ite_eq_left hBo, eq_iff_iff] at this
        exact this
      omega
    · have := congrArg (· B) hev
      simp only [evenCnt_apply, ite_eq_right hBo] at this
      exact this

/-! ## Steps 2 to 4 -/

/-- **Steps 2 to 4.** For a tuple of row partitions `(τ_v)`,
`∏_v ε(τ_v) Σ_{π compatible} ∏_i sgn π_i = Σ_{(σ_c)} ∏_c ε(σ_c) w(τ, σ)`, where `w(τ, σ)` is the pairing of the
word products `z^{τ_1} ⋯ z^{τ_N}` and `z^{σ_1} ⋯ z^{σ_N}` (`wordPairing`). -/
theorem tokens_sum (τ : Fin N → SetPartition q) :
    (∏ v, shuffleSign O (τ v)) * compatSum τ =
      ∑ σ : Fin N → SetPartition q, (∏ c, shuffleSign O (σ c)) * wordPairing O (flatBlocks O τ) (flatBlocks O σ) := by
  by_cases hodd : (oddPart (flatBlocks O τ)).Nodup
  · -- group the compatible tuples by their received partitions
    have hfib : compatSum τ = ∑ σ : Fin N → SetPartition q,
        ∑ π : Fin q → Perm (Fin N), if CompatTuple τ π ∧ Recv τ π σ then ∏ i, sgnW (π i) else 0 := by
      rw [compatSum, sum_comm]
      refine sum_congr rfl fun π _ => ?_
      by_cases hπ : CompatTuple τ π
      · obtain ⟨σ₀, h₀, huniq⟩ := existsUnique_recv hπ
        rw [ite_eq_left hπ, sum_eq_single σ₀]
        · rw [ite_eq_left ⟨hπ, h₀⟩]
        · intro σ _ hσ
          rw [ite_eq_right (fun h => hσ (huniq σ h.2))]
        · intro h; exact absurd (mem_univ _) h
      · rw [ite_eq_right hπ]
        exact (sum_eq_zero fun σ _ => ite_eq_right fun h => hπ h.1).symm
    rw [hfib, mul_sum]
    refine sum_congr rfl fun σ _ => ?_
    have hterm : ∀ π : Fin q → Perm (Fin N), (if CompatTuple τ π ∧ Recv τ π σ then ∏ i, sgnW (π i) else 0) =
        (if CompatTuple τ π ∧ Recv τ π σ then (1 : ℤ) else 0) * ((∏ v, shuffleSign O (τ v)) *
          (∏ c, shuffleSign O (σ c)) * (koszul O (flatBlocks O τ) * koszul O (flatBlocks O σ))) := by
      intro π
      split_ifs with h
      · rw [one_mul, sign_compat O h.1 h.2 hodd]
      · rw [zero_mul]
    simp only [hterm]
    rw [← sum_mul, sum_boole, card_recv, wordPairing_eq O τ σ hodd]
    push_cast
    have h1 := shuffleSign_sq O
    have hτ : (∏ v, shuffleSign O (τ v)) * (∏ v, shuffleSign O (τ v)) = 1 := by
      rw [← prod_mul_distrib]; exact prod_eq_one fun v _ => h1 _
    calc (∏ v, shuffleSign O (τ v)) * ((∏ B : Finset (Fin q),
            if rowCount τ B = rowCount σ B then ((rowCount τ B)! : ℤ) else 0) *
          ((∏ v, shuffleSign O (τ v)) * (∏ c, shuffleSign O (σ c)) *
            (koszul O (flatBlocks O τ) * koszul O (flatBlocks O σ))))
        = ((∏ v, shuffleSign O (τ v)) * (∏ v, shuffleSign O (τ v))) * ((∏ c, shuffleSign O (σ c)) *
            (koszul O (flatBlocks O τ) * koszul O (flatBlocks O σ) * ∏ B : Finset (Fin q),
              if rowCount τ B = rowCount σ B then ((rowCount τ B)! : ℤ) else 0)) := by ring
      _ = _ := by rw [hτ, one_mul]
  · rw [compatSum_eq_zero_of_not_nodup O τ hodd, mul_zero]
    exact (sum_eq_zero fun σ _ => by rw [wordPairing_eq_zero_of_not_nodup O hodd, mul_zero]).symm

end AlonTarsiOrders
