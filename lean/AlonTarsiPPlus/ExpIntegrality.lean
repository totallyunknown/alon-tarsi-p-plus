/-
Copyright (c) 2026 Nils Juenemann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Nils Juenemann
-/
import AlonTarsiOrders.Pairing

/-!
# Integrality of pairings of exponentials (Part I, Lemma 2.4)

The setting is the super algebra `Super q` of the library `AlonTarsiOrders` (the variables `z_B`, `B ⊆ Fin q`:
commuting for even `|B|`, anticommuting for odd `|B|`) with its pairing `pairing O` for a total order `O` of the
blocks. A monomial is written as a word, a list of blocks, and `wordProd a` is the product of its variables.

A polynomial `F` with integer coefficients whose monomials all contain an even number of odd variables, without
constant term and without a monomial that is a single even variable, is a finite sum `Σ_i c_i z^{w_i}` of admissible
words `w_i` (`Admissible`: an even number of odd variables and at least two variables). **Part I, Lemma 2.4** states
that `⟨e^{tF}, e^{uG}⟩ = Σ_{a,b} t^a u^b ⟨F^a, G^b⟩/(a! b!)` has integer coefficients, that is,
`a! b!` divides `⟨F^a, G^b⟩` for all `a, b` (`pairing_pow_dvd`).

## Proof

The monomials of `F` commute (`commute_wordProd`), so the multinomial theorem expands `F^a` over the multiplicity
vectors `k` with `Σ_i k_i = a`, with the multinomial coefficients `a!/∏_i k_i!`; a product of powers of words is again
a word with known counts (`noncommProd_wordProd`). The pairing of two words is `0` unless the odd variables do not
repeat, and otherwise `±∏_B ν_B!`, where `ν` is the common exponent of the even variables. If no odd variable
repeats, a word `w_i` with `k_i ≥ 2` has only even variables, at least two of them, and the multinomial divisibility
gives `(∏_i k_i!)^2 ∣ ∏_B ν_B!` (`prod_factorial_sq_dvd`). With the same bound on the right side,
`(∏_i k_i!) (∏_j l_j!)` divides the pairing (`wordPairing_dvd`), which is the claim.
-/

namespace AlonTarsiPPlus

open Finset AlonTarsiOrders
open scoped Nat

variable {q : ℕ}

/-! ### Products of variables -/

lemma wordProd_cons (b : Finset (Fin q)) (a : List (Finset (Fin q))) :
    wordProd (b :: a) = var b * wordProd a := by
  simp [wordProd]

lemma wordProd_append (a b : List (Finset (Fin q))) : wordProd (a ++ b) = wordProd a * wordProd b := by
  simp [wordProd, List.prod_append]

lemma wordProd_pow (a : List (Finset (Fin q))) (n : ℕ) :
    wordProd a ^ n = wordProd (List.replicate n a).flatten := by
  induction n with
  | zero => simp [wordProd]
  | succ n ih => rw [pow_succ', ih, List.replicate_succ, List.flatten_cons, wordProd_append]

lemma oddVar_mul_oddVar (B C : Finset (Fin q)) : oddVar B * oddVar C = -(oddVar C * oddVar B) :=
  eq_neg_of_add_eq_zero_left (ExteriorAlgebra.ι_add_mul_swap _ _)

lemma evenVar_commute (B : Finset (Fin q)) (x : Super q) : Commute (evenVar B) x :=
  Algebra.commute_algebraMap_left _ _

/-- An odd variable moves past a product of variables with the sign of the number of its odd variables. -/
lemma oddVar_mul_wordProd (B : Finset (Fin q)) (a : List (Finset (Fin q))) :
    oddVar B * wordProd a = ((-1 : ℤ) ^ (oddPart a).length) • (wordProd a * oddVar B) := by
  induction a with
  | nil => simp [wordProd, oddPart]
  | cons b a ih =>
    rw [wordProd_cons, var]
    by_cases hb : Odd #b
    · have ho : (oddPart (b :: a)).length = (oddPart a).length + 1 := by
        simp [oddPart, hb]
      rw [ite_eq_left hb, ← mul_assoc, oddVar_mul_oddVar, neg_mul, mul_assoc, ih, mul_smul_comm, ho, pow_succ,
        mul_comm, mul_smul, neg_one_smul, mul_assoc]
    · have ho : (oddPart (b :: a)).length = (oddPart a).length := by
        simp [oddPart, hb]
      rw [ite_eq_right hb, ← mul_assoc, ← (evenVar_commute b (oddVar B)).eq, mul_assoc, ih, mul_smul_comm, ho,
        mul_assoc]

/-- A word with an even number of odd variables commutes with every variable. -/
lemma commute_var_wordProd {a : List (Finset (Fin q))} (ha : Even (oddPart a).length) (B : Finset (Fin q)) :
    Commute (var B) (wordProd a) := by
  unfold var
  split_ifs
  · change oddVar B * wordProd a = wordProd a * oddVar B
    rw [oddVar_mul_wordProd, ha.neg_one_pow, one_smul]
  · exact evenVar_commute B _

/-- A word with an even number of odd variables commutes with every word. -/
lemma commute_wordProd {a : List (Finset (Fin q))} (ha : Even (oddPart a).length) (b : List (Finset (Fin q))) :
    Commute (wordProd b) (wordProd a) := by
  induction b with
  | nil => simp [wordProd]
  | cons c b ih => rw [wordProd_cons]; exact (commute_var_wordProd ha c).mul_left ih

/-- A product of powers of scaled words (in the order of a finset) is a scaled word, with the counts of the blocks
adding up. -/
lemma noncommProd_wordProd {ι : Type*} [DecidableEq ι] (c : ι → ℤ) (w : ι → List (Finset (Fin q)))
    (k : ι → ℕ) (s : Finset ι) :
    ∀ h, ∃ L : List (Finset (Fin q)), s.noncommProd (fun i => (c i • wordProd (w i)) ^ k i) h =
      (∏ i ∈ s, c i ^ k i) • wordProd L ∧ ∀ B, L.count B = ∑ i ∈ s, k i * (w i).count B := by
  induction s using Finset.induction_on with
  | empty => exact fun _ => ⟨[], by rw [noncommProd_empty]; simp [wordProd], by simp⟩
  | insert a s ha ih =>
    intro h
    obtain ⟨L, hL, hc⟩ := ih (h.mono (by rw [Finset.coe_insert]; exact Set.subset_insert _ _))
    refine ⟨(List.replicate (k a) (w a)).flatten ++ L, ?_, fun B => ?_⟩
    · rw [noncommProd_insert_of_notMem _ _ _ _ ha, hL, smul_pow, wordProd_pow, prod_insert ha, wordProd_append,
        smul_mul_smul_comm]
    · rw [List.count_append, List.count_flatten, List.map_replicate, List.sum_replicate, hc, sum_insert ha,
        smul_eq_mul]

/-! ### The divisibility for a single pair of words -/

/-- A word is *admissible* if it contains an even number of odd variables and at least two variables. As a monomial
it is then neither constant nor a single even variable (a single odd variable has an odd number of odd variables). -/
def Admissible (a : List (Finset (Fin q))) : Prop := Even (oddPart a).length ∧ 2 ≤ a.length

/-- `(k!)^c ∣ (k c)!`. -/
lemma pow_factorial_dvd_factorial_mul (k c : ℕ) : (k !) ^ c ∣ (k * c)! := by
  induction c with
  | zero => simp
  | succ c ih =>
    rw [pow_succ, Nat.mul_succ]
    exact (Nat.mul_dvd_mul_right ih _).trans (Nat.factorial_mul_factorial_dvd_factorial_add _ _)

lemma sum_count_eq_length (a : List (Finset (Fin q))) : ∑ B : Finset (Fin q), a.count B = a.length := by
  have := Multiset.sum_count_eq_card (s := univ) (m := (a : Multiset (Finset (Fin q)))) (fun _ _ => mem_univ _)
  simpa using this

/-- The central divisibility: if `L` has the counts of the words `w_i` with multiplicities `k_i` and no odd variable
of `L` repeats, then `(∏_i k_i!)^2` divides `∏_{B even} (count of B in L)!`. -/
lemma prod_factorial_sq_dvd {ι : Type*} (s : Finset ι) (w : ι → List (Finset (Fin q)))
    (hw : ∀ i ∈ s, Admissible (w i)) (k : ι → ℕ) (L : List (Finset (Fin q)))
    (hL : ∀ B, L.count B = ∑ i ∈ s, k i * (w i).count B) (hnd : (oddPart L).Nodup) :
    (∏ i ∈ s, (k i)!) ^ 2 ∣ ∏ B ∈ univ.filter (fun B : Finset (Fin q) => ¬ Odd #B), (L.count B)! := by
  classical
  set E := univ.filter (fun B : Finset (Fin q) => ¬ Odd #B)
  -- each even block
  have h1 : ∀ B, ∏ i ∈ s, (k i)! ^ (w i).count B ∣ (L.count B)! := by
    intro B
    rw [hL]
    exact (prod_dvd_prod_of_dvd _ _ fun i _ => pow_factorial_dvd_factorial_mul (k i) _).trans
      (Nat.prod_factorial_dvd_factorial_sum s _)
  have h2 : ∏ i ∈ s, (k i)! ^ (∑ B ∈ E, (w i).count B) ∣ ∏ B ∈ E, (L.count B)! := by
    have : ∏ i ∈ s, (k i)! ^ (∑ B ∈ E, (w i).count B) = ∏ B ∈ E, ∏ i ∈ s, (k i)! ^ (w i).count B := by
      rw [prod_comm]
      exact prod_congr rfl fun i _ => (prod_pow_eq_pow_sum _ _ _).symm
    rw [this]
    exact prod_dvd_prod_of_dvd _ _ fun B _ => h1 B
  refine dvd_trans ?_ h2
  rw [← prod_pow]
  refine prod_dvd_prod_of_dvd _ _ fun i hi => ?_
  rcases Nat.lt_or_ge (k i) 2 with hk | hk
  · rw [show (k i)! = 1 by interval_cases (k i) <;> rfl]
    simp
  · -- the word `w i` has no odd variable
    have hodd : ∀ B, Odd #B → (w i).count B = 0 := by
      intro B hB
      have hle : (oddPart L).count B ≤ 1 := List.nodup_iff_count_le_one.1 hnd B
      rw [count_oddPart, ite_eq_left hB, hL] at hle
      have : k i * (w i).count B ≤ ∑ j ∈ s, k j * (w j).count B :=
        single_le_sum (f := fun j => k j * (w j).count B) (fun _ _ => Nat.zero_le _) hi
      by_contra hne
      have : 2 ≤ k i * (w i).count B := le_trans hk (Nat.le_mul_of_pos_right _ (Nat.pos_of_ne_zero hne))
      omega
    have hlen : ∑ B ∈ E, (w i).count B = (w i).length := by
      rw [← sum_count_eq_length, sum_filter]
      exact sum_congr rfl fun B _ => by by_cases h : Odd #B <;> simp [h, hodd]
    rw [hlen]
    exact pow_dvd_pow _ (hw i hi).2

/-- **The divisibility for a pair of words.** If `L` and `L'` are products of admissible words with multiplicities
`k` and `l`, then `(∏_i k_i!) (∏_j l_j!)` divides their pairing. -/
lemma wordPairing_dvd (O : BlockOrder q) {ι κ : Type*} (s : Finset ι) (t : Finset κ)
    (w : ι → List (Finset (Fin q))) (v : κ → List (Finset (Fin q)))
    (hw : ∀ i ∈ s, Admissible (w i)) (hv : ∀ j ∈ t, Admissible (v j)) (k : ι → ℕ) (l : κ → ℕ)
    (L L' : List (Finset (Fin q))) (hL : ∀ B, L.count B = ∑ i ∈ s, k i * (w i).count B)
    (hL' : ∀ B, L'.count B = ∑ j ∈ t, l j * (v j).count B) :
    ((∏ i ∈ s, (k i)! : ℕ) * (∏ j ∈ t, (l j)! : ℕ) : ℤ) ∣ wordPairing O L L' := by
  classical
  unfold wordPairing
  split_ifs with h
  · obtain ⟨hn, hn', -, he⟩ := h
    have hfw : ∀ a : List (Finset (Fin q)),
        factWeight (evenCnt a) = ((∏ B ∈ univ.filter (fun B : Finset (Fin q) => ¬ Odd #B), (a.count B)! : ℕ) : ℤ) := by
      intro a
      rw [factWeight_evenCnt, Nat.cast_prod, prod_filter]
      exact prod_congr rfl fun B _ => by split_ifs <;> simp
    have h1 := prod_factorial_sq_dvd s w hw k L hL hn
    have h2 := prod_factorial_sq_dvd t v hv l L' hL' hn'
    have hX : (∏ B ∈ univ.filter (fun B : Finset (Fin q) => ¬ Odd #B), (L.count B)!) =
        ∏ B ∈ univ.filter (fun B : Finset (Fin q) => ¬ Odd #B), (L'.count B)! := by
      have := (hfw L).symm.trans ((congrArg factWeight he).trans (hfw L'))
      exact_mod_cast this
    rw [hfw L]
    refine Dvd.dvd.mul_left ?_ _
    rw [← Nat.cast_mul, Int.natCast_dvd_natCast, ← Nat.pow_dvd_pow_iff two_ne_zero, mul_pow]
    have h3 := mul_dvd_mul h1 h2
    rw [← hX, ← sq] at h3
    exact h3
  · exact dvd_zero _

/-! ### Part I, Lemma 2.4 -/

/-- **Part I, Lemma 2.4.** Let `F = Σ_{i ∈ s} c_i z^{w_i}` and `G = Σ_{j ∈ t} d_j z^{v_j}` be polynomials with integer
coefficients in the variables `z_B`, all of whose monomials are admissible: they contain an even number of odd
variables, and none is constant or a single even variable. Then `a! b!` divides `⟨F^a, G^b⟩` for all `a, b ≥ 0`, that
is, `⟨e^{tF}, e^{uG}⟩ = Σ_{a,b} t^a u^b ⟨F^a, G^b⟩/(a! b!)` lies in `ℤ[[t, u]]`. -/
theorem pairing_pow_dvd (O : BlockOrder q) {ι κ : Type*} [DecidableEq ι] [DecidableEq κ] (s : Finset ι)
    (t : Finset κ) (c : ι → ℤ) (w : ι → List (Finset (Fin q))) (d : κ → ℤ) (v : κ → List (Finset (Fin q)))
    (hw : ∀ i ∈ s, Admissible (w i)) (hv : ∀ j ∈ t, Admissible (v j)) (a b : ℕ) :
    ((a ! * b ! : ℕ) : ℤ) ∣
      pairing O ((∑ i ∈ s, c i • wordProd (w i)) ^ a) ((∑ j ∈ t, d j • wordProd (v j)) ^ b) := by
  classical
  -- the monomials commute
  have hcomm : ∀ (x y : List (Finset (Fin q))) (α β : ℤ), Even (oddPart y).length →
      Commute (α • wordProd x) (β • wordProd y) := fun x y α β hy =>
    ((commute_wordProd hy x).smul_left α).smul_right β
  have hcs : (s : Set ι).Pairwise (Function.onFun Commute fun i => c i • wordProd (w i)) :=
    fun i _ j hj _ => hcomm _ _ _ _ (hw j hj).1
  have hct : (t : Set κ).Pairwise (Function.onFun Commute fun j => d j • wordProd (v j)) :=
    fun i _ j hj _ => hcomm _ _ _ _ (hv j hj).1
  rw [sum_pow_eq_sum_piAntidiag_of_commute _ _ hcs, sum_pow_eq_sum_piAntidiag_of_commute _ _ hct]
  -- each term of the multinomial expansion is a scaled word
  choose L hL hLc using fun k => noncommProd_wordProd c w k s
  choose L' hL' hLc' using fun l => noncommProd_wordProd d v l t
  have e1 : ∀ k : ι → ℕ, ((Nat.multinomial s k : ℕ) : Super q) *
      s.noncommProd (fun i => (c i • wordProd (w i)) ^ k i) (hcs.mono' fun _ _ h => h.pow_pow _ _) =
      ((Nat.multinomial s k : ℤ) * ∏ i ∈ s, c i ^ k i) • wordProd (L k (hcs.mono' fun _ _ h => h.pow_pow _ _)) :=
    fun k => by rw [hL k, ← nsmul_eq_mul, ← natCast_zsmul, smul_smul]
  have e2 : ∀ l : κ → ℕ, ((Nat.multinomial t l : ℕ) : Super q) *
      t.noncommProd (fun j => (d j • wordProd (v j)) ^ l j) (hct.mono' fun _ _ h => h.pow_pow _ _) =
      ((Nat.multinomial t l : ℤ) * ∏ j ∈ t, d j ^ l j) • wordProd (L' l (hct.mono' fun _ _ h => h.pow_pow _ _)) :=
    fun l => by rw [hL' l, ← nsmul_eq_mul, ← natCast_zsmul, smul_smul]
  rw [sum_congr rfl fun k _ => e1 k, sum_congr rfl fun l _ => e2 l, pairing_sum_smul]
  refine dvd_sum fun k hk => dvd_sum fun l hl => ?_
  rw [pairing_wordProd]
  have hmk := Nat.multinomial_spec s k
  have hml := Nat.multinomial_spec t l
  rw [(mem_piAntidiag.1 hk).1] at hmk
  rw [(mem_piAntidiag.1 hl).1] at hml
  obtain ⟨e, he⟩ := wordPairing_dvd O s t w v hw hv k l _ _ (hLc k _) (hLc' l _)
  rw [he, ← hmk, ← hml]
  push_cast
  exact ⟨(∏ i ∈ s, c i ^ k i) * (∏ j ∈ t, d j ^ l j) * e, by ring⟩

end AlonTarsiPPlus
