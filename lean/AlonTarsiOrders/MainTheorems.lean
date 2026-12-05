/-
Copyright (c) 2026 Nils Juenemann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Nils Juenemann
-/
import AlonTarsiOrders.FullLayerReduction
import AlonTarsiOrders.PairingCongruence
import AlonTarsiOrders.LadderReduction
import AlonTarsiOrders.SecondDigit

/-!
# The main theorems: Corollary 7.3, Theorem 1.1, Corollary 1.2 and Theorem 7.15

This file assembles the main results of the paper "The Alon-Tarsi conjecture at orders 26, 94 and 118" from the
lemmas proved in the other files of the library. Throughout, `D_n = signedLatinCount n` is the signed count of the
Latin squares of order `n` (equal to the Alon-Tarsi number `L_n^re - L_n^ro`, `alonTarsiNumber n`), and
`U_n = unipotentSignedCount n` is the signed count of the unipotent Latin squares with first row in order.

## Unconditional statements

* `fullLayer_corollary` (**Corollary 7.3**): for a prime `p`, odd `m` with `3 ≤ m < p`, `n = p + m` and
  `A = A_{m-1}(n, 1)`: `p ∣ A`, and with `A = p B`, `U_n = p V`, `D_n = p ^ 3 W` one has, modulo `p`,
  `m ^ 2 (m - 1)! V ≡ B` and `m W ≡ (m - 1)! B`. The quotient form is `fullLayer_corollary_zmod`.
* `fullLayer_corollary_exact`: if moreover `p ^ 2 ∤ A`, then `p ^ 3` divides `D_n` exactly, so `D_n ≠ 0` and the
  Alon-Tarsi number of order `n` is nonzero.

## Statements depending on Theorem 5.5

The closed form of the ladder value `g_n(-2)` (Theorem 5.5 of the paper) is the proposition `TheoremFiveSix`:
`g_n(-2) = ladderTwo n` for all `n ≥ 4` (the name keeps an earlier numbering). The statements below take it as a
hypothesis; it is proved in `AlonTarsiOrders.OrderTwentySix` (`theoremFiveSix`, via the Leibniz expansion of
Sections 5.3 and 5.4 in `AlonTarsiOrders.Classification`), where the unconditional versions of Theorem 1.1 and
Corollary 1.2 are stated.

* `unipotentSignedCount_add_three` and `alonTarsi_add_three` (**Theorem 1.1**): for a prime `p ≥ 5` and `n = p + 3`,
  `D_n = n! (n - 1)! U_n`, `p ∣ U_n` and `U_n / p ≡ -6 (4 K_6(p) - 5) (mod p)`; if `4 K_6(p) ≢ 5 (mod p)`, then
  `p ^ 3` divides `D_n` exactly and the Alon-Tarsi conjecture holds for `n`.
* `alonTarsi_twentySix` (**Corollary 1.2**): `D_26 ≠ 0`, `L_26^re - L_26^ro ≠ 0` and `D_26 / 23 ^ 3 ≡ 1 (mod 23)`.

## Statements depending on the residues of `A_4`

The residues `A_4(94, 1) ≡ 89 · 41 (mod 89 ^ 2)` and `A_4(118, 1) ≡ 113 · 20 (mod 113 ^ 2)` of Theorem 7.15 are
computer-assisted and are not derived here; they are the propositions `FullLayerResidue94` and
`FullLayerResidue118`. Given them, Corollary 7.3 gives (**Theorem 1.3**, `alonTarsi_ninetyFour` and
`alonTarsi_oneHundredEighteen`): `D_94 / 89 ^ 3 ≡ 1 (mod 89)` and `D_118 / 113 ^ 3 ≡ 96 (mod 113)`, so the
Alon-Tarsi conjecture holds for `n = 94` and `n = 118`.
-/

namespace AlonTarsiOrders

open Polynomial DeterminantFormula
open scoped Nat

/-! ### Exact divisibility by `p ^ 3` -/

/-- If `D = p ^ 3 W` with `p ∤ W`, then `p ^ 3` divides `D` exactly; in particular `D ≠ 0`. -/
theorem exact_prime_cube_of_ne_zero {p : ℕ} (hp : p.Prime) {D W : ℤ} (hD : D = (p : ℤ) ^ 3 * W)
    (hW : (W : ZMod p) ≠ 0) : (p : ℤ) ^ 3 ∣ D ∧ ¬ (p : ℤ) ^ 4 ∣ D ∧ D ≠ 0 := by
  have hp0 : (p : ℤ) ≠ 0 := Nat.cast_ne_zero.2 hp.ne_zero
  have hpW : ¬ (p : ℤ) ∣ W := fun h => hW ((ZMod.intCast_zmod_eq_zero_iff_dvd W p).2 h)
  refine ⟨⟨W, hD⟩, fun h => hpW ?_, fun h0 => hpW ?_⟩
  · rw [hD, pow_succ, mul_dvd_mul_iff_left (pow_ne_zero 3 hp0)] at h
    exact h
  · rw [h0, eq_comm, mul_eq_zero] at hD
    rcases hD with h | h
    · exact absurd h (pow_ne_zero 3 hp0)
    · rw [h]; exact dvd_zero _

/-! ### Corollary 7.3 -/

section FullLayerCorollary

/-- **Corollary 7.3** (integer form). Let `p` be a prime, `m` odd with `3 ≤ m < p`, `n = p + m` and
`A = A_{m-1}(n, 1)` (`fullLayerPoly (m - 1) n` at `1`). Then `A = p B`, `U_n = p V` and `D_n = p ^ 3 W` with
integers `B, V, W` such that, modulo `p`, `m ^ 2 (m - 1)! V ≡ B` and `m W ≡ (m - 1)! B`. These are the
congruences `U_n / p ≡ (A / p) / (m ^ 2 (m - 1)!)` and `D_n / p ^ 3 ≡ ((m - 1)! / m) (A / p)` of the paper. -/
theorem fullLayer_corollary {p m n : ℕ} [NeZero n] (hp : p.Prime) (hodd : Odd m) (hm : 3 ≤ m) (hmp : m < p)
    (hn : n = p + m) :
    ∃ B V W : ℤ, (fullLayerPoly (m - 1) n).eval 1 = p * B ∧ unipotentSignedCount n = p * V ∧
      signedLatinCount n = (p : ℤ) ^ 3 * W ∧
      (m : ZMod p) ^ 2 * ((m - 1)! : ZMod p) * V = B ∧ (m : ZMod p) * W = ((m - 1)! : ZMod p) * B := by
  have := Fact.mk hp
  have hp0 : (p : ℤ) ≠ 0 := Nat.cast_ne_zero.2 hp.ne_zero
  have hm0 : (m : ZMod p) ≠ 0 := by
    rw [Ne, ZMod.natCast_eq_zero_iff]
    exact fun h => absurd (Nat.le_of_dvd (by omega) h) (by omega)
  -- parities
  have hpodd : Odd p := hp.odd_of_ne_two (by omega)
  have heven : Even n := hn ▸ hpodd.add_odd hodd
  have hkeven : Even (m - 1) := by
    obtain ⟨j, rfl⟩ := hodd
    simp
  have hn1 : Odd (n - 1) := Nat.Even.sub_odd (by omega) heven odd_one
  -- `p ∣ A` (Theorem 7.5)
  obtain ⟨B, hB⟩ : (p : ℤ) ∣ (fullLayerPoly (m - 1) n).eval 1 := hn ▸ prime_dvd_fullLayer hm hodd hp hmp
  -- Proposition 4.1: `g_n(1 - m) = p c`, `U_n = p V`, `V ≡ -c`
  obtain ⟨c, V, hc, hV, hVc⟩ := unipotentSignedCount_div_modEq p hn heven hm
  -- `D_n = p ^ 3 W` with `W ≡ m! (m - 1)! V`
  obtain ⟨V', W, hV', hW, hWV⟩ := signedLatinCount_eq_prime_cube_mul p hn heven (by omega : 2 ≤ m)
  have hVV : V' = V := mul_left_cancel₀ hp0 (hV'.symm.trans hV)
  subst hVV
  refine ⟨B, V', W, hB, hV, hW, ?_⟩
  -- Lemma 7.1
  have h71 := ladderPoly_fullLayer_modEq hp hn rfl (by omega : 1 ≤ m)
  rw [hkeven.neg_one_pow, one_mul,
    show (-((m - 1 : ℕ) : ℤ)) = 1 - (m : ℤ) by push_cast [Nat.cast_sub (by omega : 1 ≤ m)]; ring, hc] at h71
  obtain ⟨s, hs⟩ := h71.symm.dvd
  -- Taylor expansion of `A_k(n, a)` at `a = 1`
  set F := fullLayerPoly (m - 1) n with hF
  obtain ⟨r, hr⟩ := (eval_add_modEq F 1 p).symm.dvd
  -- Lemma 7.2 (2): `m A'(1) = n A`
  have hder := fullLayer_derivative hkeven n
  rw [← hF, show ((m - 1 : ℕ) : ℤ) + 1 = m by push_cast [Nat.cast_sub (by omega : 1 ≤ m)]; ring] at hder
  set X : ℤ := ((p - 1)! : ℤ) ^ (n - 1) with hX
  set d : ℤ := (derivative F).eval 1 with hd
  -- divide the congruence of Lemma 7.1 by `p`
  have key : (n : ℤ) ^ 2 * ((m - 1)! : ℤ) * c - X * (B + d) = p * (X * r + s) := by
    apply mul_left_cancel₀ hp0
    rw [add_comm (1 : ℤ) p] at hr
    linear_combination hs + X * hr + X * hB
  have key' := congrArg (Int.cast : ℤ → ZMod p) key
  have hder' := congrArg (Int.cast : ℤ → ZMod p) hder
  have hX' : (X : ZMod p) = -1 := by
    rw [hX]
    push_cast
    rw [ZMod.wilsons_lemma, hn1.neg_one_pow]
  have hnp : (n : ZMod p) = m := by rw [hn]; push_cast; rw [ZMod.natCast_self, zero_add]
  push_cast at key' hder'
  rw [ZMod.natCast_self, zero_mul, sub_eq_zero, hX'] at key'
  rw [hB, hnp] at hder'
  push_cast at hder'
  rw [ZMod.natCast_self, zero_mul, mul_zero] at hder'
  have hd0 : (d : ZMod p) = 0 := (mul_eq_zero.1 hder').resolve_left hm0
  rw [hnp, hd0, add_zero] at key'
  have hVc' : (V' : ZMod p) = -c := (ZMod.intCast_eq_intCast_iff _ _ p).2 hVc |>.trans (by push_cast; rfl)
  have hfac : ((m ! : ℕ) : ZMod p) = m * ((m - 1)! : ℕ) := by
    rw [← Nat.cast_mul, ← Nat.mul_factorial_pred (by omega : m ≠ 0)]
  constructor
  · rw [hVc']
    linear_combination -key'
  · rw [hWV, hfac, hVc']
    linear_combination -((m - 1)! : ZMod p) * key'

/-- **Corollary 7.3** (quotient form, in `ZMod p`). Under the hypotheses of `fullLayer_corollary`,
`U_n / p ≡ (A / p) / (m ^ 2 (m - 1)!)` and `D_n / p ^ 3 ≡ ((m - 1)! / m) (A / p) (mod p)`, where the quotients are
taken in `ℤ` (they are exact). -/
theorem fullLayer_corollary_zmod {p m n : ℕ} [NeZero n] [hp : Fact p.Prime] (hodd : Odd m) (hm : 3 ≤ m)
    (hmp : m < p) (hn : n = p + m) :
    (p : ℤ) ∣ (fullLayerPoly (m - 1) n).eval 1 ∧ (p : ℤ) ∣ unipotentSignedCount n ∧
      (p : ℤ) ^ 3 ∣ signedLatinCount n ∧
      ((unipotentSignedCount n / p : ℤ) : ZMod p) =
        (((fullLayerPoly (m - 1) n).eval 1 / p : ℤ) : ZMod p) / ((m : ZMod p) ^ 2 * ((m - 1)! : ZMod p)) ∧
      ((signedLatinCount n / (p : ℤ) ^ 3 : ℤ) : ZMod p) =
        ((m - 1)! : ZMod p) / m * (((fullLayerPoly (m - 1) n).eval 1 / p : ℤ) : ZMod p) := by
  obtain ⟨B, V, W, hB, hV, hW, h1, h2⟩ := fullLayer_corollary hp.out hodd hm hmp hn
  have hp0 : (p : ℤ) ≠ 0 := Nat.cast_ne_zero.2 hp.out.ne_zero
  have hm0 : (m : ZMod p) ≠ 0 := by
    rw [Ne, ZMod.natCast_eq_zero_iff]
    exact fun h => absurd (Nat.le_of_dvd (by omega) h) (by omega)
  have hf0 : ((m - 1)! : ZMod p) ≠ 0 := by
    rw [Ne, ZMod.natCast_eq_zero_iff, hp.out.dvd_factorial]
    omega
  refine ⟨⟨B, hB⟩, ⟨V, hV⟩, ⟨W, hW⟩, ?_, ?_⟩
  · rw [hB, hV, Int.mul_ediv_cancel_left _ hp0, Int.mul_ediv_cancel_left _ hp0, ← h1]
    field_simp
  · rw [hB, hW, Int.mul_ediv_cancel_left _ (pow_ne_zero 3 hp0), Int.mul_ediv_cancel_left _ hp0,
      div_mul_eq_mul_div, eq_div_iff hm0, ← h2]
    ring

/-- **Corollary 7.3**, last statement. Under the hypotheses of `fullLayer_corollary`, if
`A_{m-1}(n, 1) ≢ 0 (mod p ^ 2)`, then `p ^ 3` divides `D_n` exactly. In particular `D_n ≠ 0`, and the Alon-Tarsi
conjecture holds for `n`: `L_n^re - L_n^ro ≠ 0`. -/
theorem fullLayer_corollary_exact {p m n : ℕ} [NeZero n] (hp : p.Prime) (hodd : Odd m) (hm : 3 ≤ m) (hmp : m < p)
    (hn : n = p + m) (hA : ¬ (p : ℤ) ^ 2 ∣ (fullLayerPoly (m - 1) n).eval 1) :
    (p : ℤ) ^ 3 ∣ signedLatinCount n ∧ ¬ (p : ℤ) ^ 4 ∣ signedLatinCount n ∧ signedLatinCount n ≠ 0 ∧
      alonTarsiNumber n ≠ 0 := by
  have := Fact.mk hp
  obtain ⟨B, V, W, hB, hV, hW, h1, h2⟩ := fullLayer_corollary hp hodd hm hmp hn
  have hB0 : (B : ZMod p) ≠ 0 := by
    intro h
    obtain ⟨b, hb⟩ := (ZMod.intCast_zmod_eq_zero_iff_dvd B p).1 h
    exact hA ⟨b, by rw [hB, hb]; ring⟩
  have hf0 : ((m - 1)! : ZMod p) ≠ 0 := by
    rw [Ne, ZMod.natCast_eq_zero_iff, hp.dvd_factorial]
    omega
  have hW0 : (W : ZMod p) ≠ 0 := by
    intro h
    rw [h, mul_zero, eq_comm] at h2
    exact (mul_ne_zero hf0 hB0) h2
  obtain ⟨h3, h4, h5⟩ := exact_prime_cube_of_ne_zero hp hW hW0
  exact ⟨h3, h4, h5, by rwa [← ldf_signedLatinCount_eq_alonTarsi]⟩

end FullLayerCorollary

/-! ### Theorem 5.5 as a hypothesis -/

/-- **Theorem 5.5** of the paper, as a proposition: for every `n ≥ 4`, the ladder value `g_n(-2)` equals the closed
form `ladderTwo n = ((n-2)!)^n / (2 n^2 (n-4)!) · S_n`. By Lemma 5.1 (`ladderPoly_eval_neg_two`), `g_n(-2)` is
`((n-2)!)^n / (2 n^2 (n-4)!)` times an explicit sum over pairs of arc-disjoint partial derangements, so the
proposition amounts to the identification of that sum with `S_n = ladderS n` (Sections 5.3 and 5.4 of the paper;
proved as `theoremFiveSix`). Here `ladderS` uses an equivalent form of the series; the form stated in the paper is
`ladderS_eq_leibniz`. -/
def TheoremFiveSix : Prop :=
  ∀ n : ℕ, 4 ≤ n → (((ladderPoly n).eval (-2 : ℤ) : ℤ) : ℚ) = ladderTwo n

/-! ### Theorem 1.1 -/

section TheoremOneOne

variable (p : ℕ) [hp : Fact p.Prime]

/-- Theorem 5.5 and Theorem 6.1: for a prime `p ≥ 5`, `g_{p+3}(-2) = p c` with `c ≡ 6 (4 K_6(p) - 5) (mod p)`. -/
theorem ladderPoly_add_three_eval_neg_two (h56 : TheoremFiveSix) (hp5 : 5 ≤ p) :
    ∃ c : ℤ, (ladderPoly (p + 3)).eval (-2) = p * c ∧ (c : ZMod p) = 6 * (4 * kurepaSum 6 p - 5) := by
  have hp0 : (p : ℤ) ≠ 0 := Nat.cast_ne_zero.2 hp.out.ne_zero
  obtain ⟨-, c, hc⟩ := ladderPoly_eval_modEq p (m := 3) le_rfl
  rw [show (1 : ℤ) - (3 : ℕ) = -2 by norm_num] at hc
  refine ⟨c, hc, ?_⟩
  obtain ⟨t, ht, htρ⟩ := ladderTwo_add_three_modSq (p := p) hp5
  rw [← h56 (p + 3) (by omega), hc] at ht
  have hct : ((c : ℤ_[p]) : ℚ_[p]) = (t : ℚ_[p]) := by
    have hp0' : (p : ℚ_[p]) ≠ 0 := by exact_mod_cast hp.out.ne_zero
    apply mul_left_cancel₀ hp0'
    rw [← ht]
    push_cast
    rfl
  have hct' : (c : ℤ_[p]) = t := Subtype.ext hct
  rw [← htρ, ← hct', map_intCast]

/-- **Theorem 1.1**, first part (assuming Theorem 5.5). For a prime `p ≥ 5` and `n = p + 3`:
`D_n = n! (n - 1)! U_n`, and `U_n = p V` with `V ≡ -6 (4 K_6(p) - 5) (mod p)`. -/
theorem unipotentSignedCount_add_three (h56 : TheoremFiveSix) (hp5 : 5 ≤ p) {n : ℕ} [NeZero n] (hn : n = p + 3) :
    signedLatinCount n = n ! * (n - 1)! * unipotentSignedCount n ∧
      ∃ V : ℤ, unipotentSignedCount n = p * V ∧ (V : ZMod p) = -6 * (4 * kurepaSum 6 p - 5) := by
  have hpodd : Odd p := hp.out.odd_of_ne_two (by omega)
  have heven : Even n := hn ▸ hpodd.add_odd (by decide)
  refine ⟨signedLatinCount_eq_unipotent n heven, ?_⟩
  obtain ⟨c, V, hc, hV, hVc⟩ := unipotentSignedCount_div_modEq p hn heven le_rfl
  obtain ⟨c', hc', hc'ρ⟩ := ladderPoly_add_three_eval_neg_two p h56 hp5
  subst hn
  rw [show (1 : ℤ) - (3 : ℕ) = -2 by norm_num, hc'] at hc
  have hcc : c' = c := mul_left_cancel₀ (Nat.cast_ne_zero.2 hp.out.ne_zero) hc
  subst hcc
  refine ⟨V, hV, ?_⟩
  rw [(ZMod.intCast_eq_intCast_iff _ _ p).2 hVc]
  push_cast
  rw [hc'ρ]
  ring

/-- **Theorem 1.1**, second part (assuming Theorem 5.5). For a prime `p ≥ 5` and `n = p + 3`, if
`4 K_6(p) ≢ 5 (mod p)`, then `D_n = p ^ 3 W` with `W ≡ 12 V ≡ -72 (4 K_6(p) - 5) (mod p)`, `p ^ 3` divides `D_n`
exactly, and the Alon-Tarsi conjecture holds for `n`: `D_n ≠ 0` and `L_n^re - L_n^ro ≠ 0`. -/
theorem alonTarsi_add_three (h56 : TheoremFiveSix) (hp5 : 5 ≤ p) {n : ℕ} [NeZero n] (hn : n = p + 3)
    (hK : 4 * kurepaSum 6 p ≠ 5) :
    (∃ W : ℤ, signedLatinCount n = (p : ℤ) ^ 3 * W ∧ (W : ZMod p) = -72 * (4 * kurepaSum 6 p - 5)) ∧
      (p : ℤ) ^ 3 ∣ signedLatinCount n ∧ ¬ (p : ℤ) ^ 4 ∣ signedLatinCount n ∧ signedLatinCount n ≠ 0 ∧
      alonTarsiNumber n ≠ 0 := by
  have hpodd : Odd p := hp.out.odd_of_ne_two (by omega)
  have heven : Even n := hn ▸ hpodd.add_odd (by decide)
  obtain ⟨-, V, hV, hVρ⟩ := unipotentSignedCount_add_three p h56 hp5 hn
  obtain ⟨V', W, hV', hW, hWV⟩ := signedLatinCount_eq_prime_cube_mul p hn heven (by norm_num : 2 ≤ 3)
  have hVV : V' = V := mul_left_cancel₀ (Nat.cast_ne_zero.2 hp.out.ne_zero) (hV'.symm.trans hV)
  subst hVV
  have hW' : (W : ZMod p) = -72 * (4 * kurepaSum 6 p - 5) := by
    rw [hWV, hVρ]
    norm_num [Nat.factorial]
    ring
  have h2 : (2 : ZMod p) ≠ 0 := by
    have := zmod_natCast_ne_zero_of_lt (p := p) (m := 2) (by norm_num) (by omega)
    exact_mod_cast this
  have h3 : (3 : ZMod p) ≠ 0 := by
    have := zmod_natCast_ne_zero_of_lt (p := p) (m := 3) (by norm_num) (by omega)
    exact_mod_cast this
  have h72 : (72 : ZMod p) ≠ 0 := by
    have : (72 : ZMod p) = 2 ^ 3 * 3 ^ 2 := by norm_num
    rw [this]
    exact mul_ne_zero (pow_ne_zero _ h2) (pow_ne_zero _ h3)
  have hW0 : (W : ZMod p) ≠ 0 := by
    rw [hW']
    exact mul_ne_zero (neg_ne_zero.2 h72) (sub_ne_zero.2 hK)
  obtain ⟨h3, h4, h5⟩ := exact_prime_cube_of_ne_zero hp.out hW hW0
  exact ⟨⟨W, hW, hW'⟩, h3, h4, h5, by rwa [← ldf_signedLatinCount_eq_alonTarsi]⟩

end TheoremOneOne

/-! ### Corollary 1.2: the order 26 -/

/-- **Corollary 1.2** (assuming Theorem 5.5). The Alon-Tarsi conjecture holds for `n = 26`: `23 ^ 3` divides `D_26`
exactly, `D_26 / 23 ^ 3 ≡ 1 (mod 23)`, `D_26 ≠ 0` and `L_26^re - L_26^ro ≠ 0`. -/
theorem alonTarsi_twentySix (h56 : TheoremFiveSix) :
    (23 : ℤ) ^ 3 ∣ signedLatinCount 26 ∧ ¬ (23 : ℤ) ^ 4 ∣ signedLatinCount 26 ∧
      signedLatinCount 26 / 23 ^ 3 ≡ 1 [ZMOD 23] ∧ signedLatinCount 26 ≠ 0 ∧ alonTarsiNumber 26 ≠ 0 := by
  have hK : 4 * kurepaSum 6 23 ≠ 5 := by rw [kurepaSum_six_23]; decide
  obtain ⟨-, h3, h4, h5, h6⟩ := alonTarsi_add_three 23 h56 (by norm_num) (n := 26) rfl hK
  obtain ⟨hD, V, hV, hVρ⟩ := unipotentSignedCount_add_three 23 h56 (by norm_num) (n := 26) rfl
  have hV2 : V ≡ 2 [ZMOD 23] := by
    rw [kurepaSum_six_23] at hVρ
    have : (V : ZMod 23) = ((2 : ℤ) : ZMod 23) := by rw [hVρ]; decide
    exact (ZMod.intCast_eq_intCast_iff _ _ 23).1 this
  obtain ⟨-, h7, -⟩ := order26_arith (D := signedLatinCount 26) (by rw [hD]) (by rw [hV]; norm_num) hV2
  push_cast at h3 h4
  exact ⟨h3, h4, h7, h5, h6⟩

/-! ### Theorem 7.15: the orders 94 and 118, given the residues of `A_4` -/

/-- The computer-assisted residue of Theorem 7.15 for the order `94 = 89 + 5`:
`A_4(94, 1) ≡ 89 · 41 (mod 89 ^ 2)`. -/
def FullLayerResidue94 : Prop :=
  (fullLayerPoly 4 94).eval 1 ≡ 89 * 41 [ZMOD 89 ^ 2]

/-- The computer-assisted residue of Theorem 7.15 for the order `118 = 113 + 5`:
`A_4(118, 1) ≡ 113 · 20 (mod 113 ^ 2)`. -/
def FullLayerResidue118 : Prop :=
  (fullLayerPoly 4 118).eval 1 ≡ 113 * 20 [ZMOD 113 ^ 2]

/-- Corollary 7.3 for `m = 5` (the last step of the proof of Theorem 7.14): if `A_4(p + 5, 1) ≡ p r (mod p ^ 2)`
for a prime `p > 5`, then `D_{p+5} = p ^ 3 W` with `5 W ≡ 24 r (mod p)`. -/
theorem signedLatinCount_add_five {p n : ℕ} [NeZero n] (hp : p.Prime) (hp5 : 5 < p) (hn : n = p + 5) {r : ℤ}
    (hr : (fullLayerPoly 4 n).eval 1 ≡ p * r [ZMOD (p : ℤ) ^ 2]) :
    ∃ W : ℤ, signedLatinCount n = (p : ℤ) ^ 3 * W ∧ (5 : ZMod p) * W = 24 * r := by
  obtain ⟨B, V, W, hB, -, hW, -, h2⟩ := fullLayer_corollary hp (by decide : Odd 5) (by norm_num) hp5 hn
  refine ⟨W, hW, ?_⟩
  have hp0 : (p : ℤ) ≠ 0 := Nat.cast_ne_zero.2 hp.ne_zero
  rw [hB] at hr
  obtain ⟨s, hs⟩ := hr.symm.dvd
  have hBr : B - r = p * s := mul_left_cancel₀ hp0 (by linear_combination hs)
  have hBr' := congrArg (Int.cast : ℤ → ZMod p) hBr
  push_cast at hBr'
  rw [ZMod.natCast_self, zero_mul, sub_eq_zero] at hBr'
  rw [hBr'] at h2
  rw [show (5 : ZMod p) = ((5 : ℕ) : ZMod p) by norm_num, h2]
  norm_num [Nat.factorial]

instance fact_prime_89 : Fact (Nat.Prime 89) := ⟨by norm_num⟩

instance fact_prime_113 : Fact (Nat.Prime 113) := ⟨by norm_num⟩

/-- **Theorem 1.3** (= Theorem 7.15), order 94, given the residue `FullLayerResidue94`: `89 ^ 3` divides `D_94`
exactly, `D_94 / 89 ^ 3 ≡ 1 (mod 89)`, `D_94 ≠ 0` and `L_94^re - L_94^ro ≠ 0`. -/
theorem alonTarsi_ninetyFour (hA : FullLayerResidue94) :
    (89 : ℤ) ^ 3 ∣ signedLatinCount 94 ∧ ¬ (89 : ℤ) ^ 4 ∣ signedLatinCount 94 ∧
      signedLatinCount 94 / 89 ^ 3 ≡ 1 [ZMOD 89] ∧ signedLatinCount 94 ≠ 0 ∧ alonTarsiNumber 94 ≠ 0 := by
  obtain ⟨W, hW, h5⟩ := signedLatinCount_add_five (p := 89) (n := 94) (by norm_num) (by norm_num) rfl
    (r := 41) (by exact_mod_cast hA)
  have hW1 : (W : ZMod 89) = 1 := by
    have h5' : (5 : ZMod 89) ≠ 0 := by decide
    calc (W : ZMod 89) = 5⁻¹ * (5 * W) := by rw [← mul_assoc, inv_mul_cancel₀ h5', one_mul]
      _ = 1 := by rw [h5, ← zmod89_identity]; push_cast; ring
  have hW0 : (W : ZMod 89) ≠ 0 := by rw [hW1]; decide
  obtain ⟨h3, h4, h6⟩ := exact_prime_cube_of_ne_zero (by norm_num) hW hW0
  have hdiv : signedLatinCount 94 / 89 ^ 3 = W := by
    rw [hW]; push_cast; exact Int.mul_ediv_cancel_left _ (by norm_num)
  refine ⟨by exact_mod_cast h3, by exact_mod_cast h4, ?_, h6, by rwa [← ldf_signedLatinCount_eq_alonTarsi]⟩
  rw [hdiv]
  exact (ZMod.intCast_eq_intCast_iff W 1 89).1 (by simpa using hW1)

/-- **Theorem 1.3** (= Theorem 7.15), order 118, given the residue `FullLayerResidue118`: `113 ^ 3` divides `D_118`
exactly, `D_118 / 113 ^ 3 ≡ 96 (mod 113)`, `D_118 ≠ 0` and `L_118^re - L_118^ro ≠ 0`. -/
theorem alonTarsi_oneHundredEighteen (hA : FullLayerResidue118) :
    (113 : ℤ) ^ 3 ∣ signedLatinCount 118 ∧ ¬ (113 : ℤ) ^ 4 ∣ signedLatinCount 118 ∧
      signedLatinCount 118 / 113 ^ 3 ≡ 96 [ZMOD 113] ∧ signedLatinCount 118 ≠ 0 ∧ alonTarsiNumber 118 ≠ 0 := by
  obtain ⟨W, hW, h5⟩ := signedLatinCount_add_five (p := 113) (n := 118) (by norm_num) (by norm_num) rfl
    (r := 20) (by exact_mod_cast hA)
  have hW1 : (W : ZMod 113) = 96 := by
    have h5' : (5 : ZMod 113) ≠ 0 := by decide
    calc (W : ZMod 113) = 5⁻¹ * (5 * W) := by rw [← mul_assoc, inv_mul_cancel₀ h5', one_mul]
      _ = 96 := by rw [h5, ← zmod113_identity]; push_cast; ring
  have hW0 : (W : ZMod 113) ≠ 0 := by rw [hW1]; decide
  obtain ⟨h3, h4, h6⟩ := exact_prime_cube_of_ne_zero (by norm_num) hW hW0
  have hdiv : signedLatinCount 118 / 113 ^ 3 = W := by
    rw [hW]; push_cast; exact Int.mul_ediv_cancel_left _ (by norm_num)
  refine ⟨by exact_mod_cast h3, by exact_mod_cast h4, ?_, h6, by rwa [← ldf_signedLatinCount_eq_alonTarsi]⟩
  rw [hdiv]
  exact (ZMod.intCast_eq_intCast_iff W 96 113).1 (by simpa using hW1)

end AlonTarsiOrders
