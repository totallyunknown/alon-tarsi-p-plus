/-
Copyright (c) 2026 Nils Juenemann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Nils Juenemann
-/
import AlonTarsiOrders.Lucas
import AlonTarsiOrders.CircuitDet
import AlonTarsiOrders.PadicDigits

/-!
# Corollary 3.2 and the ladder reduction (Propositions 4.1 and A.1)

This file derives from the Lucas congruence (Theorem 3.1) the corresponding statement for the ladder
polynomial `g_n = ladderPoly n`, defined by `j_n(t) = t (t + 1) ⋯ (t + n - 2) g_n(t)`, and turns it
into congruences modulo `p ^ 2` for `U_n` and `D_n`, following the paper "The Alon-Tarsi
conjecture at orders 26, 94 and 118". Congruences of integer polynomials are equalities in
`(ZMod p)[X]` after `Polynomial.map (Int.castRingHom (ZMod p))`.

## Main statements

* `circuitPolyLoops_eq_ladderPoly`: `J_n = (t + n - 1) ^ n (t)_{n-1} g_n`, with
  `(t)_k = t (t + 1) ⋯ (t + k - 1)`; `ladderPoly_one`, `ladderPoly_two`: `g_1 = g_2 = 1`;
  `ladderPoly_eval_one`: `g_n(1) = ((n - 1)!) ^ (n - 1)`.
* `map_ladderPoly_add` (**Corollary 3.2**): for a prime `p` and `m ≥ 1`, modulo `p`,
  `(t + m - 1) g_{p+m}(t) = g_p(t + m) g_m(t) (t ^ p - t) ^ m`;
  `pow_dvd_map_ladderPoly_add`: `(t + m - 1) ^ (m - 1)` divides `g_{p+m}` modulo `p`.
* `ladderPoly_eval_modEq` (**Proposition 4.1**): for `m ≥ 3` and `n = p + m`,
  `g_n(1 - n) ≡ g_n(1 - m) (mod p ^ 2)` and `p ∣ g_n(1 - m)`.
* `ladderPoly_eval_modEq_two` (**Proposition A.1**): for `n = p + 2`,
  `g_n(1 - n) ≡ g_n(-1) - p (mod p ^ 2)`.
* Consequences for `U_n = unipotentSignedCount n = (-1) ^ (n - 1) g_n(1 - n)`:
  `unipotentSignedCount_modEq`, `unipotentSignedCount_modEq_of_even` (`U_n ≡ -g_n(1 - m)
  (mod p ^ 2)` for even `n`), `unipotentSignedCount_modEq_two`, `dvd_unipotentSignedCount`
  (`p ∣ U_n` for `m ≥ 2`), `unipotentSignedCount_div_modEq` (second digits),
  `signedLatinCount_eq_prime_cube_mul` (`D_n = p ^ 3 W` with `W ≡ m! (m - 1)! U_n / p (mod p)`), and
  `unipotentSignedCount_prime_modEq` (`U_p ≡ 1 (mod p)`, Drisko's theorem for unipotent squares).

## Proof

Insert `J_n = (t + n - 1) ^ n (t)_{n-1} g_n` into Theorem 3.1. Modulo `p`, `t + n - 1 = t + m - 1`
and `(t)_{n-1} = (t)_{m-1} (t + m - 1) (t + m) ⋯ (t + m + p - 2)`; the common monic factors cancel in
the domain `(ZMod p)[t]`. The factor `t ^ p - t` vanishes at every point of `ZMod p`, so it contains
`t + m - 1` once. Proposition 4.1 (and, for `m = 2`, Proposition A.1) then follows from the Taylor expansion of
`g_n` between `1 - m` and `1 - n = 1 - m - p`.
-/

namespace AlonTarsiOrders

open Polynomial
open scoped Nat

/-- `J_n = (t + n - 1) ^ n (t)_{n-1} g_n`. -/
theorem circuitPolyLoops_eq_ladderPoly (n : ℕ) :
    circuitPolyLoops n = (X + (n : ℤ[X]) - 1) ^ n * ascPochhammer ℤ (n - 1) * ladderPoly n := by
  rw [circuitPolyLoops_eq, circuitPolyStar_eq_mul_ladderPoly, mul_assoc]

/-- `g_n(1) = ((n - 1)!) ^ (n - 1)` for `n ≥ 1`. -/
theorem ladderPoly_eval_one {n : ℕ} (hn : 1 ≤ n) :
    (ladderPoly n).eval 1 = ((n - 1)! : ℤ) ^ (n - 1) := by
  have h := circuitPolyStar_eval_one n
  rw [circuitPolyStar_eq_mul_ladderPoly, eval_mul, ascPochhammer_eval_one] at h
  have hf : ((n - 1)! : ℤ) ≠ 0 := by positivity
  apply mul_left_cancel₀ hf
  rw [h, ← pow_succ', Nat.sub_add_cancel hn]

/-- `g_n = 1` for `n = 1, 2`: then `g_n` is a constant by `deg g_n = binom(n - 1, 2) = 0`, and
`g_n(1) = 1`. -/
theorem ladderPoly_eq_one_of_le_two {n : ℕ} (hn1 : 1 ≤ n) (hn2 : n ≤ 2) : ladderPoly n = 1 := by
  have hdeg : (ladderPoly n).natDegree = 0 := by
    rw [natDegree_ladderPoly]
    interval_cases n <;> rfl
  have he := ladderPoly_eval_one hn1
  rw [eq_C_of_natDegree_eq_zero hdeg, eval_C] at he
  rw [eq_C_of_natDegree_eq_zero hdeg, he]
  interval_cases n <;> simp

/-- `g_1 = 1`. -/
theorem ladderPoly_one : ladderPoly 1 = 1 := ladderPoly_eq_one_of_le_two le_rfl (by norm_num)

/-- `g_2 = 1`. -/
theorem ladderPoly_two : ladderPoly 2 = 1 := ladderPoly_eq_one_of_le_two (by norm_num) le_rfl

/-! ### Corollary 3.2 -/

section Lucas

variable (p : ℕ) [hp : Fact p.Prime]

/-- The reduction of `J_n = (t + n - 1) ^ n (t)_{n-1} g_n` modulo `p`. -/
theorem map_circuitPolyLoops_eq_ladderPoly (n : ℕ) :
    (circuitPolyLoops n).map (Int.castRingHom (ZMod p)) =
      (X + (n : (ZMod p)[X]) - 1) ^ n * ascPochhammer (ZMod p) (n - 1) *
        (ladderPoly n).map (Int.castRingHom (ZMod p)) := by
  rw [circuitPolyLoops_eq_ladderPoly, Polynomial.map_mul, Polynomial.map_mul, Polynomial.map_pow,
    ascPochhammer_map]
  simp

/-- **Corollary 3.2.** For a prime `p` and `m ≥ 1`, in `(ZMod p)[t]`:
`(t + m - 1) g_{p+m}(t) = g_p(t + m) g_m(t) (t ^ p - t) ^ m`. -/
theorem map_ladderPoly_add {m : ℕ} (hm : 1 ≤ m) :
    (X + C ((m : ZMod p) - 1)) * (ladderPoly (p + m)).map (Int.castRingHom (ZMod p)) =
      ((ladderPoly p).map (Int.castRingHom (ZMod p))).comp (X + C (m : ZMod p)) *
        (ladderPoly m).map (Int.castRingHom (ZMod p)) * (X ^ p - X) ^ m := by
  have h := circuitPolyLoops_add_modEq p m
  simp only [map_circuitPolyLoops_eq_ladderPoly] at h
  have hp1 := hp.out.one_lt
  set L : (ZMod p)[X] := X + C ((m : ZMod p) - 1) with hL
  set B : (ZMod p)[X] := (ascPochhammer (ZMod p) (p - 1)).comp (X + C (m : ZMod p)) with hB
  have hA : ascPochhammer (ZMod p) (p + m - 1) = ascPochhammer (ZMod p) (m - 1) * L * B := by
    obtain ⟨k, rfl⟩ : ∃ k, m = k + 1 := ⟨m - 1, by omega⟩
    rw [show p + (k + 1) - 1 = (k + 1) + (p - 1) by omega, ← ascPochhammer_mul,
      ascPochhammer_succ_right, Nat.add_sub_cancel, hB, hL]
    simp only [C_sub, C_add, C_1, map_natCast, Nat.cast_add, Nat.cast_one]
    ring
  have e1 : X + (((p + m : ℕ) : (ZMod p)[X])) - 1 = L := by
    rw [hL]; simp [map_natCast, C_sub]; ring
  have e2 : (X + (p : (ZMod p)[X]) - 1).comp (X + C (m : ZMod p)) = L := by
    rw [hL]; simp [map_natCast, C_sub]; ring
  have e3 : X + (m : (ZMod p)[X]) - 1 = L := by
    rw [hL]; simp [map_natCast, C_sub]; ring
  rw [mul_comp, mul_comp, pow_comp, e1, e2, e3, hA] at h
  have hLm : L.Monic := by rw [hL]; exact monic_X_add_C _
  have hBm : B.Monic := (monic_ascPochhammer (ZMod p) (p - 1)).comp_X_add_C _
  have hne : L ^ (p + m) * ascPochhammer (ZMod p) (m - 1) * B ≠ 0 :=
    (((hLm.pow _).mul (monic_ascPochhammer _ _)).mul hBm).ne_zero
  apply mul_left_cancel₀ hne
  linear_combination h

/-- `t + c` divides `t ^ p - t` in `(ZMod p)[t]` for every `c`. -/
theorem X_add_C_dvd_X_pow_sub_X (c : ZMod p) : X + C c ∣ (X ^ p - X : (ZMod p)[X]) := by
  have e : X + C c = X - C (-c) := by rw [C_neg, sub_neg_eq_add]
  rw [e, dvd_iff_isRoot]
  simp [IsRoot, ZMod.pow_card]

/-- **Corollary 3.2**, second statement. For a prime `p` and `m ≥ 1`, `(t + m - 1) ^ (m - 1)` divides
`g_{p+m}` modulo `p`. -/
theorem pow_dvd_map_ladderPoly_add {m : ℕ} (hm : 1 ≤ m) :
    (X + C ((m : ZMod p) - 1)) ^ (m - 1) ∣ (ladderPoly (p + m)).map (Int.castRingHom (ZMod p)) := by
  have h := map_ladderPoly_add p hm
  obtain ⟨Q, hQ⟩ := X_add_C_dvd_X_pow_sub_X p ((m : ZMod p) - 1)
  rw [hQ, mul_pow] at h
  set L : (ZMod p)[X] := X + C ((m : ZMod p) - 1)
  have hL : L ≠ 0 := (monic_X_add_C _).ne_zero
  obtain ⟨k, rfl⟩ : ∃ k, m = k + 1 := ⟨m - 1, by omega⟩
  refine ⟨((ladderPoly p).map (Int.castRingHom (ZMod p))).comp (X + C ((k + 1 : ℕ) : ZMod p)) *
    (ladderPoly (k + 1)).map (Int.castRingHom (ZMod p)) * Q ^ (k + 1), ?_⟩
  apply mul_left_cancel₀ hL
  rw [h, Nat.add_sub_cancel]
  ring

end Lucas

/-! ### Proposition 4.1: the ladder reduction -/

section Ladder

variable (p : ℕ) [hp : Fact p.Prime]

/-- **Proposition 4.1.** For a prime `p`, `m ≥ 3` and `n = p + m`:
`g_n(1 - n) ≡ g_n(1 - m) (mod p ^ 2)`, and `p ∣ g_n(1 - m)`. -/
theorem ladderPoly_eval_modEq {m : ℕ} (hm : 3 ≤ m) :
    (ladderPoly (p + m)).eval (1 - ((p + m : ℕ) : ℤ)) ≡ (ladderPoly (p + m)).eval (1 - m)
        [ZMOD (p : ℤ) ^ 2] ∧
      (p : ℤ) ∣ (ladderPoly (p + m)).eval (1 - m) := by
  have hd := pow_dvd_map_ladderPoly_add p (m := m) (by omega)
  have e : X + C ((m : ZMod p) - 1) = X - C (((1 - m : ℤ)) : ZMod p) := by
    push_cast
    rw [C_sub, C_sub]
    ring
  rw [e] at hd
  have := eval_sub_modEq_of_pow_dvd_map hm _ _ hd
  rwa [show (1 - (m : ℤ)) - p = 1 - ((p + m : ℕ) : ℤ) by push_cast; ring] at this

/-- `g_p(1) = ((p - 1)!) ^ (p - 1) ≡ 1 (mod p)` by Wilson's theorem. -/
theorem map_ladderPoly_prime_eval_one :
    ((ladderPoly p).map (Int.castRingHom (ZMod p))).eval 1 = 1 := by
  have := eval_intCast_map (Int.castRingHom (ZMod p)) (ladderPoly p) 1
  rw [Int.cast_one] at this
  rw [this, Int.cast_id, ladderPoly_eval_one hp.out.one_lt.le, eq_intCast]
  push_cast
  rw [ZMod.wilsons_lemma]
  exact ZMod.pow_card_sub_one_eq_one (neg_ne_zero.2 one_ne_zero)

/-- If `t ^ p - t = (t + 1) Q(t)` in `(ZMod p)[t]`, then `Q(-1) = -1`: `Q(-1)` is the derivative of
`t ^ p - t` at `-1`. -/
theorem eval_neg_one_of_X_pow_sub_X_eq {Q : (ZMod p)[X]}
    (hQ : (X ^ p - X : (ZMod p)[X]) = (X + C 1) * Q) : Q.eval (-1) = -1 := by
  have h := congrArg (fun f => (derivative f).eval (-1)) hQ
  simp only [derivative_sub, derivative_X_pow, derivative_X, derivative_mul, derivative_add,
    derivative_C, eval_sub, eval_mul, eval_add, eval_C, eval_X, eval_one, eval_zero, CharP.cast_eq_zero] at h
  linear_combination -h

/-- **Proposition A.1.** For a prime `p` and `n = p + 2`: `g_n(1 - n) ≡ g_n(-1) - p (mod p ^ 2)`. -/
theorem ladderPoly_eval_modEq_two :
    (ladderPoly (p + 2)).eval (1 - ((p + 2 : ℕ) : ℤ)) ≡ (ladderPoly (p + 2)).eval (-1) - p
      [ZMOD (p : ℤ) ^ 2] := by
  have h := map_ladderPoly_add p (m := 2) (by norm_num)
  rw [ladderPoly_two, Polynomial.map_one, mul_one] at h
  obtain ⟨Q, hQ⟩ := X_add_C_dvd_X_pow_sub_X p 1
  have hQ1 := eval_neg_one_of_X_pow_sub_X_eq p hQ
  have e1 : ((2 : ℕ) : ZMod p) - 1 = 1 := by norm_num
  rw [e1, hQ] at h
  set G := (ladderPoly (p + 2)).map (Int.castRingHom (ZMod p)) with hGdef
  set R := ((ladderPoly p).map (Int.castRingHom (ZMod p))).comp (X + C ((2 : ℕ) : ZMod p)) * Q ^ 2
    with hR
  have hG : G = (X + C 1) * R :=
    mul_left_cancel₀ (monic_X_add_C (1 : ZMod p)).ne_zero (by rw [h, hR]; ring)
  have hgp := map_ladderPoly_prime_eval_one p
  have hR1 : R.eval (-1) = 1 := by
    rw [hR, eval_mul, eval_comp, eval_pow, hQ1]
    simp only [eval_add, eval_X, eval_C]
    push_cast
    rw [show (-1 + 2 : ZMod p) = 1 by ring, hgp]
    ring
  have hd : (((derivative (ladderPoly (p + 2))).eval (-1) : ℤ) : ZMod p) = 1 := by
    have := eval_intCast_map (Int.castRingHom (ZMod p)) (derivative (ladderPoly (p + 2))) (-1)
    rw [← derivative_map, ← hGdef, hG, derivative_mul] at this
    simp only [eq_intCast, Int.cast_neg, Int.cast_one, eval_add, eval_mul, derivative_add,
      derivative_X, derivative_C, eval_X, eval_C, eval_one, eval_zero, hR1] at this
    rw [← this]
    ring
  obtain ⟨k, hk⟩ : (p : ℤ) ∣ (derivative (ladderPoly (p + 2))).eval (-1) - 1 := by
    rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]
    push_cast
    rw [hd, sub_self]
  have h2 := eval_add_modEq (ladderPoly (p + 2)) (-1) (-p)
  rw [neg_sq, show (-1 : ℤ) + -p = 1 - ((p + 2 : ℕ) : ℤ) by push_cast; ring] at h2
  refine h2.trans ?_
  rw [Int.modEq_iff_dvd]
  exact ⟨k, by linear_combination p * hk⟩

end Ladder

/-! ### Consequences for `U_n` and `D_n` -/

section Counts

variable (p : ℕ) [hp : Fact p.Prime]

/-- For `n = p + m` with `m ≥ 3`: `U_n ≡ (-1) ^ (n - 1) g_n(1 - m) (mod p ^ 2)` and `p ∣ U_n`. -/
theorem unipotentSignedCount_modEq {m n : ℕ} [NeZero n] (hn : n = p + m) (hm : 3 ≤ m) :
    unipotentSignedCount n ≡ (-1) ^ (n - 1) * (ladderPoly n).eval (1 - (m : ℤ)) [ZMOD (p : ℤ) ^ 2] ∧
      (p : ℤ) ∣ unipotentSignedCount n := by
  subst hn
  obtain ⟨h1, h2⟩ := ladderPoly_eval_modEq p hm
  have h3 : (p : ℤ) ∣ (ladderPoly (p + m)).eval (1 - ((p + m : ℕ) : ℤ)) := by
    have h4 := dvd_trans (dvd_pow_self (p : ℤ) two_ne_zero) (Int.modEq_iff_dvd.1 h1)
    simpa using dvd_sub h2 h4
  rw [unipotentSignedCount_eq_ladderPoly]
  exact ⟨h1.mul_left _, dvd_mul_of_dvd_right h3 _⟩

/-- For even `n = p + m` with `m ≥ 3`: `U_n ≡ -g_n(1 - m) (mod p ^ 2)` and `p ∣ U_n`. -/
theorem unipotentSignedCount_modEq_of_even {m n : ℕ} [NeZero n] (hn : n = p + m) (heven : Even n)
    (hm : 3 ≤ m) :
    unipotentSignedCount n ≡ -(ladderPoly n).eval (1 - (m : ℤ)) [ZMOD (p : ℤ) ^ 2] ∧
      (p : ℤ) ∣ unipotentSignedCount n := by
  have hodd : Odd (n - 1) := Nat.Even.sub_odd (NeZero.one_le) heven odd_one
  have h := unipotentSignedCount_modEq p hn hm
  rwa [hodd.neg_one_pow, neg_one_mul] at h

/-- For `n = p + 2`: `U_n ≡ (-1) ^ (n - 1) (g_n(-1) - p) (mod p ^ 2)` and `p ∣ U_n`. -/
theorem unipotentSignedCount_modEq_two {n : ℕ} [NeZero n] (hn : n = p + 2) :
    unipotentSignedCount n ≡ (-1) ^ (n - 1) * ((ladderPoly n).eval (-1) - p) [ZMOD (p : ℤ) ^ 2] ∧
      (p : ℤ) ∣ unipotentSignedCount n := by
  subst hn
  have h1 := ladderPoly_eval_modEq_two p
  have h2 : (p : ℤ) ∣ (ladderPoly (p + 2)).eval (-1) := by
    have hd := pow_dvd_map_ladderPoly_add p (m := 2) (by norm_num)
    rw [show 2 - 1 = 1 from rfl, pow_one,
      show X + C (((2 : ℕ) : ZMod p) - 1) = X - C (((-1 : ℤ)) : ZMod p) by
        push_cast; rw [C_neg]; norm_num] at hd
    have h0 := dvd_iff_isRoot.1 hd
    rwa [IsRoot, eval_intCast_map, eq_intCast, ZMod.intCast_zmod_eq_zero_iff_dvd] at h0
  have h3 : (p : ℤ) ∣ (ladderPoly (p + 2)).eval (1 - ((p + 2 : ℕ) : ℤ)) := by
    have h4 := dvd_trans (dvd_pow_self (p : ℤ) two_ne_zero) (Int.modEq_iff_dvd.1 h1)
    have h5 := dvd_sub (dvd_sub h2 (dvd_refl (p : ℤ))) h4
    simpa using h5
  rw [unipotentSignedCount_eq_ladderPoly]
  exact ⟨h1.mul_left _, dvd_mul_of_dvd_right h3 _⟩

/-- `p ∣ U_n` for `n = p + m` with `m ≥ 2`. -/
theorem dvd_unipotentSignedCount {m n : ℕ} [NeZero n] (hn : n = p + m) (hm : 2 ≤ m) :
    (p : ℤ) ∣ unipotentSignedCount n := by
  rcases (show m = 2 ∨ 3 ≤ m by omega) with rfl | hm3
  · exact (unipotentSignedCount_modEq_two p hn).2
  · exact (unipotentSignedCount_modEq p hn hm3).2

/-- For even `n = p + m` with `m ≥ 3`, write `g_n(1 - m) = p c` and `U_n = p V`. Then `V ≡ -c (mod p)`:
the second `p`-adic digit of `U_n` is minus the second digit of the ladder value `g_n(1 - m)`. -/
theorem unipotentSignedCount_div_modEq {m n : ℕ} [NeZero n] (hn : n = p + m) (heven : Even n)
    (hm : 3 ≤ m) :
    ∃ c V : ℤ, (ladderPoly n).eval (1 - (m : ℤ)) = p * c ∧ unipotentSignedCount n = p * V ∧
      V ≡ -c [ZMOD p] := by
  obtain ⟨h1, ⟨V, hV⟩⟩ := unipotentSignedCount_modEq_of_even p hn heven hm
  have hn' : n = p + m := hn
  subst hn'
  obtain ⟨c, hc⟩ := (ladderPoly_eval_modEq p hm).2
  refine ⟨c, V, hc, hV, ?_⟩
  rw [hV, hc, Int.modEq_iff_dvd, sq] at h1
  rw [Int.modEq_iff_dvd]
  have hp0 : (p : ℤ) ≠ 0 := Nat.cast_ne_zero.2 hp.out.ne_zero
  exact (mul_dvd_mul_iff_left hp0).1 (by convert h1 using 1; ring)

/-- The frame of Theorem 1.1. For even `n = p + m` with `m ≥ 2`: `U_n = p V` and `D_n = p ^ 3 W` with
`W ≡ m! (m - 1)! V (mod p)`, where `D_n = n! (n - 1)! U_n`. In particular `p ^ 3 ∣ D_n`, and
`D_n` is divisible by exactly `p ^ 3` if and only if `p ∤ V` (for `m < p`). -/
theorem signedLatinCount_eq_prime_cube_mul {m n : ℕ} [NeZero n] (hn : n = p + m) (heven : Even n)
    (hm : 2 ≤ m) :
    ∃ V W : ℤ, unipotentSignedCount n = p * V ∧
      DeterminantFormula.signedLatinCount n = (p : ℤ) ^ 3 * W ∧
      (W : ZMod p) = (m ! : ZMod p) * ((m - 1)! : ZMod p) * V := by
  obtain ⟨V, hV⟩ := dvd_unipotentSignedCount p hn hm
  have hD := signedLatinCount_eq_unipotent n heven
  subst hn
  obtain ⟨W, hW, hW'⟩ := factorial_mul_factorial_mul_eq p (m := m) (by omega) hD hV
  exact ⟨V, W, hV, hW, hW'⟩

/-- Drisko's theorem for unipotent squares: `U_p ≡ 1 (mod p)` for a prime `p`, since
`1 - p ≡ 1` and `g_p(1) = ((p - 1)!) ^ (p - 1) ≡ 1 (mod p)`. -/
theorem unipotentSignedCount_prime_modEq : unipotentSignedCount p ≡ 1 [ZMOD p] := by
  rw [← ZMod.intCast_eq_intCast_iff, unipotentSignedCount_eq_ladderPoly]
  push_cast
  have h := eval_intCast_map (Int.castRingHom (ZMod p)) (ladderPoly p) (1 - p)
  rw [Int.cast_id, eq_intCast] at h
  rw [← h]
  push_cast
  rw [ZMod.natCast_self, sub_zero, map_ladderPoly_prime_eval_one,
    ZMod.pow_card_sub_one_eq_one (neg_ne_zero.2 one_ne_zero), one_mul]

end Counts

end AlonTarsiOrders
