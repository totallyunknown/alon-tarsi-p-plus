/-
Copyright (c) 2026 Nils Juenemann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Nils Juenemann
-/
import Mathlib

/-!
# Taylor congruences, factorials modulo `p ^ 2`, and factorial sums

General arithmetic tools used at several places of the proof of the Alon-Tarsi conjecture at the
orders 26, 94 and 118.

* **Taylor congruences** for integer polynomials: `f (s + p) ≡ f s + p f'(s) (mod p ^ 2)`
  (`AlonTarsiOrders.eval_add_modEq`), and the consequence that a double root of `f mod p` at `s`
  gives `p ∣ f s` and `f (s - p) ≡ f s (mod p ^ 2)` (`AlonTarsiOrders.eval_sub_modEq_of_sq_dvd_map`).
  This is the core of the ladder reduction (Proposition 4.1), where the polynomial vanishes
  modulo `p` to order `m - 1 ≥ 2` (`AlonTarsiOrders.eval_sub_modEq_of_pow_dvd_map`), and it is
  the Taylor step in the proof of Corollary 7.3.
* **Factorials** `(p + m)!` modulo `p ^ 2`: `(p + m)! = p u` with `u ≡ -m! (mod p)`
  (Wilson's theorem), hence `v_p ((p + m)! (p + m - 1)!) = 2` for `1 ≤ m < p`, and
  `D = (p + m)! (p + m - 1)! U` with `U = p V` gives `D = p ^ 3 W`, `W ≡ m! (m - 1)! V (mod p)`.
  This is used in Theorem 1.1, Corollary 1.2 and Corollary 7.3.
* **Factorial sums** `K_c(p) = Σ_{j < p} j! c^{-j} (mod p)` of Section 6
  (`AlonTarsiOrders.kurepaSum`), with the value `K_6(23) = 5` used for the order 26.
* The **final arithmetic** of Corollary 1.2 (`AlonTarsiOrders.order26_arith`) and the two residue
  identities modulo 89 and 113 that combine Corollary 7.3 with Theorem 7.15.
-/

namespace AlonTarsiOrders

open Polynomial Nat

/-! ### Taylor congruences -/

/-- First-order Taylor congruence: for an integer polynomial `f` and integers `s`, `p`,
`f (s + p) ≡ f s + p f'(s) (mod p ^ 2)`. -/
theorem eval_add_modEq (f : ℤ[X]) (s p : ℤ) :
    f.eval (s + p) ≡ f.eval s + p * (derivative f).eval s [ZMOD p ^ 2] := by
  obtain ⟨k, hk⟩ := f.binomExpansion s p
  apply Int.ModEq.symm
  rw [Int.modEq_iff_dvd, hk]
  exact ⟨k, by ring⟩

/-- If `(X - s) ^ 2` divides the reduction of `f` modulo `p`, then `p` divides `f s` and `f'(s)`.
(Primality of `p` is not needed.) -/
theorem dvd_eval_of_sq_dvd_map {p : ℕ} (f : ℤ[X]) (s : ℤ)
    (h : (X - C (s : ZMod p)) ^ 2 ∣ f.map (Int.castRingHom (ZMod p))) :
    (p : ℤ) ∣ f.eval s ∧ (p : ℤ) ∣ (derivative f).eval s := by
  have h0 : (f.map (Int.castRingHom (ZMod p))).IsRoot (s : ZMod p) :=
    dvd_iff_isRoot.1 (dvd_trans (dvd_pow_self _ two_ne_zero) h)
  have h1 := pow_sub_one_dvd_derivative_of_pow_dvd h
  rw [derivative_map, show 2 - 1 = 1 from rfl, pow_one] at h1
  have h1' := dvd_iff_isRoot.1 h1
  rw [IsRoot, eval_intCast_map, eq_intCast, ZMod.intCast_zmod_eq_zero_iff_dvd] at h0 h1'
  exact ⟨h0, h1'⟩

/-- **Proposition 4.1, core.** If `(X - s) ^ 2` divides the reduction of the integer
polynomial `f` modulo `p`, then `f (s - p) ≡ f s (mod p ^ 2)` and `p ∣ f s`. -/
theorem eval_sub_modEq_of_sq_dvd_map {p : ℕ} (f : ℤ[X]) (s : ℤ)
    (h : (X - C (s : ZMod p)) ^ 2 ∣ f.map (Int.castRingHom (ZMod p))) :
    f.eval (s - p) ≡ f.eval s [ZMOD (p : ℤ) ^ 2] ∧ (p : ℤ) ∣ f.eval s := by
  obtain ⟨h0, ⟨t, ht⟩⟩ := dvd_eval_of_sq_dvd_map f s h
  refine ⟨?_, h0⟩
  obtain ⟨k, hk⟩ := f.binomExpansion s (-(p : ℤ))
  rw [sub_eq_add_neg, Int.modEq_iff_dvd, hk, ht]
  exact ⟨t - k, by ring⟩

/-- **Proposition 4.1** in the form used in the paper: if the reduction of `f` modulo `p`
vanishes at `s` to order at least `m - 1` with `m ≥ 3`, then `f (s - p) ≡ f s (mod p ^ 2)` and
`p ∣ f s`. -/
theorem eval_sub_modEq_of_pow_dvd_map {p m : ℕ} (hm : 3 ≤ m) (f : ℤ[X]) (s : ℤ)
    (h : (X - C (s : ZMod p)) ^ (m - 1) ∣ f.map (Int.castRingHom (ZMod p))) :
    f.eval (s - p) ≡ f.eval s [ZMOD (p : ℤ) ^ 2] ∧ (p : ℤ) ∣ f.eval s :=
  eval_sub_modEq_of_sq_dvd_map f s (dvd_trans (pow_dvd_pow _ (by omega)) h)

/-! ### Factorials modulo `p ^ 2` -/

/-- `(p + m)! = p u` with `u ≡ -m! (mod p)`, for every prime `p` and every `m ≥ 0`
(Wilson's theorem). -/
theorem exists_factorial_add_eq (p : ℕ) [hp : Fact p.Prime] (m : ℕ) :
    ∃ u : ℕ, (p + m)! = p * u ∧ (u : ZMod p) = -(m ! : ZMod p) := by
  induction m with
  | zero =>
    refine ⟨(p - 1)!, ?_, ?_⟩
    · simpa using (Nat.mul_factorial_pred hp.out.ne_zero).symm
    · simp [ZMod.wilsons_lemma]
  | succ m ih =>
    obtain ⟨u, hu, hu'⟩ := ih
    refine ⟨(p + m + 1) * u, ?_, ?_⟩
    · rw [← add_assoc, Nat.factorial_succ, hu]
      ring
    · push_cast
      rw [hu', Nat.factorial_succ, ZMod.natCast_self]
      push_cast
      ring

/-- `(p + m)! / p ≡ -m! (mod p)` for every prime `p` and every `m ≥ 0`. -/
theorem factorial_add_div_self (p : ℕ) [hp : Fact p.Prime] (m : ℕ) :
    p ∣ (p + m)! ∧ (((p + m)! / p : ℕ) : ZMod p) = -(m ! : ZMod p) := by
  obtain ⟨u, hu, hu'⟩ := exists_factorial_add_eq p m
  refine ⟨⟨u, hu⟩, ?_⟩
  rw [hu, Nat.mul_div_cancel_left _ hp.out.pos, hu']

/-- `v_p ((p + m)!) = 1` for a prime `p` and `0 ≤ m < p`. -/
theorem padicValNat_factorial_add (p : ℕ) [hp : Fact p.Prime] {m : ℕ} (hm : m < p) :
    padicValNat p (p + m)! = 1 := by
  obtain ⟨u, hu, hu'⟩ := exists_factorial_add_eq p m
  have hu0 : ¬ p ∣ u := by
    intro hd
    rw [(ZMod.natCast_eq_zero_iff u p).2 hd, eq_comm, neg_eq_zero,
      ZMod.natCast_eq_zero_iff, hp.out.dvd_factorial] at hu'
    omega
  have hu1 : u ≠ 0 := by rintro rfl; exact hu0 (dvd_zero p)
  rw [hu, padicValNat.mul hp.out.ne_zero hu1, padicValNat_self,
    padicValNat.eq_zero_of_not_dvd hu0]

/-- `v_p (n! (n - 1)!) = 2` for `n = p + m`, `p` prime, `1 ≤ m < p`. -/
theorem padicValNat_factorial_mul_factorial (p : ℕ) [hp : Fact p.Prime] {m : ℕ} (hm1 : 1 ≤ m)
    (hm : m < p) : padicValNat p ((p + m)! * (p + m - 1)!) = 2 := by
  have h1 := padicValNat_factorial_add p hm
  have h2 := padicValNat_factorial_add p (m := m - 1) (by omega)
  rw [show p + m - 1 = p + (m - 1) by omega,
    padicValNat.mul (Nat.factorial_ne_zero _) (Nat.factorial_ne_zero _), h1, h2]

/-- If `D = n! (n - 1)! U` with `n = p + m`, `1 ≤ m`, and `U = p V`, then `D = p ^ 3 W` with
`W ≡ m! (m - 1)! V (mod p)`. -/
theorem factorial_mul_factorial_mul_eq (p : ℕ) [hp : Fact p.Prime] {m : ℕ} (hm1 : 1 ≤ m)
    {D U V : ℤ} (hD : D = ((p + m)! : ℤ) * ((p + m - 1)! : ℤ) * U) (hU : U = p * V) :
    ∃ W : ℤ, D = (p : ℤ) ^ 3 * W ∧ (W : ZMod p) = (m ! : ZMod p) * ((m - 1)! : ZMod p) * V := by
  obtain ⟨a, ha, ha'⟩ := exists_factorial_add_eq p m
  obtain ⟨b, hb, hb'⟩ := exists_factorial_add_eq p (m - 1)
  rw [show p + m - 1 = p + (m - 1) by omega] at hD
  refine ⟨a * b * V, ?_, ?_⟩
  · rw [hD, hU, ha, hb]
    push_cast
    ring
  · push_cast
    rw [ha', hb']
    ring

/-! ### The factorial sums `K_c(p)` -/

/-- The factorial sum `K_c(p) = Σ_{j=0}^{p-1} j! c^{-j} (mod p)` of Section 6. -/
def kurepaSum (c : ℕ) (p : ℕ) [Fact p.Prime] : ZMod p :=
  ∑ j ∈ Finset.range p, (j ! : ZMod p) * (c : ZMod p)⁻¹ ^ j

instance fact_prime_23 : Fact (Nat.Prime 23) := ⟨by norm_num⟩

/-- `K_6(23) = 5` (Section 1 of the paper, after Theorem 1.1; the order 26). -/
theorem kurepaSum_six_23 : kurepaSum 6 23 = 5 := by
  have h : ((6 : ℕ) : ZMod 23)⁻¹ = 4 := ZMod.inv_eq_of_mul_eq_one _ _ _ (by decide)
  rw [kurepaSum, h]
  decide

/-- `4 K_6(23) - 5 ≠ 0` in `ZMod 23`: the hypothesis of Theorem 1.1 holds for `p = 23`. -/
theorem four_mul_kurepaSum_six_23_sub_five : 4 * kurepaSum 6 23 - 5 ≠ 0 := by
  rw [kurepaSum_six_23]
  decide

/-! ### Final arithmetic -/

/-- **Corollary 1.2, final arithmetic.** If `D = 26! 25! U` and `U = 23 V` with
`V ≡ 2 (mod 23)`, then `23 ^ 3 ∣ D`, `D / 23 ^ 3 ≡ 1 (mod 23)` and `D ≠ 0`. -/
theorem order26_arith {D U V : ℤ} (hD : D = ((26)! : ℤ) * ((25)! : ℤ) * U) (hU : U = 23 * V)
    (hV : V ≡ 2 [ZMOD 23]) : (23 : ℤ) ^ 3 ∣ D ∧ D / 23 ^ 3 ≡ 1 [ZMOD 23] ∧ D ≠ 0 := by
  obtain ⟨W, hW, hW'⟩ := factorial_mul_factorial_mul_eq 23 (m := 3) (by norm_num)
    (D := D) (U := U) (V := V) (hD.trans rfl) (hU.trans (by norm_num))
  have hV' : (V : ZMod 23) = 2 := by
    simpa using (ZMod.intCast_eq_intCast_iff V 2 23).2 hV
  have hW1 : (W : ZMod 23) = 1 := by
    rw [hW', hV']
    decide
  have hdiv : D / 23 ^ 3 = W := by
    rw [hW]
    push_cast
    exact Int.mul_ediv_cancel_left _ (by norm_num)
  refine ⟨⟨W, by rw [hW]; push_cast; rfl⟩, ?_, ?_⟩
  · rw [hdiv]
    exact (ZMod.intCast_eq_intCast_iff W 1 23).1 (by simpa using hW1)
  · rintro rfl
    have : W = 0 := by
      rw [eq_comm] at hW
      push_cast at hW
      omega
    rw [this] at hW1
    simp at hW1

/-- Residue identity for `p = 89` (order 94 = 89 + 5): `24 · 5⁻¹ · 41 = 1` in `ZMod 89`. -/
theorem zmod89_identity : (24 : ZMod 89) * 5⁻¹ * 41 = 1 := by
  rw [ZMod.inv_eq_of_mul_eq_one _ (5 : ZMod 89) 18 (by decide)]
  decide

/-- Residue identity for `p = 113` (order 118 = 113 + 5): `24 · 5⁻¹ · 20 = 96` in `ZMod 113`. -/
theorem zmod113_identity : (24 : ZMod 113) * 5⁻¹ * 20 = 96 := by
  rw [ZMod.inv_eq_of_mul_eq_one _ (5 : ZMod 113) 68 (by decide)]
  decide

end AlonTarsiOrders
