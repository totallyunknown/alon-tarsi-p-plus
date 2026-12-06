/-
Copyright (c) 2026 Nils Juenemann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Nils Juenemann
-/
import Mathlib
import AlonTarsiOrders.PairingCongruence

/-!
# Factorials below `2p` (Lemma A.8), and the factorial weights `W_N(j, d, l, v)` (not in the paper)

* `padicValNat_factorial_of_lt`, `padicValNat_factorial_eq_div`: for a prime `p` and `n < 2p`,
  `v_p(n!) = ⌊n/p⌋ ∈ {0, 1}`.
* `unitPart`, `factorial_eq_pow_mul_unitPart`, `not_dvd_unitPart` (used for **Lemma A.8 (b)**): for `n < 2p`,
  `n! = p^{⌊n/p⌋} u_n` with `p ∤ u_n`.

Not in the paper: the factorial weights belong to the `p`-adic compensation of `AlonTarsiPPlus.Compensation`, an
earlier form of the criterion for `p + m` that the paper does not use (Theorem 3.13 evaluates the functional `W_p`
directly). For `N, j, d, l, v ≥ 0` with `j + d ≤ N` and `j + l + v ≤ N`, the factorial weight is
`W_N(j, d, l, v) = (N!)^2 / (j! (j + d)! l! v!)`, an integer (`factorialWeight`, `factorialWeight_mul`).

* `padicValNat_factorialWeight` (factorial valuation): for a prime `p > m` and `N = p + m`,
  `v_p(W_N(j, d, l, v)) = 2 - [j ≥ p] - [j + d ≥ p] - [l ≥ p] - [v ≥ p]`.
* `factorialWeight_add_prime_modEq`: for `N = p + m` and `j + d, l, w ≤ m < p`,
  `W_N(j, d, l, p + w) ≡ -p W_m(j, d, l, w) (mod p ^ 2)` (Wilson's theorem).
-/

namespace AlonTarsiPPlus

open Finset
open scoped Nat

/-- The factorial weight `W_N(j, d, l, v) = (N!)^2 / (j! (j + d)! l! v!)` (not in the paper). -/
def factorialWeight (N j d l v : ℕ) : ℕ := (N !) ^ 2 / (j ! * (j + d)! * l ! * v !)

/-- `j! (j + d)! l! v!` divides `(N!)^2` if `j + d ≤ N` and `j + l + v ≤ N`. -/
theorem factorialWeight_dvd {N j d l v : ℕ} (h1 : j + d ≤ N) (h2 : j + l + v ≤ N) :
    j ! * (j + d)! * l ! * v ! ∣ (N !) ^ 2 := by
  have hjlv : j ! * l ! * v ! ∣ N ! :=
    ((Nat.mul_dvd_mul_right (Nat.factorial_mul_factorial_dvd_factorial_add j l) _).trans
      (Nat.factorial_mul_factorial_dvd_factorial_add (j + l) v)).trans (Nat.factorial_dvd_factorial h2)
  have hjd : (j + d)! ∣ N ! := Nat.factorial_dvd_factorial h1
  rw [sq, show j ! * (j + d)! * l ! * v ! = (j ! * l ! * v !) * (j + d)! by ring]
  exact Nat.mul_dvd_mul hjlv hjd

/-- `W_N(j, d, l, v) · j! (j + d)! l! v! = (N!)^2`. -/
theorem factorialWeight_mul {N j d l v : ℕ} (h1 : j + d ≤ N) (h2 : j + l + v ≤ N) :
    factorialWeight N j d l v * (j ! * (j + d)! * l ! * v !) = (N !) ^ 2 :=
  Nat.div_mul_cancel (factorialWeight_dvd h1 h2)

theorem factorialWeight_ne_zero {N j d l v : ℕ} (h1 : j + d ≤ N) (h2 : j + l + v ≤ N) :
    factorialWeight N j d l v ≠ 0 := by
  intro h
  have := factorialWeight_mul h1 h2
  rw [h, zero_mul] at this
  exact pow_ne_zero 2 (Nat.factorial_ne_zero N) this.symm

/-- For `n < 2p` (and `p` prime), `v_p(n!) = [n ≥ p]`. -/
theorem padicValNat_factorial_of_lt {p n : ℕ} [hp : Fact p.Prime] (hn : n < 2 * p) :
    padicValNat p (n !) = if p ≤ n then 1 else 0 := by
  have h2 : 2 ≤ p := hp.out.two_le
  have hlog : Nat.log p n < 2 := Nat.log_lt_of_lt_pow' (by norm_num) (by nlinarith)
  rw [padicValNat_factorial hlog, show Finset.Ico 1 2 = {1} from rfl, sum_singleton, pow_one]
  split_ifs with h
  · exact le_antisymm (Nat.lt_succ_iff.1 (Nat.div_lt_of_lt_mul (by omega)))
      ((Nat.one_le_div_iff hp.out.pos).2 h)
  · exact Nat.div_eq_of_lt (by omega)

/-! ### The part of `n!` prime to `p`, for `n < 2p` -/

section UnitPart

variable {p : ℕ} [hp : Fact p.Prime]

theorem padicValNat_factorial_eq_div {n : ℕ} (hn : n < 2 * p) : padicValNat p (n !) = n / p := by
  rw [padicValNat_factorial_of_lt hn]
  split_ifs with h
  · exact (le_antisymm (Nat.lt_succ_iff.1 (Nat.div_lt_of_lt_mul (by omega)))
      ((Nat.one_le_div_iff hp.out.pos).2 h)).symm
  · exact (Nat.div_eq_of_lt (by omega)).symm

variable (p) in
/-- The part of `n!` prime to `p` for `n < 2p`: `u_n = n! / p^{⌊n/p⌋}`. -/
def unitPart (n : ℕ) : ℕ := n ! / p ^ (n / p)

/-- `n! = p^{⌊n/p⌋} u_n` for `n < 2p`. -/
theorem factorial_eq_pow_mul_unitPart {n : ℕ} (hn : n < 2 * p) : n ! = p ^ (n / p) * unitPart p n := by
  have hdvd : p ^ (n / p) ∣ n ! := by
    rw [← padicValNat_factorial_eq_div hn]
    exact pow_padicValNat_dvd
  rw [unitPart, Nat.mul_div_cancel' hdvd]

/-- `p ∤ u_n` for `n < 2p`. -/
theorem not_dvd_unitPart {n : ℕ} (hn : n < 2 * p) : ¬ p ∣ unitPart p n := by
  intro h
  have hd : p ^ (n / p + 1) ∣ n ! := by
    rw [factorial_eq_pow_mul_unitPart hn, pow_succ]
    exact Nat.mul_dvd_mul_left _ h
  have := (padicValNat_dvd_iff_le (p := p) (Nat.factorial_ne_zero n)).1 hd
  rw [padicValNat_factorial_eq_div hn] at this
  omega

end UnitPart

/-- Factorial valuation (not in the paper). Let `p > m` be prime
and `N = p + m`, and let `j + d ≤ N`, `j + l + v ≤ N`. Then
`v_p(W_N(j, d, l, v)) = 2 - [j ≥ p] - [j + d ≥ p] - [l ≥ p] - [v ≥ p]`; the right side is `≥ 0` since the left side
is a natural number. -/
theorem padicValNat_factorialWeight {p m N j d l v : ℕ} [hp : Fact p.Prime] (hmp : m < p) (hN : N = p + m)
    (h1 : j + d ≤ N) (h2 : j + l + v ≤ N) :
    (padicValNat p (factorialWeight N j d l v) : ℤ) =
      2 - (if p ≤ j then 1 else 0) - (if p ≤ j + d then 1 else 0) - (if p ≤ l then 1 else 0) -
        (if p ≤ v then 1 else 0) := by
  have hdvd := factorialWeight_dvd h1 h2
  have hle : padicValNat p (j ! * (j + d)! * l ! * v !) ≤ padicValNat p ((N !) ^ 2) :=
    (padicValNat_dvd_iff_le (pow_ne_zero 2 (Nat.factorial_ne_zero N))).1
      ((pow_padicValNat_dvd (n := j ! * (j + d)! * l ! * v !)).trans hdvd)
  rw [factorialWeight, padicValNat.div_of_dvd hdvd, Nat.cast_sub hle, padicValNat.pow (N !) 2,
    padicValNat.mul (by positivity) (Nat.factorial_ne_zero _),
    padicValNat.mul (by positivity) (Nat.factorial_ne_zero _),
    padicValNat.mul (Nat.factorial_ne_zero _) (Nat.factorial_ne_zero _)]
  rw [padicValNat_factorial_of_lt (p := p) (n := N) (by omega),
    padicValNat_factorial_of_lt (p := p) (n := j) (by omega),
    padicValNat_factorial_of_lt (p := p) (n := j + d) (by omega),
    padicValNat_factorial_of_lt (p := p) (n := l) (by omega),
    padicValNat_factorial_of_lt (p := p) (n := v) (by omega)]
  split_ifs <;> omega

/-- `p ^ k ∣ W_N` iff `k ≤ v_p(W_N)`. -/
theorem pow_dvd_factorialWeight_iff {p N j d l v k : ℕ} [hp : Fact p.Prime] (h1 : j + d ≤ N)
    (h2 : j + l + v ≤ N) :
    p ^ k ∣ factorialWeight N j d l v ↔ k ≤ padicValNat p (factorialWeight N j d l v) :=
  padicValNat_dvd_iff_le (factorialWeight_ne_zero h1 h2)

/-- Wilson's theorem in the form `(p + b)! = p B` with `B ≡ -b! (mod p)`. -/
theorem factorial_add_prime_eq {p : ℕ} (hp : p.Prime) (b : ℕ) :
    ∃ B : ℤ, ((p + b)! : ℤ) = p * B ∧ B ≡ -(b ! : ℤ) [ZMOD p] := by
  have hp0 : (p : ℤ) ≠ 0 := Nat.cast_ne_zero.2 hp.ne_zero
  have hdvd : (p : ℤ) ∣ ((p + b)! : ℤ) :=
    Int.natCast_dvd_natCast.2 (hp.dvd_factorial.2 (by omega))
  obtain ⟨B, hB⟩ := hdvd
  refine ⟨B, hB, ?_⟩
  have h := AlonTarsiOrders.factorial_add_prime_modEq hp b
  rw [hB, Int.modEq_iff_dvd] at h
  obtain ⟨c, hc⟩ := h
  exact (Int.modEq_iff_dvd).2 ⟨c, mul_left_cancel₀ hp0 (by linear_combination hc)⟩

/-- **The boundary weights.** Let `p > m` be prime, `N = p + m`, and `j + d ≤ m`, `j + l + w ≤ m`. Then
`W_N(j, d, l, p + w) ≡ -p W_m(j, d, l, w) (mod p ^ 2)`. -/
theorem factorialWeight_add_prime_modEq {p m j d l w : ℕ} (hp : p.Prime) (hmp : m < p) (h1 : j + d ≤ m)
    (h2 : j + l + w ≤ m) :
    (factorialWeight (p + m) j d l (p + w) : ℤ) ≡ -(p : ℤ) * factorialWeight m j d l w [ZMOD (p : ℤ) ^ 2] := by
  have := Fact.mk hp
  have hp0 : (p : ℤ) ≠ 0 := Nat.cast_ne_zero.2 hp.ne_zero
  obtain ⟨A, hA, hAm⟩ := factorial_add_prime_eq hp m
  obtain ⟨B, hB, hBw⟩ := factorial_add_prime_eq hp w
  obtain ⟨F, hF⟩ : ∃ F : ℤ, F = (j ! : ℤ) * (j + d)! * l ! := ⟨_, rfl⟩
  obtain ⟨X, hX⟩ : ∃ X : ℤ, X = factorialWeight (p + m) j d l (p + w) := ⟨_, rfl⟩
  obtain ⟨Y, hY⟩ : ∃ Y : ℤ, Y = factorialWeight m j d l w := ⟨_, rfl⟩
  rw [← hX, ← hY]
  -- the defining identities
  have eN : X * (F * (p * B)) = (p * A) ^ 2 := by
    have := congrArg (Nat.cast : ℕ → ℤ)
      (factorialWeight_mul (N := p + m) (j := j) (d := d) (l := l) (v := p + w) (by omega) (by omega))
    push_cast at this
    rw [← hX, hA, hB] at this
    rw [hF]
    linear_combination this
  have em : Y * (F * w !) = (m ! : ℤ) ^ 2 := by
    have := congrArg (Nat.cast : ℕ → ℤ) (factorialWeight_mul (N := m) (j := j) (d := d) (l := l) (v := w) h1 h2)
    push_cast at this
    rw [← hY] at this
    rw [hF]
    linear_combination this
  -- `X F B = p A^2`, so `p ∣ X` since `p ∤ F B`
  have e1 : X * (F * B) = p * A ^ 2 := by
    apply mul_left_cancel₀ hp0
    linear_combination eN
  have hunit : ∀ n, n < p → ((n ! : ℕ) : ZMod p) ≠ 0 := by
    intro n hn h
    rw [ZMod.natCast_eq_zero_iff, hp.dvd_factorial] at h
    omega
  have hF0 : (F : ZMod p) ≠ 0 := by
    rw [hF]
    push_cast
    exact mul_ne_zero (mul_ne_zero (hunit j (by omega)) (hunit (j + d) (by omega))) (hunit l (by omega))
  have hBw' : (B : ZMod p) = -((w ! : ℕ) : ZMod p) := by
    have := (ZMod.intCast_eq_intCast_iff _ _ p).2 hBw
    push_cast at this
    exact this
  have hAm' : (A : ZMod p) = -((m ! : ℕ) : ZMod p) := by
    have := (ZMod.intCast_eq_intCast_iff _ _ p).2 hAm
    push_cast at this
    exact this
  have hw0 : ((w ! : ℕ) : ZMod p) ≠ 0 := hunit w (by omega)
  have hX0 : (X : ZMod p) = 0 := by
    have := congrArg (Int.cast : ℤ → ZMod p) e1
    push_cast at this
    rw [ZMod.natCast_self, zero_mul, hBw'] at this
    rcases mul_eq_zero.1 this with h | h
    · exact h
    · exact absurd h (mul_ne_zero hF0 (neg_ne_zero.2 hw0))
  obtain ⟨X', hX'⟩ := (ZMod.intCast_zmod_eq_zero_iff_dvd X p).1 hX0
  -- `X' F B = A^2`, hence `X' ≡ -Y (mod p)`
  have e2 : X' * (F * B) = A ^ 2 := by
    apply mul_left_cancel₀ hp0
    rw [← e1, hX']
    ring
  have hXY : ((X' + Y : ℤ) : ZMod p) = 0 := by
    have h2' := congrArg (Int.cast : ℤ → ZMod p) e2
    have h3' := congrArg (Int.cast : ℤ → ZMod p) em
    push_cast at h2' h3'
    rw [hBw', hAm'] at h2'
    have : ((X' : ZMod p) + Y) * ((F : ZMod p) * ((w ! : ℕ) : ZMod p)) = 0 := by
      linear_combination -h2' + h3'
    push_cast
    exact (mul_eq_zero.1 this).resolve_right (mul_ne_zero hF0 hw0)
  obtain ⟨t, ht⟩ := (ZMod.intCast_zmod_eq_zero_iff_dvd _ p).1 hXY
  rw [Int.modEq_iff_dvd]
  exact ⟨-t, by rw [hX']; linear_combination (-(p : ℤ)) * ht⟩

end AlonTarsiPPlus
