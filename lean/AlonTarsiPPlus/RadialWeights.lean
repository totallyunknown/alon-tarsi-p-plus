/-
Copyright (c) 2026 Nils Juenemann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Nils Juenemann
-/
import AlonTarsiPPlus.MomentSum
import AlonTarsiPPlus.FactorialWeight

/-!
# The factorials in the coefficients of `H_μ` modulo `p` (Lemma A.8)

Let `p > 7` be prime, let `μ = t^a u^b T^d λ^α` be a charge-balanced monomial with `d = |a - b|` and `M = max(a, b)`,
and let `j, l ≥ 0` with `M + j + l ≤ p + 7`. The quotient `𝓜(α, d + j, l) / (j! (j + d)! l!)` is the integer
`weightQuot α d j l` (Lemma 3.12 (b), `weightQuot_mul`).

* `weightQuot_dvd` (**Lemma A.8 (a)**): if `j + d ≥ p`, then `p` divides the quotient.
* `weightQuot_modP` (**Lemma A.8 (b)**): if `j + d < p`, write `l! = p^e u_l` with `e = ⌊l/p⌋ ≤ 1` and `p ∤ u_l`
  (`unitPart`). Then `p^e ∣ 𝓜(α, d + j, l)`,
  `𝓜(α, d + j, l) / (j! (j + d)! l!) ≡ (𝓜(α, d + j, l)/p^e) / (j! (j + d)! u_l) (mod p)`, and `l ≥ p` forces
  `M + j ≤ 7`.
* `weightQuot_modP_of_modEq` (**Lemma A.8 (b)**, the weights modulo `p^2` suffice): the congruence holds for every
  `W' ≡ 𝓜(α, d + j, l) (mod p^{e+1})` in place of `𝓜(α, d + j, l)`; here `p^{e+1}` is `p^2`, and `p` if `l < p`.

The last sentence of Lemma A.8 (how `G_q` is computed modulo `p`) describes the computation and is not formalised.
-/

namespace AlonTarsiPPlus

open Finset
open scoped Nat

/-- **Lemma A.8 (a).** Let `p > 7` be prime, `M + j + l ≤ p + 7` and `j + d ≥ p` (`d = |a - b|`, `M = max(a, b)`).
Then `p` divides `𝓜(α, d + j, l) / (j! (j + d)! l!)`. -/
theorem weightQuot_dvd {p : ℕ} [hp : Fact p.Prime] (hp7 : 7 < p) (a b : ℕ) (α : Fin 4 →₀ ℕ) {j l : ℕ}
    (hjl : max a b + j + l ≤ p + 7) (hjd : p ≤ j + shiftD a b) :
    (p : ℤ) ∣ weightQuot α (shiftD a b) j l := by
  set d := shiftD a b with hd
  have hdM : d ≤ max a b := by simp only [d, shiftD]; omega
  set k := d + j with hk
  -- radial divisibility: `k! (k + 2)! (k + 4)! (k + 6)!` divides `𝓜(α, k, l)`
  have hfac := factorial_dvd_radialMoment (r := 4) k (MvPolynomial.monomial α 1 * eTwo ^ l)
  rw [show eTop 4 ^ k * (MvPolynomial.monomial α 1 * eTwo ^ l) =
    MvPolynomial.monomial α 1 * eTop 4 ^ k * eTwo ^ l by ring] at hfac
  obtain ⟨X, hX⟩ := hfac
  have h1 : ((∏ i ∈ range 4, (k + 2 * i)! : ℕ) : ℤ) = (k ! : ℤ) * ((k + 2)! : ℤ) * ((k + 4)! : ℤ) * ((k + 6)! : ℤ) := by
    norm_num [Finset.prod_range_succ]
  obtain ⟨A, hA⟩ := Nat.factorial_dvd_factorial (show j ≤ k + 2 by omega)
  obtain ⟨B, hB⟩ := Nat.factorial_dvd_factorial (show l ≤ k + 4 by omega)
  have hW : weightM α (d + j) l = ((j ! * (j + d)! * l ! : ℕ) : ℤ) * ((A : ℤ) * B * ((k + 6)! : ℤ) * X) := by
    rw [weightM, ← hk, hX, h1, show j + d = k by omega,
      show ((k + 2)! : ℤ) = (j ! : ℤ) * A by exact_mod_cast hA,
      show ((k + 4)! : ℤ) = (l ! : ℤ) * B by exact_mod_cast hB]
    push_cast
    ring
  have hQ : weightQuot α d j l = (A : ℤ) * B * ((k + 6)! : ℤ) * X := by
    rw [weightQuot, hW, Int.mul_ediv_cancel_left _ (by positivity)]
  rw [hQ]
  exact Dvd.dvd.mul_right (Dvd.dvd.mul_left (Int.natCast_dvd_natCast.2 (hp.out.dvd_factorial.2 (by omega))) _) X

/-- **Lemma A.8 (b).** Let `p > 7` be prime, `M + j + l ≤ p + 7` and `j + d < p`. With `e = ⌊l/p⌋` and
`l! = p^e u_l` (`unitPart`, `p ∤ u_l`): `e ≤ 1`, `p^e ∣ 𝓜(α, d + j, l)`,
`𝓜(α, d + j, l) / (j! (j + d)! l!) ≡ (𝓜(α, d + j, l)/p^e) / (j! (j + d)! u_l) (mod p)`, and `l ≥ p` forces
`M + j ≤ 7`. -/
theorem weightQuot_modP {p : ℕ} [hp : Fact p.Prime] (hp7 : 7 < p) (a b : ℕ) (α : Fin 4 →₀ ℕ) {j l : ℕ}
    (hjl : max a b + j + l ≤ p + 7) (hjd : j + shiftD a b < p) :
    l / p ≤ 1 ∧ (p : ℤ) ^ (l / p) ∣ weightM α (shiftD a b + j) l ∧ ¬ p ∣ unitPart p l ∧
      ((weightQuot α (shiftD a b) j l : ℤ) : ZMod p) =
        ((weightM α (shiftD a b + j) l / (p : ℤ) ^ (l / p) : ℤ) : ZMod p) /
          ((j ! * (j + shiftD a b)! * unitPart p l : ℕ) : ZMod p) ∧
      (p ≤ l → max a b + j ≤ 7) := by
  set d := shiftD a b with hd
  have hl2 : l < 2 * p := by omega
  have he : l / p ≤ 1 := Nat.lt_succ_iff.1 (Nat.div_lt_of_lt_mul (by omega))
  have hfl := factorial_eq_pow_mul_unitPart hl2
  have hu := not_dvd_unitPart hl2
  have hw := weightQuot_mul α d j l
  have hW : weightM α (d + j) l =
      (p : ℤ) ^ (l / p) * (((j ! * (j + d)! * unitPart p l : ℕ) : ℤ) * weightQuot α d j l) := by
    rw [← hw, hfl]
    push_cast
    ring
  have hp0 : ((p : ℤ) ^ (l / p)) ≠ 0 := pow_ne_zero _ (Nat.cast_ne_zero.2 hp.out.ne_zero)
  have hdiv : weightM α (d + j) l / (p : ℤ) ^ (l / p) =
      ((j ! * (j + d)! * unitPart p l : ℕ) : ℤ) * weightQuot α d j l := by
    rw [hW, Int.mul_ediv_cancel_left _ hp0]
  have hunit : ∀ n, n < p → ((n ! : ℕ) : ZMod p) ≠ 0 := fun n hn => by
    rw [Ne, ZMod.natCast_eq_zero_iff, hp.out.dvd_factorial]
    omega
  have hden : ((j ! * (j + d)! * unitPart p l : ℕ) : ZMod p) ≠ 0 := by
    push_cast
    refine mul_ne_zero (mul_ne_zero (hunit j (by omega)) (hunit (j + d) hjd)) ?_
    rwa [Ne, ZMod.natCast_eq_zero_iff]
  refine ⟨he, ⟨_, hW⟩, hu, ?_, fun h => by omega⟩
  rw [hdiv, eq_div_iff hden]
  push_cast
  ring

/-- `W' ≡ W (mod p^{e+1})` and `p^e ∣ W` give `p^e ∣ W'` and `W'/p^e ≡ W/p^e (mod p)`. -/
theorem div_pow_modEq_of_modEq {p e : ℕ} {W W' : ℤ} (hW : (p : ℤ) ^ e ∣ W)
    (h : W' ≡ W [ZMOD (p : ℤ) ^ (e + 1)]) :
    (p : ℤ) ^ e ∣ W' ∧ ((W' / (p : ℤ) ^ e : ℤ) : ZMod p) = ((W / (p : ℤ) ^ e : ℤ) : ZMod p) := by
  obtain ⟨w, rfl⟩ := hW
  obtain ⟨t, ht⟩ := (Int.ModEq.dvd h.symm)
  have hW' : W' = (p : ℤ) ^ e * (w + p * t) := by
    rw [pow_succ] at ht
    linear_combination ht
  refine ⟨⟨_, hW'⟩, ?_⟩
  rcases eq_or_ne (p : ℤ) 0 with hp0 | hp0
  · have : p = 0 := by exact_mod_cast hp0
    subst this
    rcases e with _ | e
    · simp at hW' ⊢
      rw [hW']
    · simp
  rw [hW', Int.mul_ediv_cancel_left _ (pow_ne_zero _ hp0), Int.mul_ediv_cancel_left _ (pow_ne_zero _ hp0)]
  push_cast
  rw [ZMod.natCast_self]
  ring

/-- **Lemma A.8 (b)**, the radial weights modulo `p^2` suffice: under the hypotheses of `weightQuot_modP`, every
`W' ≡ 𝓜(α, d + j, l) (mod p^{e+1})`, `e = ⌊l/p⌋ ≤ 1`, gives the residue of the quotient by the same formula. -/
theorem weightQuot_modP_of_modEq {p : ℕ} [hp : Fact p.Prime] (hp7 : 7 < p) (a b : ℕ) (α : Fin 4 →₀ ℕ) {j l : ℕ}
    (hjl : max a b + j + l ≤ p + 7) (hjd : j + shiftD a b < p) {W' : ℤ}
    (hW' : W' ≡ weightM α (shiftD a b + j) l [ZMOD (p : ℤ) ^ (l / p + 1)]) :
    (p : ℤ) ^ (l / p) ∣ W' ∧
      ((weightQuot α (shiftD a b) j l : ℤ) : ZMod p) =
        ((W' / (p : ℤ) ^ (l / p) : ℤ) : ZMod p) / ((j ! * (j + shiftD a b)! * unitPart p l : ℕ) : ZMod p) := by
  obtain ⟨-, hdvd, -, hres, -⟩ := weightQuot_modP hp7 a b α hjl hjd
  obtain ⟨h1, h2⟩ := div_pow_modEq_of_modEq hdvd hW'
  exact ⟨h1, by rw [hres, h2]⟩

end AlonTarsiPPlus
