/-
Copyright (c) 2026 Nils Juenemann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Nils Juenemann
-/
import AlonTarsiPPlus.SourceCriterion

/-!
# The case `m = 3`: the arithmetic of the table of Part I, Section 7

Part I, Section 7 derives `Φ_3 = (1 - 2z)(1 + 4z^3)/(1 + z)^4` from the source `C_3` (Proposition 7.1) and the radial
reduction (Sections 3 and 4), which are not formalised. Here `phiThree k` is the coefficient of `z^k` of this
rational function, and the table of Section 7 is derived from it with the formalised Lemma 2.5 and Theorem 2.6:

* `phiThree_series`: `Σ_k phiThree k z^k · (1 + z)^4 = (1 - 2z)(1 + 4z^3)`;
* `phiThree_small`: `phiThree` has the initial values `(-6)^k/k!` of Lemma 2.5 for `k ≤ 3`;
* `table_three`, `sumT_five`, `sumT_seven`, `sumT_eleven`: if `φ_{3,k} = phiThree k` for all `k`, then `A_2(n, 1)`,
  `T_p mod p` and `D_n/p^3 mod p` are the values of the table for `p = 5, 7, 11` (`n = 8, 10, 14`).
-/

namespace AlonTarsiPPlus

open Finset AlonTarsiOrders DeterminantFormula
open scoped Nat

/-- `(-1)^k C(k + 3, 3)`, the coefficient of `z^k` in `(1 + z)^{-4}`. -/
def invFourth (k : ℕ) : ℤ := (-1) ^ k * ((k + 3).choose 3 : ℤ)

/-- The coefficient of `z^k` in `Φ_3 = (1 - 2z)(1 + 4z^3)/(1 + z)^4 = (1 - 2z + 4z^3 - 8z^4) (1 + z)^{-4}`. -/
def phiThree (k : ℕ) : ℤ :=
  invFourth k - (if 1 ≤ k then 2 * invFourth (k - 1) else 0) + (if 3 ≤ k then 4 * invFourth (k - 3) else 0) -
    (if 4 ≤ k then 8 * invFourth (k - 4) else 0)

/-- `Σ_k (-1)^k C(k + 3, 3) z^k = (1 + z)^{-4}`. -/
theorem invFourth_mul : PowerSeries.mk invFourth * (1 + PowerSeries.X) ^ 4 = (1 : PowerSeries ℤ) := by
  have h := (PowerSeries.invOneSubPow ℤ 4).val_inv
  rw [PowerSeries.invOneSubPow_val_succ_eq_mk_add_choose (S := ℤ) (d := 3),
    PowerSeries.invOneSubPow_inv_eq_one_sub_pow (S := ℤ)] at h
  have h2 := congrArg (PowerSeries.rescale (-1 : ℤ)) h
  rw [map_mul, map_pow, map_sub, map_one, PowerSeries.rescale_X] at h2
  convert h2 using 2
  · ext n
    simp [invFourth, PowerSeries.coeff_rescale, add_comm]
  · simp [sub_eq_add_neg]

/-- `Σ_k phiThree k z^k = (1 - 2z)(1 + 4z^3)/(1 + z)^4`. -/
theorem phiThree_series :
    PowerSeries.mk phiThree * (1 + PowerSeries.X) ^ 4 =
      (1 - 2 * PowerSeries.X) * (1 + 4 * PowerSeries.X ^ 3 : PowerSeries ℤ) := by
  have h : PowerSeries.mk phiThree = (1 - PowerSeries.C 2 * PowerSeries.X ^ 1 + PowerSeries.C 4 * PowerSeries.X ^ 3 -
      PowerSeries.C 8 * PowerSeries.X ^ 4) * PowerSeries.mk invFourth := by
    ext k
    simp only [sub_mul, add_mul, one_mul, mul_assoc, map_sub, map_add, PowerSeries.coeff_C_mul,
      PowerSeries.coeff_X_pow_mul', PowerSeries.coeff_mk, phiThree]
    split_ifs <;> ring
  rw [h, mul_assoc, invFourth_mul, mul_one]
  simp only [pow_one, map_ofNat]
  ring

theorem phiThree_small : ∀ k ≤ 3, (k ! : ℤ) * phiThree k = (-6) ^ k := by
  decide

/-- `c^{-j} = c^{p-1-j}` in `ZMod p` for `c ≠ 0` and `j < p`, summed. -/
lemma sum_inv_pow_eq {p : ℕ} [hp : Fact p.Prime] {c : ZMod p} (hc : c ≠ 0) (f : ℕ → ZMod p) :
    ∑ j ∈ range p, f j * c⁻¹ ^ j = ∑ j ∈ range p, f j * c ^ (p - 1 - j) := by
  refine sum_congr rfl fun j hj => ?_
  have hj' := mem_range.1 hj
  congr 1
  rw [inv_pow]
  symm
  apply eq_inv_of_mul_eq_one_left
  rw [← pow_add, show p - 1 - j + j = p - 1 by omega, ZMod.pow_card_sub_one_eq_one hc]

/-- The sum `T_p = Σ_{j<p} (-1)^j j! 6^{-j} φ_{3,4+j}` of Part I, Section 7, for `φ_{3,k} = phiThree k`. -/
noncomputable def sumT (p : ℕ) : ZMod p :=
  ∑ j ∈ range p, (-1) ^ j * (j ! : ZMod p) * ((6 : ZMod p)⁻¹) ^ j * (phiThree (4 + j) : ZMod p)

lemma sumT_eq (p : ℕ) [Fact p.Prime] (h6 : (6 : ZMod p) ≠ 0) :
    sumT p = ((∑ j ∈ range p, (-1) ^ j * (j ! : ℤ) * 6 ^ (p - 1 - j) * phiThree (4 + j) : ℤ) : ZMod p) := by
  have h := sum_inv_pow_eq h6 (fun j => (-1) ^ j * (j ! : ZMod p) * (phiThree (4 + j) : ZMod p))
  rw [sumT]
  push_cast
  calc _ = ∑ j ∈ range p, (-1) ^ j * (j ! : ZMod p) * (phiThree (4 + j) : ZMod p) * (6 : ZMod p)⁻¹ ^ j :=
        sum_congr rfl fun j _ => by ring
    _ = _ := h
    _ = _ := sum_congr rfl fun j _ => by ring

instance fact_prime_five : Fact (Nat.Prime 5) := ⟨by norm_num⟩
instance fact_prime_seven : Fact (Nat.Prime 7) := ⟨by norm_num⟩
instance fact_prime_eleven : Fact (Nat.Prime 11) := ⟨by norm_num⟩

/-! The integer and modular evaluations, checked by the kernel (`decide +kernel`). -/

lemma phiThree_sum_eight :
    ∑ j ∈ range (8 + 1), ((8 : ℕ).descFactorial j : ℤ) * 6 ^ (8 - j) * phiThree j = -1088640 := by
  decide +kernel

lemma phiThree_sum_ten :
    ∑ j ∈ range (10 + 1), ((10 : ℕ).descFactorial j : ℤ) * 6 ^ (10 - j) * phiThree j = -80123904 := by
  decide +kernel

lemma phiThree_sum_fourteen :
    ∑ j ∈ range (14 + 1), ((14 : ℕ).descFactorial j : ℤ) * 6 ^ (14 - j) * phiThree j = -1635820572672 := by
  decide +kernel

lemma sumT_five : sumT 5 = 4 := by
  rw [sumT_eq 5 (by decide +kernel)]; decide +kernel

lemma sumT_seven : sumT 7 = 0 := by
  rw [sumT_eq 7 (by decide +kernel)]; decide +kernel

lemma sumT_eleven : sumT 11 = 5 := by
  rw [sumT_eq 11 (by decide +kernel)]; decide +kernel

/-- **The table of Part I, Section 7** (`m = 3`), from `Φ_3 = (1 - 2z)(1 + 4z^3)/(1 + z)^4`: if `φ_{3,k} = phiThree k`
for all `k`, then `A_2(8, 1) = -1088640`, `A_2(10, 1) = -80123904`, `A_2(14, 1) = -1635820572672`, and
`D_8/5^3 ≡ 3 (mod 5)`, `D_10/7^3 ≡ 6 (mod 7)`, `D_14/11^3 ≡ 7 (mod 11)`; the sums `T_p` are `sumT_five`,
`sumT_seven`, `sumT_eleven`. -/
theorem table_three (O : BlockOrder (3 - 1 + 2)) (hΦ : ∀ k, phiCoeff O k = phiThree k) :
    (fullLayerPoly 2 8).eval 1 = -1088640 ∧ (fullLayerPoly 2 10).eval 1 = -80123904 ∧
      (fullLayerPoly 2 14).eval 1 = -1635820572672 ∧
      ((signedLatinCount 8 / (5 : ℤ) ^ 3 : ℤ) : ZMod 5) = 3 ∧
      ((signedLatinCount 10 / (7 : ℤ) ^ 3 : ℤ) : ZMod 7) = 6 ∧
      ((signedLatinCount 14 / (11 : ℤ) ^ 3 : ℤ) : ZMod 11) = 7 := by
  have hA : ∀ N, (fullLayerPoly 2 N).eval 1 =
      ∑ j ∈ range (N + 1), (N.descFactorial j : ℤ) * 6 ^ (N - j) * phiThree j := fun N => by
    rw [fullLayer_eq_sum_phiCoeff (k := 2) O even_two N]
    simp only [hΦ]
    rfl
  have hphi : phiCoeff O = phiThree := funext hΦ
  have hW : ∀ (p : ℕ) [Fact p.Prime], 3 < p →
      ((signedLatinCount (p + 3) / (p : ℤ) ^ 3 : ℤ) : ZMod p) =
        ((3 - 1)! : ZMod p) ^ 2 * ((wFunctional p 3 phiThree : ℤ) : ZMod p) := by
    intro p _ hp
    rw [criterion_from_moments (p := p) (m := 3) (by decide) le_rfl hp O 1 (by simp) (phiCoeff O)
      (fun k _ => by ring), hphi, Int.cast_one, div_one]
  refine ⟨by rw [hA]; exact phiThree_sum_eight, by rw [hA]; exact phiThree_sum_ten,
    by rw [hA]; exact phiThree_sum_fourteen, ?_, ?_, ?_⟩
  · exact (hW 5 (by norm_num)).trans (by decide +kernel)
  · exact (hW 7 (by norm_num)).trans (by decide +kernel)
  · exact (hW 11 (by norm_num)).trans (by decide +kernel)

end AlonTarsiPPlus
