/-
Copyright (c) 2026 Nils Juenemann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Nils Juenemann
-/
import AlonTarsiOrders.Janssen
import AlonTarsiPPlus.SmallCountsSeven
import AlonTarsiPPlus.CriterionSeven

/-!
# The ten orders `p + 7` (Theorem 1.1)

Theorem 1.1 of the paper: for the ten pairs `(p, n)`, `n = p + 7`,

| `n` | 120 | 146 | 188 | 206 | 218 | 248 | 290 | 300 | 324 | 344 |
|---|---|---|---|---|---|---|---|---|---|---|
| `p` | 113 | 139 | 181 | 199 | 211 | 241 | 283 | 293 | 317 | 337 |
| `W_p(P*) mod p` | 101 | 44 | 74 | 76 | 107 | 176 | 108 | 228 | 145 | 18 |
| `A(n)/p mod p` | 92 | 109 | 82 | 174 | 40 | 228 | 9 | 98 | 200 | 155 |
| `D_n/p^3 mod p` | 100 | 12 | 160 | 44 | 45 | 40 | 198 | 118 | 57 | 152 |

`D_n / p ^ 3` is an integer with the stated residue modulo `p`, hence `v_p(D_n) = 3` and the Alon-Tarsi conjecture
holds for `n`. Here `A(n) = A_6(n, 1)`.

The values `W_p(P*)` are computer-assisted (Appendix A) and are not derived here; neither is Theorem 3.11 (b).
Theorem 1.1 is formalised in two steps.

* From the residues of `A(n)/p`, the hypotheses `FullLayerResidue120`, ..., `FullLayerResidue344`
  (`A_6(n, 1) ≡ p r (mod p ^ 2)`), the ladder congruence (Part I, Proposition 2.1, [AT26, Corollary 7.3]) gives
  everything else: `alonTarsi_add_seven` (for a prime `p > 7`, `n = p + 7` and `A_6(n, 1) ≡ p r (mod p ^ 2)`, if
  `7 w ≡ 6! r (mod p)` and `p ∤ w`, then `p ^ 3` divides `D_n` exactly, `D_n / p ^ 3 ≡ w (mod p)`, `D_n ≠ 0`, and the
  Alon-Tarsi numbers `L_n^re - L_n^ro` and `L_n^e - L_n^o` are nonzero), `alonTarsi_120`, ..., `alonTarsi_344`,
  `alonTarsi_ten_orders`, and `unipotent_120` (`U_120 / 113 ≡ 98 (mod 113)`, not in the paper).
* The residues of `A(n)/p` come from Theorem 3.13: `fullLayer_modEq_of_wSeven` (for one prime) and
  `fullLayerResidues_of_wSeven` derive the ten hypotheses `FullLayerResidue<n>` from Theorem 3.11 (b) for `P`
  (`MomentIdentity`) and the ten values `W_p(P mod p)` of Section 4; `alonTarsi_ten_orders_of_wSeven` is Theorem 1.1
  in this form.

The section `PaperArithmetic` checks the printed numbers of Section 4 and Section A.4 against Theorem 3.13 and Part I,
Proposition 2.1, with `Z_4 = 3009871872000`: these are statements about the printed numbers only.
-/

namespace AlonTarsiPPlus

open Finset Polynomial AlonTarsiOrders DeterminantFormula
open scoped Nat

/-! ### The generic step -/

/-- `v_p(D) = 3` from `p ^ 3 ∣ D` and `p ^ 4 ∤ D`. -/
theorem padicValInt_eq_three {p : ℕ} [hp : Fact p.Prime] {D : ℤ} (h3 : (p : ℤ) ^ 3 ∣ D)
    (h4 : ¬ (p : ℤ) ^ 4 ∣ D) : padicValInt p D = 3 := by
  have hD : D ≠ 0 := fun h => h4 (h ▸ dvd_zero _)
  have a := (padicValInt_dvd_iff 3 D).1 h3
  have b : ¬ (D = 0 ∨ 4 ≤ padicValInt p D) := fun h => h4 ((padicValInt_dvd_iff 4 D).2 h)
  rcases a with a | a
  · exact absurd a hD
  · simp only [not_or, not_le] at b
    omega

/-- **The step from the residue of `A_6` to Theorem 1.1.** Let `p > 7` be prime, `n = p + 7`, and suppose
`A_6(n, 1) ≡ p r (mod p ^ 2)`. If `7 w ≡ 6! r (mod p)` and `p ∤ w`, then `p ^ 3` divides `D_n` exactly,
`v_p(D_n) = 3`, `D_n / p ^ 3 ≡ w (mod p)`, `D_n ≠ 0`, and the Alon-Tarsi conjecture holds for `n`:
`L_n^re - L_n^ro ≠ 0` and `L_n^e - L_n^o ≠ 0`. -/
theorem alonTarsi_add_seven {p n : ℕ} [hp : Fact p.Prime] (hp7 : 7 < p) (hn : n = p + 7) {r w : ℤ}
    (hA : (fullLayerPoly 6 n).eval 1 ≡ p * r [ZMOD (p : ℤ) ^ 2]) (hrw : 7 * w ≡ 720 * r [ZMOD p])
    (hw : ¬ (p : ℤ) ∣ w) :
    (p : ℤ) ^ 3 ∣ signedLatinCount n ∧ ¬ (p : ℤ) ^ 4 ∣ signedLatinCount n ∧
      padicValInt p (signedLatinCount n) = 3 ∧ signedLatinCount n / (p : ℤ) ^ 3 ≡ w [ZMOD p] ∧
      signedLatinCount n ≠ 0 ∧ alonTarsiNumber n ≠ 0 ∧ alonTarsiEvenOdd n ≠ 0 := by
  have : NeZero n := ⟨by omega⟩
  obtain ⟨B, V, W, hB, -, hW, -, h2⟩ := fullLayer_corollary hp.out (m := 7) (by decide) (by norm_num) hp7 hn
  have hp0 : (p : ℤ) ≠ 0 := Nat.cast_ne_zero.2 hp.out.ne_zero
  -- `B ≡ r (mod p)`
  rw [hB] at hA
  obtain ⟨s, hs⟩ := hA.symm.dvd
  have hBr : B - r = p * s := mul_left_cancel₀ hp0 (by linear_combination hs)
  have hBr' := congrArg (Int.cast : ℤ → ZMod p) hBr
  push_cast at hBr'
  rw [ZMod.natCast_self, zero_mul, sub_eq_zero] at hBr'
  -- `7 W ≡ 720 r ≡ 7 w (mod p)`, and `7` is a unit
  have h7 : (7 : ZMod p) ≠ 0 := by
    have := (ZMod.natCast_eq_zero_iff 7 p).not.2 (fun h => absurd (Nat.le_of_dvd (by norm_num) h) (by omega))
    exact_mod_cast this
  have hrw' := (ZMod.intCast_eq_intCast_iff _ _ p).2 hrw
  push_cast at hrw'
  have hWw : (W : ZMod p) = w := by
    apply mul_left_cancel₀ h7
    rw [hrw']
    have : (7 : ZMod p) = ((7 : ℕ) : ZMod p) := by norm_num
    rw [this, h2, hBr']
    norm_num [Nat.factorial]
  have hw0 : (W : ZMod p) ≠ 0 := by
    rw [hWw]
    exact fun h => hw ((ZMod.intCast_zmod_eq_zero_iff_dvd w p).1 h)
  obtain ⟨h3, h4, h6⟩ := exact_prime_cube_of_ne_zero hp.out hW hw0
  have hdiv : signedLatinCount n / (p : ℤ) ^ 3 = W := by
    rw [hW]
    exact Int.mul_ediv_cancel_left _ (pow_ne_zero 3 hp0)
  refine ⟨h3, h4, padicValInt_eq_three h3 h4, ?_, h6, by rwa [← ldf_signedLatinCount_eq_alonTarsi],
    (alonTarsiEvenOdd_ne_zero_iff n).2 h6⟩
  rw [hdiv]
  exact (ZMod.intCast_eq_intCast_iff W w p).1 hWw

/-! ### The computed residues -/

/-- The computed residue for `n = 120 = 113 + 7`: `A_6(120, 1) ≡ 113 · 92 (mod 113 ^ 2)`. -/
def FullLayerResidue120 : Prop := (fullLayerPoly 6 120).eval 1 ≡ 113 * 92 [ZMOD 113 ^ 2]

/-- The computed residue for `n = 146 = 139 + 7`: `A_6(146, 1) ≡ 139 · 109 (mod 139 ^ 2)`. -/
def FullLayerResidue146 : Prop := (fullLayerPoly 6 146).eval 1 ≡ 139 * 109 [ZMOD 139 ^ 2]

/-- The computed residue for `n = 188 = 181 + 7`: `A_6(188, 1) ≡ 181 · 82 (mod 181 ^ 2)`. -/
def FullLayerResidue188 : Prop := (fullLayerPoly 6 188).eval 1 ≡ 181 * 82 [ZMOD 181 ^ 2]

/-- The computed residue for `n = 206 = 199 + 7`: `A_6(206, 1) ≡ 199 · 174 (mod 199 ^ 2)`. -/
def FullLayerResidue206 : Prop := (fullLayerPoly 6 206).eval 1 ≡ 199 * 174 [ZMOD 199 ^ 2]

/-- The computed residue for `n = 218 = 211 + 7`: `A_6(218, 1) ≡ 211 · 40 (mod 211 ^ 2)`. -/
def FullLayerResidue218 : Prop := (fullLayerPoly 6 218).eval 1 ≡ 211 * 40 [ZMOD 211 ^ 2]

/-- The computed residue for `n = 248 = 241 + 7`: `A_6(248, 1) ≡ 241 · 228 (mod 241 ^ 2)`. -/
def FullLayerResidue248 : Prop := (fullLayerPoly 6 248).eval 1 ≡ 241 * 228 [ZMOD 241 ^ 2]

/-- The computed residue for `n = 290 = 283 + 7`: `A_6(290, 1) ≡ 283 · 9 (mod 283 ^ 2)`. -/
def FullLayerResidue290 : Prop := (fullLayerPoly 6 290).eval 1 ≡ 283 * 9 [ZMOD 283 ^ 2]

/-- The computed residue for `n = 300 = 293 + 7`: `A_6(300, 1) ≡ 293 · 98 (mod 293 ^ 2)`. -/
def FullLayerResidue300 : Prop := (fullLayerPoly 6 300).eval 1 ≡ 293 * 98 [ZMOD 293 ^ 2]

/-- The computed residue for `n = 324 = 317 + 7`: `A_6(324, 1) ≡ 317 · 200 (mod 317 ^ 2)`. -/
def FullLayerResidue324 : Prop := (fullLayerPoly 6 324).eval 1 ≡ 317 * 200 [ZMOD 317 ^ 2]

/-- The computed residue for `n = 344 = 337 + 7`: `A_6(344, 1) ≡ 337 · 155 (mod 337 ^ 2)`. -/
def FullLayerResidue344 : Prop := (fullLayerPoly 6 344).eval 1 ≡ 337 * 155 [ZMOD 337 ^ 2]

/-! ### Theorem 1.1, one order at a time -/

/-- The conclusion of Theorem 1.1 for one pair `(p, n)` and the residue `w` of `D_n / p ^ 3`. -/
def AlonTarsiConclusion (p n : ℕ) (w : ℤ) : Prop :=
  (p : ℤ) ^ 3 ∣ signedLatinCount n ∧ ¬ (p : ℤ) ^ 4 ∣ signedLatinCount n ∧
    padicValInt p (signedLatinCount n) = 3 ∧ signedLatinCount n / (p : ℤ) ^ 3 ≡ w [ZMOD p] ∧
    signedLatinCount n ≠ 0 ∧ alonTarsiNumber n ≠ 0 ∧ alonTarsiEvenOdd n ≠ 0

/-- Theorem 1.1 for one pair, from the residue `r` of `A_6(n, 1) / p`: the hypotheses `7 w ≡ 6! r` and `p ∤ w` are
checked by computation. -/
theorem alonTarsiConclusion_of_residue (p n : ℕ) [Fact p.Prime] (hp7 : 7 < p) (hn : n = p + 7) (r w : ℤ)
    (hrw : (7 * w - 720 * r) % p = 0) (hw : w % p ≠ 0)
    (hA : (fullLayerPoly 6 n).eval 1 ≡ p * r [ZMOD (p : ℤ) ^ 2]) : AlonTarsiConclusion p n w :=
  alonTarsi_add_seven hp7 hn hA (Int.modEq_iff_dvd.2 (Int.dvd_of_emod_eq_zero hrw)).symm
    (fun h => hw (Int.emod_eq_zero_of_dvd h))

instance fact_prime_139 : Fact (Nat.Prime 139) := ⟨by norm_num⟩
instance fact_prime_181 : Fact (Nat.Prime 181) := ⟨by norm_num⟩
instance fact_prime_199 : Fact (Nat.Prime 199) := ⟨by norm_num⟩
instance fact_prime_211 : Fact (Nat.Prime 211) := ⟨by norm_num⟩
instance fact_prime_241 : Fact (Nat.Prime 241) := ⟨by norm_num⟩
instance fact_prime_283 : Fact (Nat.Prime 283) := ⟨by norm_num⟩
instance fact_prime_293 : Fact (Nat.Prime 293) := ⟨by norm_num⟩
instance fact_prime_317 : Fact (Nat.Prime 317) := ⟨by norm_num⟩
instance fact_prime_337 : Fact (Nat.Prime 337) := ⟨by norm_num⟩

/-- **Theorem 1.1**, `n = 120`, `p = 113`, given `FullLayerResidue120`: `113 ^ 3` divides `D_120` exactly,
`v_113(D_120) = 3`, `D_120 / 113 ^ 3 ≡ 100 (mod 113)`, `D_120 ≠ 0`, and the Alon-Tarsi conjecture holds for `120`. -/
theorem alonTarsi_120 (hA : FullLayerResidue120) : AlonTarsiConclusion 113 120 100 :=
  alonTarsiConclusion_of_residue 113 120 (by norm_num) rfl 92 100 (by norm_num) (by norm_num)
    (by exact_mod_cast hA)

/-- **Theorem 1.1**, `n = 146`, `p = 139`: `D_146 / 139 ^ 3 ≡ 12 (mod 139)`, given `FullLayerResidue146`. -/
theorem alonTarsi_146 (hA : FullLayerResidue146) : AlonTarsiConclusion 139 146 12 :=
  alonTarsiConclusion_of_residue 139 146 (by norm_num) rfl 109 12 (by norm_num) (by norm_num)
    (by exact_mod_cast hA)

/-- **Theorem 1.1**, `n = 188`, `p = 181`: `D_188 / 181 ^ 3 ≡ 160 (mod 181)`, given `FullLayerResidue188`. -/
theorem alonTarsi_188 (hA : FullLayerResidue188) : AlonTarsiConclusion 181 188 160 :=
  alonTarsiConclusion_of_residue 181 188 (by norm_num) rfl 82 160 (by norm_num) (by norm_num)
    (by exact_mod_cast hA)

/-- **Theorem 1.1**, `n = 206`, `p = 199`: `D_206 / 199 ^ 3 ≡ 44 (mod 199)`, given `FullLayerResidue206`. -/
theorem alonTarsi_206 (hA : FullLayerResidue206) : AlonTarsiConclusion 199 206 44 :=
  alonTarsiConclusion_of_residue 199 206 (by norm_num) rfl 174 44 (by norm_num) (by norm_num)
    (by exact_mod_cast hA)

/-- **Theorem 1.1**, `n = 218`, `p = 211`: `D_218 / 211 ^ 3 ≡ 45 (mod 211)`, given `FullLayerResidue218`. -/
theorem alonTarsi_218 (hA : FullLayerResidue218) : AlonTarsiConclusion 211 218 45 :=
  alonTarsiConclusion_of_residue 211 218 (by norm_num) rfl 40 45 (by norm_num) (by norm_num)
    (by exact_mod_cast hA)

/-- **Theorem 1.1**, `n = 248`, `p = 241`: `D_248 / 241 ^ 3 ≡ 40 (mod 241)`, given `FullLayerResidue248`. -/
theorem alonTarsi_248 (hA : FullLayerResidue248) : AlonTarsiConclusion 241 248 40 :=
  alonTarsiConclusion_of_residue 241 248 (by norm_num) rfl 228 40 (by norm_num) (by norm_num)
    (by exact_mod_cast hA)

/-- **Theorem 1.1**, `n = 290`, `p = 283`: `D_290 / 283 ^ 3 ≡ 198 (mod 283)`, given `FullLayerResidue290`. -/
theorem alonTarsi_290 (hA : FullLayerResidue290) : AlonTarsiConclusion 283 290 198 :=
  alonTarsiConclusion_of_residue 283 290 (by norm_num) rfl 9 198 (by norm_num) (by norm_num)
    (by exact_mod_cast hA)

/-- **Theorem 1.1**, `n = 300`, `p = 293`: `D_300 / 293 ^ 3 ≡ 118 (mod 293)`, given `FullLayerResidue300`. -/
theorem alonTarsi_300 (hA : FullLayerResidue300) : AlonTarsiConclusion 293 300 118 :=
  alonTarsiConclusion_of_residue 293 300 (by norm_num) rfl 98 118 (by norm_num) (by norm_num)
    (by exact_mod_cast hA)

/-- **Theorem 1.1**, `n = 324`, `p = 317`: `D_324 / 317 ^ 3 ≡ 57 (mod 317)`, given `FullLayerResidue324`. -/
theorem alonTarsi_324 (hA : FullLayerResidue324) : AlonTarsiConclusion 317 324 57 :=
  alonTarsiConclusion_of_residue 317 324 (by norm_num) rfl 200 57 (by norm_num) (by norm_num)
    (by exact_mod_cast hA)

/-- **Theorem 1.1**, `n = 344`, `p = 337`: `D_344 / 337 ^ 3 ≡ 152 (mod 337)`, given `FullLayerResidue344`. -/
theorem alonTarsi_344 (hA : FullLayerResidue344) : AlonTarsiConclusion 337 344 152 :=
  alonTarsiConclusion_of_residue 337 344 (by norm_num) rfl 155 152 (by norm_num) (by norm_num)
    (by exact_mod_cast hA)

/-- **Theorem 1.1**, all ten orders at once: given the ten computed residues, `D_n ≠ 0` and the Alon-Tarsi
conjecture holds for `n = 120, 146, 188, 206, 218, 248, 290, 300, 324, 344`. -/
theorem alonTarsi_ten_orders (h120 : FullLayerResidue120) (h146 : FullLayerResidue146)
    (h188 : FullLayerResidue188) (h206 : FullLayerResidue206) (h218 : FullLayerResidue218)
    (h248 : FullLayerResidue248) (h290 : FullLayerResidue290) (h300 : FullLayerResidue300)
    (h324 : FullLayerResidue324) (h344 : FullLayerResidue344) :
    ∀ n ∈ ({120, 146, 188, 206, 218, 248, 290, 300, 324, 344} : Finset ℕ),
      signedLatinCount n ≠ 0 ∧ alonTarsiNumber n ≠ 0 ∧ alonTarsiEvenOdd n ≠ 0 := by
  intro n hn
  simp only [mem_insert, mem_singleton] at hn
  rcases hn with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact (alonTarsi_120 h120).2.2.2.2
  · exact (alonTarsi_146 h146).2.2.2.2
  · exact (alonTarsi_188 h188).2.2.2.2
  · exact (alonTarsi_206 h206).2.2.2.2
  · exact (alonTarsi_218 h218).2.2.2.2
  · exact (alonTarsi_248 h248).2.2.2.2
  · exact (alonTarsi_290 h290).2.2.2.2
  · exact (alonTarsi_300 h300).2.2.2.2
  · exact (alonTarsi_324 h324).2.2.2.2
  · exact (alonTarsi_344 h344).2.2.2.2

/-- Not in the paper: `U_120 / 113 ≡ 98 (mod 113)`, given `FullLayerResidue120`. -/
theorem unipotent_120 (hA : FullLayerResidue120) :
    (113 : ℤ) ∣ unipotentSignedCount 120 ∧ unipotentSignedCount 120 / 113 ≡ 98 [ZMOD 113] := by
  obtain ⟨-, h2, -, -, h5⟩ := ladder_congruence (p := 113) (n := 120) (by norm_num) rfl
  push_cast at h2 h5
  refine ⟨h2, ?_⟩
  obtain ⟨s, hs⟩ := (show (fullLayerPoly 6 120).eval 1 ≡ 113 * 92 [ZMOD 113 ^ 2] from hA).symm.dvd
  have hq : (fullLayerPoly 6 120).eval 1 / 113 = 92 + 113 * s := by
    rw [show (fullLayerPoly 6 120).eval 1 = 113 * (92 + 113 * s) by linear_combination hs]
    exact Int.mul_ediv_cancel_left _ (by norm_num)
  rw [hq] at h5
  have key : ((unipotentSignedCount 120 / 113 : ℤ) : ZMod 113) = ((98 : ℤ) : ZMod 113) := by
    rw [h5]
    push_cast
    rw [show (113 : ZMod 113) = 0 from rfl, zero_mul, add_zero, div_eq_iff (by decide)]
    decide
  exact_mod_cast (ZMod.intCast_eq_intCast_iff _ _ 113).1 key

/-! ### The residues of `A(n)/p` from Theorem 3.13 -/

/-- **From `W_p` to the residue of `A(p + 7)/p`** (Theorem 3.13). Let `p > 7` be prime and let `P` have integer
coefficients with `[z^k] H_P = Z_4 φ_{7,k}` for `k ≤ p + 7` (Theorem 3.11 (b) for `P = P*`). If `W_p(P mod p) = W`
and `Z_4 r ≡ 5040 W (mod p)`, then `A_6(p + 7, 1) ≡ p r (mod p ^ 2)`. -/
theorem fullLayer_modEq_of_wSeven {p : ℕ} [hp : Fact p.Prime] (hp7 : 7 < p) (O : BlockOrder 8)
    (P : ChargeMonomial →₀ ℤ)
    (hP : ∀ k ≤ p + 7,
      PowerSeries.coeff k (momentHPoly (castP ℚ P)) = (normalisingConstant 4 : ℚ) * phiCoeff O k)
    {r W : ℤ} (hW : wSeven (ZMod p) p (castP (ZMod p) P) = W)
    (hrW : (3009871872000 * r - 5040 * W) % p = 0) :
    (fullLayerPoly 6 (p + 7)).eval 1 ≡ p * r [ZMOD (p : ℤ) ^ 2] := by
  obtain ⟨-, -, ⟨B, hB⟩, hA, -⟩ := criterion_seven hp7 O P hP
  have hp0 : (p : ℤ) ≠ 0 := Nat.cast_ne_zero.2 hp.out.ne_zero
  have hBdiv : (fullLayerPoly 6 (p + 7)).eval 1 / p = B := by
    rw [hB]
    exact Int.mul_ediv_cancel_left _ hp0
  rw [hBdiv, hW, normalisingConstant_four] at hA
  push_cast at hA
  have hZ : (3009871872000 : ZMod p) ≠ 0 := by
    have h := prime_not_dvd_normalisingConstant_four hp.out hp7
    rw [normalisingConstant_four] at h
    intro h0
    exact h ((ZMod.intCast_zmod_eq_zero_iff_dvd _ p).1 (by exact_mod_cast h0))
  have hr : (3009871872000 * (r : ZMod p) - 5040 * (W : ZMod p)) = 0 := by
    have := (ZMod.intCast_zmod_eq_zero_iff_dvd _ p).2 (Int.dvd_of_emod_eq_zero hrW)
    push_cast at this
    exact this
  have hBr : ((B - r : ℤ) : ZMod p) = 0 := by
    push_cast
    rw [hA]
    have e : 7 * 720 / (3009871872000 : ZMod p) * W - r =
        -(3009871872000 * (r : ZMod p) - 5040 * (W : ZMod p)) / 3009871872000 := by
      field_simp
      ring
    rw [e, hr, neg_zero, zero_div]
  obtain ⟨s, hs⟩ := (ZMod.intCast_zmod_eq_zero_iff_dvd _ p).1 hBr
  rw [Int.modEq_iff_dvd]
  exact ⟨-s, by rw [hB]; linear_combination (-(p : ℤ)) * hs⟩

/-- **Theorem 1.1**, the residues: the ten hypotheses `FullLayerResidue<n>` follow from Theorem 3.11 (b) for `P`
(`MomentIdentity`, not formalised) and the ten values `W_p(P mod p)` of Section 4, by Theorem 3.13. -/
theorem fullLayerResidues_of_wSeven (O : BlockOrder 8) (P : ChargeMonomial →₀ ℤ) (hP : MomentIdentity O P)
    (h113 : wSeven (ZMod 113) 113 (castP (ZMod 113) P) = 101)
    (h139 : wSeven (ZMod 139) 139 (castP (ZMod 139) P) = 44)
    (h181 : wSeven (ZMod 181) 181 (castP (ZMod 181) P) = 74)
    (h199 : wSeven (ZMod 199) 199 (castP (ZMod 199) P) = 76)
    (h211 : wSeven (ZMod 211) 211 (castP (ZMod 211) P) = 107)
    (h241 : wSeven (ZMod 241) 241 (castP (ZMod 241) P) = 176)
    (h283 : wSeven (ZMod 283) 283 (castP (ZMod 283) P) = 108)
    (h293 : wSeven (ZMod 293) 293 (castP (ZMod 293) P) = 228)
    (h317 : wSeven (ZMod 317) 317 (castP (ZMod 317) P) = 145)
    (h337 : wSeven (ZMod 337) 337 (castP (ZMod 337) P) = 18) :
    FullLayerResidue120 ∧ FullLayerResidue146 ∧ FullLayerResidue188 ∧ FullLayerResidue206 ∧
      FullLayerResidue218 ∧ FullLayerResidue248 ∧ FullLayerResidue290 ∧ FullLayerResidue300 ∧
      FullLayerResidue324 ∧ FullLayerResidue344 := by
  have key : ∀ (p : ℕ) [Fact p.Prime], 7 < p → ∀ r W : ℤ, wSeven (ZMod p) p (castP (ZMod p) P) = W →
      (3009871872000 * r - 5040 * W) % p = 0 → (fullLayerPoly 6 (p + 7)).eval 1 ≡ p * r [ZMOD (p : ℤ) ^ 2] :=
    fun p _ hp7 r W hW hrW => fullLayer_modEq_of_wSeven hp7 O P (fun k _ => hP k) hW hrW
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact_mod_cast key 113 (by norm_num) 92 101 (by rw [h113]; norm_num) (by norm_num)
  · exact_mod_cast key 139 (by norm_num) 109 44 (by rw [h139]; norm_num) (by norm_num)
  · exact_mod_cast key 181 (by norm_num) 82 74 (by rw [h181]; norm_num) (by norm_num)
  · exact_mod_cast key 199 (by norm_num) 174 76 (by rw [h199]; norm_num) (by norm_num)
  · exact_mod_cast key 211 (by norm_num) 40 107 (by rw [h211]; norm_num) (by norm_num)
  · exact_mod_cast key 241 (by norm_num) 228 176 (by rw [h241]; norm_num) (by norm_num)
  · exact_mod_cast key 283 (by norm_num) 9 108 (by rw [h283]; norm_num) (by norm_num)
  · exact_mod_cast key 293 (by norm_num) 98 228 (by rw [h293]; norm_num) (by norm_num)
  · exact_mod_cast key 317 (by norm_num) 200 145 (by rw [h317]; norm_num) (by norm_num)
  · exact_mod_cast key 337 (by norm_num) 155 18 (by rw [h337]; norm_num) (by norm_num)

/-- **Theorem 1.1** from Theorem 3.11 (b) for `P` (`MomentIdentity`, not formalised) and the ten values
`W_p(P mod p)` of Section 4 (computed in Appendix A): for each pair, `p ^ 3` divides `D_n` exactly,
`D_n / p ^ 3` has the residue of the table, `D_n ≠ 0`, and the Alon-Tarsi conjecture holds for `n`. -/
theorem alonTarsi_ten_orders_of_wSeven (O : BlockOrder 8) (P : ChargeMonomial →₀ ℤ) (hP : MomentIdentity O P)
    (h113 : wSeven (ZMod 113) 113 (castP (ZMod 113) P) = 101)
    (h139 : wSeven (ZMod 139) 139 (castP (ZMod 139) P) = 44)
    (h181 : wSeven (ZMod 181) 181 (castP (ZMod 181) P) = 74)
    (h199 : wSeven (ZMod 199) 199 (castP (ZMod 199) P) = 76)
    (h211 : wSeven (ZMod 211) 211 (castP (ZMod 211) P) = 107)
    (h241 : wSeven (ZMod 241) 241 (castP (ZMod 241) P) = 176)
    (h283 : wSeven (ZMod 283) 283 (castP (ZMod 283) P) = 108)
    (h293 : wSeven (ZMod 293) 293 (castP (ZMod 293) P) = 228)
    (h317 : wSeven (ZMod 317) 317 (castP (ZMod 317) P) = 145)
    (h337 : wSeven (ZMod 337) 337 (castP (ZMod 337) P) = 18) :
    AlonTarsiConclusion 113 120 100 ∧ AlonTarsiConclusion 139 146 12 ∧ AlonTarsiConclusion 181 188 160 ∧
      AlonTarsiConclusion 199 206 44 ∧ AlonTarsiConclusion 211 218 45 ∧ AlonTarsiConclusion 241 248 40 ∧
      AlonTarsiConclusion 283 290 198 ∧ AlonTarsiConclusion 293 300 118 ∧ AlonTarsiConclusion 317 324 57 ∧
      AlonTarsiConclusion 337 344 152 := by
  obtain ⟨a1, a2, a3, a4, a5, a6, a7, a8, a9, a10⟩ :=
    fullLayerResidues_of_wSeven O P hP h113 h139 h181 h199 h211 h241 h283 h293 h317 h337
  exact ⟨alonTarsi_120 a1, alonTarsi_146 a2, alonTarsi_188 a3, alonTarsi_206 a4, alonTarsi_218 a5,
    alonTarsi_248 a6, alonTarsi_290 a7, alonTarsi_300 a8, alonTarsi_324 a9, alonTarsi_344 a10⟩

/-! ### The arithmetic of Section 4 and Section A.4 -/

section PaperArithmetic

/-- `Z_4 = ∏_{j=1}^{4} (2j)! (2j-2)! / 2 = 3009871872000` (Part I, Lemma 4.3 for `r = 4`, arithmetic only; the value
of `normalisingConstant 4` is `normalisingConstant_four`). -/
theorem normalisingConstant_four_value :
    ∏ j ∈ Finset.Icc 1 4, (2 * j)! * (2 * j - 2)! / 2 = 3009871872000 := by
  decide

/-- The printed data of one prime: `p`, the residues `r` of `A(n)/p` (as in `FullLayerResidue<n>`) and `w` of
`D_n/p^3`, the value `W = W_p(P*) mod p` of Section 4 and the sector values `ρ_0, ..., ρ_7` of Section A.4.3.
`Consistent` checks, modulo `p`: `Σ ρ_d ≡ W` ((A.5)), `Z_4 w ≡ 720^2 W` and `Z_4 r ≡ 7 · 720 W` (Theorem 3.13),
`7 w ≡ 6! r` (Part I, Proposition 2.1) and `w ≢ 0`. -/
def Consistent (p r w W : ℤ) (ρ : List ℤ) : Prop :=
  (ρ.sum - W) % p = 0 ∧ (3009871872000 * w - 720 ^ 2 * W) % p = 0 ∧
    (3009871872000 * r - 7 * 720 * W) % p = 0 ∧ (7 * w - 720 * r) % p = 0 ∧ w % p ≠ 0

instance (p r w W : ℤ) (ρ : List ℤ) : Decidable (Consistent p r w W ρ) := by
  unfold Consistent; infer_instance

/-- The ten rows of the tables of Section 4 and Section A.4.3 are consistent with Theorem 3.13, with (A.5) and with
Part I, Proposition 2.1; the residues `r` are those of `FullLayerResidue120`, ..., `FullLayerResidue344`. -/
theorem table_consistent :
    Consistent 113 92 100 101 [26, 15, 62, 20, 22, 60, 2, 7] ∧
    Consistent 139 109 12 44 [59, 135, 23, 88, 50, 30, 137, 78] ∧
    Consistent 181 82 160 74 [71, 104, 65, 165, 150, 9, 136, 98] ∧
    Consistent 199 174 44 76 [180, 29, 7, 94, 39, 101, 183, 40] ∧
    Consistent 211 40 45 107 [157, 175, 155, 163, 198, 74, 153, 87] ∧
    Consistent 241 228 40 176 [229, 181, 214, 188, 6, 139, 23, 160] ∧
    Consistent 283 9 198 108 [42, 66, 118, 0, 87, 191, 107, 63] ∧
    Consistent 293 98 118 228 [82, 259, 260, 282, 41, 163, 20, 0] ∧
    Consistent 317 200 57 145 [41, 198, 45, 168, 100, 34, 275, 235] ∧
    Consistent 337 155 152 18 [79, 81, 135, 302, 111, 209, 142, 307] := by
  decide

/-- The arithmetic in the proof of Theorem 1.1 for `p = 113` (Section 4), as integer congruences modulo `113`:
`Z_4 ≡ 55`, `720^2 ≡ 69`, `720^2/Z_4 ≡ 67` (`67 · 55 ≡ 69`), `67 · 101 ≡ 100`; the sector sum
`26 + 15 + 62 + 20 + 22 + 60 + 2 + 7 = 214 ≡ 101` of Section A.4.3; and `A(120)/113 ≡ 7 · 720 · 101/Z_4 ≡ 92`. -/
theorem arithmetic_113 :
    (3009871872000 : ℤ) % 113 = 55 ∧ (720 ^ 2 : ℤ) % 113 = 69 ∧ (67 * 55 : ℤ) % 113 = 69 ∧
      (67 * 101 : ℤ) % 113 = 100 ∧ (26 + 15 + 62 + 20 + 22 + 60 + 2 + 7 : ℤ) = 214 ∧ (214 : ℤ) % 113 = 101 ∧
      (92 * 55 - 7 * 720 * 101 : ℤ) % 113 = 0 := by
  decide

/-- Control (a) of Section A.4.4: modulo `113`, `S_0(P*) = Z_4 ≡ 55` and `S_8(P*) = -7 Z_4 D_8 ≡ 95`, where
`D_8 = 8! 7! U_8` with `U_8 = 6210846720`. -/
theorem smallCases_113 :
    (3009871872000 : ℤ) % 113 = 55 ∧ 8 ! = 40320 ∧ 7 ! = 5040 ∧
      (-7 * 3009871872000 * (40320 * 5040 * 6210846720) : ℤ) % 113 = 95 := by
  decide

end PaperArithmetic

end AlonTarsiPPlus
