/-
Copyright (c) 2026 Nils Juenemann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Nils Juenemann
-/
import AlonTarsiPPlus.MomentSum
import AlonTarsiPPlus.SmallCountsSeven
import AlonTarsiPPlus.NormalisingConstant

/-!
# The criterion for `p + 7` (Theorem 3.13)

A charge-balanced polynomial with coefficients in a commutative ring `R` is a finitely supported
`P : ChargeMonomial →₀ R`, a combination of the monomials `μ = t^a u^b T^{|a-b|} λ^α`; `castP R P` is the image of an
integer `P`, for instance `P mod p` for `R = ℤ/p`.

* `hCoeffLin R k`: `P ↦ [z^k] H_P`, the `R`-linear extension of the integer coefficients of the `H_μ`
  (Lemma 3.12 (b)); `hCoeffLin_rat`: for rational `P` it is the coefficient of the series `H_P` of (3.8).
* `wSeven R p P` ((3.11)): `W_p(P) = Σ_{j<p} (-1)^j j! 5040^{p-1-j} [z^{8+j}] H_P - (5040^7/7) [z^0] H_P`;
  `wSeven_rat`: for rational `P` this is (3.11) with the series `H_P` of (3.8).
* `wSeven_map`, `wSeven_congr` (**Theorem 3.13**, first statement): the weights of (3.11) and the coefficients of the
  `H_μ` are integers, so `W_p` commutes with every ring homomorphism. For `P` with coefficients in the `p`-adic
  integers `ℤ_[p]` (which contain `ℤ_(p)`), `W_p(P)` lies in `ℤ_[p]` and `W_p(P) mod p` depends only on `P mod p`.
* `criterion_seven` (**Theorem 3.13**, the congruences): let `p > 7` be prime and let `P` have integer coefficients and
  satisfy `[z^k] H_P = Z_4 φ_{7,k}` for `k ≤ p + 7`, where `φ_{7,k}` are the coefficients of `Φ_7` (Part I, Lemma 2.5);
  for `P = P*` this is Theorem 3.11 (b), which is not formalised and enters as a hypothesis. Then
  `D_{p+7}/p^3 ≡ 720^2 W_p(P)/Z_4` and `A(p + 7)/p ≡ 7 · 720 W_p(P)/Z_4 (mod p)`, with `W_p(P) mod p` evaluated on
  `P mod p`; if it is not `0`, then `v_p(D_{p+7}) = 3` and the Alon-Tarsi conjecture holds for `p + 7`. The proof is
  Part I, Theorem 6.3 (`criterion_from_moments`), applied to the coefficient sequence of `H_P`, and Part I,
  Proposition 2.1 (`ladder_congruence`).
* `MomentIdentity O P`: the hypothesis `[z^k] H_P = Z_4 φ_{7,k}` for all `k`, i.e. Theorem 3.11 (b) for `P`.
-/

namespace AlonTarsiPPlus

open Finset AlonTarsiOrders DeterminantFormula
open scoped Nat

/-! ### The coefficients of `H_P` -/

/-- The image of a charge-balanced polynomial with integer coefficients in `R` (for `R = ℤ/p`: `P mod p`). -/
noncomputable abbrev castP (R : Type*) [CommRing R] (P : ChargeMonomial →₀ ℤ) : ChargeMonomial →₀ R :=
  P.mapRange (Int.castRingHom R) (map_zero _)

/-- `[z^k] H_P` for a charge-balanced polynomial `P` with coefficients in `R`: the `R`-linear extension of the integer
coefficients `[z^k] H_μ` of Lemma 3.12 (b). -/
noncomputable def hCoeffLin (R : Type*) [CommRing R] (k : ℕ) : (ChargeMonomial →₀ R) →ₗ[R] R :=
  Finsupp.linearCombination R fun μ => (hInt μ.1 μ.2.1 μ.2.2 k : R)

theorem hCoeffLin_apply (R : Type*) [CommRing R] (k : ℕ) (P : ChargeMonomial →₀ R) :
    hCoeffLin R k P = P.sum fun μ c => c * (hInt μ.1 μ.2.1 μ.2.2 k : R) := by
  simp [hCoeffLin, Finsupp.linearCombination_apply, smul_eq_mul]

/-- For rational `P`, `hCoeffLin ℚ k P` is the coefficient of `z^k` in the series `H_P` of (3.8). -/
theorem hCoeffLin_rat (k : ℕ) (P : ChargeMonomial →₀ ℚ) :
    hCoeffLin ℚ k P = PowerSeries.coeff k (momentHPoly P) := by
  rw [hCoeffLin_apply, momentHPoly_eq_sum, Finsupp.sum, Finsupp.sum, map_sum]
  refine sum_congr rfl fun μ _ => ?_
  rw [PowerSeries.coeff_smul, coeff_momentH_eq_hInt, smul_eq_mul]

theorem map_hCoeffLin {R S : Type*} [CommRing R] [CommRing S] (f : R →+* S) (k : ℕ) (P : ChargeMonomial →₀ R) :
    f (hCoeffLin R k P) = hCoeffLin S k (P.mapRange f (map_zero f)) := by
  rw [hCoeffLin_apply, hCoeffLin_apply, Finsupp.sum_mapRange_index (fun _ => zero_mul _), map_finsuppSum]
  simp only [map_mul, map_intCast]

/-! ### The functional `W_p` -/

/-- The weights of (3.11) applied to a coefficient sequence `h(k) = [z^k] H`:
`Σ_{j<p} (-1)^j j! 5040^{p-1-j} h(8 + j) - (5040^7/7) h(0)`. -/
def wSeq {R : Type*} [CommRing R] (p : ℕ) (h : ℕ → R) : R :=
  ∑ j ∈ range p, (-1) ^ j * (j ! : R) * (5040 : R) ^ (p - 1 - j) * h (8 + j) - ((5040 ^ 7 / 7 : ℕ) : R) * h 0

theorem map_wSeq {R S : Type*} [CommRing R] [CommRing S] (f : R →+* S) (p : ℕ) (h : ℕ → R) :
    f (wSeq p h) = wSeq p (fun k => f (h k)) := by
  simp [wSeq, map_sum, map_sub, map_mul, map_pow, map_neg, map_one, map_natCast, map_ofNat]

/-- (3.11): `W_p(P) = Σ_{j<p} (-1)^j j! 5040^{p-1-j} [z^{8+j}] H_P - (5040^7/7) [z^0] H_P` for a charge-balanced
polynomial `P` with coefficients in `R`. -/
noncomputable def wSeven (R : Type*) [CommRing R] (p : ℕ) (P : ChargeMonomial →₀ R) : R :=
  wSeq p fun k => hCoeffLin R k P

/-- (3.11) for rational `P`, with the series `H_P` of (3.8). -/
theorem wSeven_rat (p : ℕ) (P : ChargeMonomial →₀ ℚ) :
    wSeven ℚ p P = ∑ j ∈ range p, (-1) ^ j * (j ! : ℚ) * 5040 ^ (p - 1 - j) *
        PowerSeries.coeff (8 + j) (momentHPoly P) -
      ((5040 ^ 7 / 7 : ℕ) : ℚ) * PowerSeries.coeff 0 (momentHPoly P) := by
  simp only [wSeven, wSeq, hCoeffLin_rat]

/-- **Theorem 3.13**, first statement: `W_p` commutes with ring homomorphisms, since its weights and the coefficients of
the `H_μ` are integers (Lemma 3.12 (b)). -/
theorem wSeven_map {R S : Type*} [CommRing R] [CommRing S] (f : R →+* S) (p : ℕ) (P : ChargeMonomial →₀ R) :
    f (wSeven R p P) = wSeven S p (P.mapRange f (map_zero f)) := by
  rw [wSeven, map_wSeq]
  simp only [wSeven, map_hCoeffLin]

/-- **Theorem 3.13**, first statement: for `P`, `Q` with coefficients in `ℤ_[p]` (which contains `ℤ_(p)`) and
`P ≡ Q (mod p)`, `W_p(P) ≡ W_p(Q) (mod p)`. -/
theorem wSeven_congr {p : ℕ} [Fact p.Prime] (P Q : ChargeMonomial →₀ ℤ_[p])
    (h : ∀ μ, (p : ℤ_[p]) ∣ P μ - Q μ) :
    PadicInt.toZMod (wSeven ℤ_[p] p P) = PadicInt.toZMod (wSeven ℤ_[p] p Q) := by
  rw [wSeven_map, wSeven_map]
  congr 1
  ext μ
  simp only [Finsupp.mapRange_apply]
  obtain ⟨c, hc⟩ := h μ
  rw [show P μ = Q μ + p * c by rw [← hc]; ring, map_add, map_mul, map_natCast, ZMod.natCast_self, zero_mul,
    add_zero]

/-- For integer `P`, `W_p(P)` is the functional `W_{7,p}` of Part I, Theorem 6.3, on the coefficients of `H_P`. -/
theorem wSeven_int_eq (p : ℕ) (P : ChargeMonomial →₀ ℤ) :
    wSeven ℤ p P = wFunctional p 7 fun k => hCoeffLin ℤ k P := by
  have h7 : (7 : ℕ)! = 5040 := by norm_num [Nat.factorial]
  simp only [wSeven, wSeq, wFunctional, h7]
  congr 1

/-! ### Theorem 3.13 -/

/-- Theorem 3.11 (b) for a charge-balanced polynomial `P` with integer coefficients: `H_P = Z_4 Φ_7`, coefficientwise,
with `Φ_7` of Part I, Lemma 2.5. For `P = P*` this is Theorem 3.11 (b), which is not formalised; it is a hypothesis. -/
def MomentIdentity (O : BlockOrder 8) (P : ChargeMonomial →₀ ℤ) : Prop :=
  ∀ k, PowerSeries.coeff k (momentHPoly (castP ℚ P)) = (normalisingConstant 4 : ℚ) * phiCoeff O k

/-- **Theorem 3.13.** Let `p > 7` be prime and let `P` be a charge-balanced polynomial with integer coefficients such that
`[z^k] H_P = Z_4 φ_{7,k}` for `k ≤ p + 7` (for `P = P*` this is Theorem 3.11 (b), a hypothesis here). Write
`W = W_p(P mod p)`, which is `W_p(P) mod p` by `wSeven_map`. Then `p^3 ∣ D_{p+7}`, `p ∣ A(p + 7)`, and modulo `p`
`D_{p+7}/p^3 ≡ 720^2 W/Z_4` and `A(p + 7)/p ≡ 7 · 720 W/Z_4`. If `W ≠ 0`, then `v_p(D_{p+7}) = 3`, `D_{p+7} ≠ 0`,
and the Alon-Tarsi conjecture holds for `p + 7`. -/
theorem criterion_seven {p : ℕ} [hp : Fact p.Prime] (hp7 : 7 < p) (O : BlockOrder 8) (P : ChargeMonomial →₀ ℤ)
    (hP : ∀ k ≤ p + 7,
      PowerSeries.coeff k (momentHPoly (castP ℚ P)) = (normalisingConstant 4 : ℚ) * phiCoeff O k) :
    (p : ℤ) ^ 3 ∣ signedLatinCount (p + 7) ∧
      ((signedLatinCount (p + 7) / (p : ℤ) ^ 3 : ℤ) : ZMod p) =
        720 ^ 2 / (normalisingConstant 4 : ZMod p) * wSeven (ZMod p) p (castP (ZMod p) P) ∧
      (p : ℤ) ∣ (fullLayerPoly 6 (p + 7)).eval 1 ∧
      ((((fullLayerPoly 6 (p + 7)).eval 1 / p : ℤ)) : ZMod p) =
        7 * 720 / (normalisingConstant 4 : ZMod p) * wSeven (ZMod p) p (castP (ZMod p) P) ∧
      (wSeven (ZMod p) p (castP (ZMod p) P) ≠ 0 →
        padicValInt p (signedLatinCount (p + 7)) = 3 ∧ signedLatinCount (p + 7) ≠ 0 ∧
          alonTarsiNumber (p + 7) ≠ 0 ∧ alonTarsiEvenOdd (p + 7) ≠ 0) := by
  have : NeZero (p + 7) := ⟨by omega⟩
  set W := wSeven (ZMod p) p (castP (ZMod p) P) with hWdef
  set Z := normalisingConstant 4 with hZdef
  -- the integer coefficients of `H_P`
  set h : ℕ → ℤ := fun k => hCoeffLin ℤ k P with hh
  have hhk : ∀ k ≤ p + 7, h k = Z * phiCoeff O k := by
    intro k hk
    have e := map_hCoeffLin (Int.castRingHom ℚ) k P
    rw [hCoeffLin_rat, hP k hk, eq_intCast] at e
    exact_mod_cast e
  have hZ : ((Z : ℤ) : ZMod p) ≠ 0 := fun h0 =>
    prime_not_dvd_normalisingConstant_four hp.out hp7 ((ZMod.intCast_zmod_eq_zero_iff_dvd _ p).1 h0)
  have hcrit := criterion_from_moments (p := p) (m := 7) ⟨3, rfl⟩ (by norm_num) hp7 O Z hZ h hhk
  have hW : ((wFunctional p 7 h : ℤ) : ZMod p) = W := by
    have e := wSeven_map (Int.castRingHom (ZMod p)) p P
    rw [eq_intCast, wSeven_int_eq] at e
    rw [hWdef, ← e]
  have hDW : ((signedLatinCount (p + 7) / (p : ℤ) ^ 3 : ℤ) : ZMod p) = 720 ^ 2 / (Z : ZMod p) * W := by
    rw [hcrit, hW]
    norm_num [Nat.factorial]
  obtain ⟨hA, -, h3, hD, -⟩ := ladder_congruence (p := p) (n := p + 7) hp7 rfl
  have h7 : (7 : ZMod p) ≠ 0 := by
    have := (ZMod.natCast_eq_zero_iff 7 p).not.2 (fun h => absurd (Nat.le_of_dvd (by norm_num) h) (by omega))
    exact_mod_cast this
  have h720 : (720 : ZMod p) ≠ 0 := by
    have : ((6 ! : ℕ) : ZMod p) ≠ 0 := by
      rw [Ne, ZMod.natCast_eq_zero_iff, hp.out.dvd_factorial]
      omega
    norm_num [Nat.factorial] at this
    exact this
  have hAW : ((((fullLayerPoly 6 (p + 7)).eval 1 / p : ℤ)) : ZMod p) = 7 * 720 / (Z : ZMod p) * W := by
    set A' := ((((fullLayerPoly 6 (p + 7)).eval 1 / p : ℤ)) : ZMod p)
    have e : (720 : ZMod p) / 7 * A' = 720 ^ 2 / (Z : ZMod p) * W := by
      rw [← hDW, hD]
      norm_num [Nat.factorial]
    calc A' = 7 / 720 * ((720 : ZMod p) / 7 * A') := by field_simp
      _ = 7 / 720 * (720 ^ 2 / (Z : ZMod p) * W) := by rw [e]
      _ = 7 * 720 / (Z : ZMod p) * W := by field_simp
  refine ⟨h3, hDW, hA, hAW, fun hW0 => ?_⟩
  obtain ⟨Wd, hWd⟩ := h3
  have hp0 : (p : ℤ) ≠ 0 := Nat.cast_ne_zero.2 hp.out.ne_zero
  have hWd' : (Wd : ZMod p) ≠ 0 := by
    have : signedLatinCount (p + 7) / (p : ℤ) ^ 3 = Wd := by
      rw [hWd]
      exact Int.mul_ediv_cancel_left _ (pow_ne_zero 3 hp0)
    rw [← this, hDW]
    exact mul_ne_zero (div_ne_zero (pow_ne_zero 2 h720) hZ) hW0
  obtain ⟨h3', h4, hD0⟩ := exact_prime_cube_of_ne_zero hp.out hWd hWd'
  exact ⟨padicValInt_eq_three_of_dvd h3' h4, hD0, by rwa [← ldf_signedLatinCount_eq_alonTarsi],
    (alonTarsiEvenOdd_ne_zero_iff _).2 hD0⟩

end AlonTarsiPPlus
