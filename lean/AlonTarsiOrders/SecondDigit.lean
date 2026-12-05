/-
Copyright (c) 2026 Nils Juenemann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Nils Juenemann
-/
import AlonTarsiOrders.PadicDigits

/-!
# The ladder value `g_n(-2)` and its second digit modulo `p` for `n = p + 3`

This file contains the closed form of the ladder value `g_n(-2)` (Theorem 5.5 of the paper, as a
definition only) and its reduction modulo `p ^ 2` for `n = p + 3` (Theorem 6.1).

## The closed form of Theorem 5.5 (definition only)

For `n ≥ 4` put `a = 1/(n-2)`, `α = 1/(n-3)`, `β = 1/((n-2)(n-3))`, `x = α z`, `y = β z`. Theorem 5.5 states
`g_n(-2) = ((n-2)!)^n / (2 n^2 (n-4)!) · S_n` with
`S_n = n! [z^n] e^{n(n-1) z/(n-3)} (1-2y)/(1+x)^3 𝒟'(z)`, `𝒟' = (1 + M + M' + C)^2 + J`.
This file defines the right-hand side `AlonTarsiOrders.ladderTwo n` through an equivalent form of the series,
`S_n = n! [z^n] e^{n(n-1) z/(n-3)} (1-2y)/(1+x) 𝒟(z)` with `X = x/(1+x)`, `P = (1-x)/(1+x)`,
`Q = -X - 2y/(1-2y)` and the bounded part `𝒟 = (1 + M + G₁ + G₂)^2 + n y + 2 (H₁ + H₂) + T₁ + T₂ + T₃ + T₄`
(here `M = -n x`), built from formal power series over `ℚ` (`AlonTarsiOrders.ladderD` is `𝒟` as a polynomial in
`n, x, y, 1/(1+x)` and `1/(1-2y)`, `AlonTarsiOrders.ladderSeries n` is `(1-2y)/(1+x) 𝒟`,
`AlonTarsiOrders.ladderS n` is `S_n`). The two forms agree, `𝒟 = 𝒟' / (1+x)^2`
(`ladderSeries_eq_leibnizSeries` in `AlonTarsiOrders.ClassificationSeries`), so the series `H` below is the series
`H` of the proof of Theorem 6.1 in the paper. The identification with the combinatorial ladder value `g_n(-2)` is
not part of this file; it is `theoremFiveSix` in `AlonTarsiOrders.OrderTwentySix`.
As sanity checks, `ladderTwo 4 = 24` and `ladderTwo 5 = 23976` (`AlonTarsiOrders.ladderTwo_four`,
`AlonTarsiOrders.ladderTwo_five`).

## Theorem 6.1

For every prime `p ≥ 5`, `g_{p+3}(-2) ≡ 6 p (4 K_6(p) - 5) (mod p ^ 2)`, where
`K_6(p) = Σ_{j<p} j! 6^{-j}` is `AlonTarsiOrders.kurepaSum 6 p`. Formulation
(`AlonTarsiOrders.ladderTwo_add_three_modSq`): in `ℚ_[p]`, `ladderTwo (p + 3) = p t` for a
`p`-adic integer `t : ℤ_[p]` with `PadicInt.toZMod t = 6 (4 K_6(p) - 5)`. The rational form
`AlonTarsiOrders.ladderTwo_add_three_div_residue` says that the reduced denominator of
`ladderTwo (p + 3) / p` is prime to `p` and that `num · den⁻¹ = 6 (4 K_6(p) - 5)` in `ZMod p`.

## Proof

* Substituting `z = p w` turns `H(z) = (1-2y)/(1+x) 𝒟 = (1-2y)/(1+x)^3 𝒟'` into the series
  `AlonTarsiOrders.Hgen p u` with `x = w`, `y = u w`, `n = p + 3`, `u = 1/(p+1)`, whose
  coefficients `η_j` are polynomials in `p` and `u` with integer coefficients. It is defined over
  every commutative ring, with `1/(1+w)` and `1/(1-2uw)` the geomSeriesetric series
  (`AlonTarsiOrders.geomSeriesSeries`), so it can be evaluated in `ℤ_[p]` and reduced modulo `p`.
* `S_n = p^{-n} Σ`, `Σ = Σ_j (n)_j ((p+2)(p+3))^{n-j} η_j`, and
  `g_n(-2) = (p+1)^{p+3} ((p-1)!)^{p+2} / (2 (p+3)^2) · Σ`
  (`AlonTarsiOrders.ladderTwo_eq_sum`).
* The coefficients `η₀, …, η₃` are computed exactly (`AlonTarsiOrders.coeff_Hgen_lt_four`),
  by working modulo `w^4`; modulo `p` the series becomes
  `H₀ = -8 + 36/(1+w) - 60/(1+w)^2 + 42/(1+w)^3 - 9/(1+w)^4`
  (`AlonTarsiOrders.Hgen_zero_one`). The terms `j ≥ 4` carry one factor `p` and give the
  factorial sum `K_6(p)` (`AlonTarsiOrders.sum_tail_residue`); the terms `j ≤ 3` give
  `-432 p` modulo `p ^ 2`. Altogether `Σ = p t` with `t ≡ 540 - 432 K_6(p)`
  (`AlonTarsiOrders.sigma_residue`), and the prefactor is `≡ -1/18 (mod p)`.

The polynomial identities behind these steps are checked by `linear_combination` with explicit
certificates (computed with a computer algebra system).
-/

namespace AlonTarsiOrders

open PowerSeries Nat

/-- The bounded part `𝒟` (an equivalent form of the one in Theorem 5.5, see the module docstring), written as a
polynomial in `n`, `x`, `y` and the two inverses `i₁ = 1 / (1 + x)`, `i₂ = 1 / (1 - 2 y)`. -/
def ladderD {A : Type*} [CommRing A] (n x y i₁ i₂ : A) : A :=
  let X := x * i₁
  let P := (1 - x) * i₁
  let Q := -X - 2 * y * i₂
  let M := -n * x
  let G₁ := n * x ^ 2 * i₁
  let G₂ := -y * Q * i₁ ^ 2
  let H₁ := -n * x * y * (2 + x) * i₁ ^ 2
  let H₂ := -y ^ 2 * Q * i₁ ^ 3
  let T₁ := -n * y * P ^ 2 * X + 2 * n * y * X ^ 2
  let T₂ := n * y * X ^ 2 * P * i₁
  let T₃ := y ^ 2 * i₁ ^ 4 * (i₁ ^ 2 - i₂ ^ 2)
  let T₄ := 2 * y ^ 2 * Q * X * (2 - X) * i₁ ^ 3
  (1 + M + G₁ + G₂) ^ 2 + n * y + 2 * (H₁ + H₂) + T₁ + T₂ + T₃ + T₄

/-- `H = (1 - 2 y) / (1 + x) · 𝒟`, again with `i₁ = 1 / (1 + x)` and
`i₂ = 1 / (1 - 2 y)`. -/
def ladderH {A : Type*} [CommRing A] (n x y i₁ i₂ : A) : A :=
  (1 - 2 * y) * i₁ * ladderD n x y i₁ i₂

/-! ### The closed form of `g_n(-2)` (Theorem 5.5, definition only) -/

/-- The series `H(z) = (1 - 2y) / (1 + x) · 𝒟(z)` of Theorem 5.5 over `ℚ`, with
`α = 1 / (n - 3)`, `β = 1 / ((n - 2)(n - 3))`, `x = α z`, `y = β z`; the inverses are taken in
`ℚ⟦z⟧`, and `𝒟` is `ladderD` (with `X = x / (1 + x)`, `P = (1 - x) / (1 + x)`,
`Q = -X - 2y / (1 - 2y)` and the series `M, G₁, G₂, H₁, H₂, T₁, …, T₄`). -/
noncomputable def ladderSeries (n : ℕ) : ℚ⟦X⟧ :=
  let α : ℚ := 1 / ((n : ℚ) - 3)
  let β : ℚ := 1 / (((n : ℚ) - 2) * ((n : ℚ) - 3))
  let x : ℚ⟦X⟧ := C α * X
  let y : ℚ⟦X⟧ := C β * X
  (1 - 2 * y) * (1 + x)⁻¹ * ladderD (n : ℚ⟦X⟧) x y (1 + x)⁻¹ (1 - 2 * y)⁻¹

/-- `S_n = n! [z^n] e^{n(n-1) z / (n-3)} H(z)` (Theorem 5.5). -/
noncomputable def ladderS (n : ℕ) : ℚ :=
  (n ! : ℚ) *
    coeff n (rescale ((n : ℚ) * ((n : ℚ) - 1) / ((n : ℚ) - 3)) (exp ℚ) * ladderSeries n)

/-- The closed form of the ladder value `g_n(-2)` of Theorem 5.5:
`((n-2)!)^n / (2 n^2 (n-4)!) · S_n`. It is meaningful for `n ≥ 4`. -/
noncomputable def ladderTwo (n : ℕ) : ℚ :=
  ((n - 2)! : ℚ) ^ n / (2 * (n : ℚ) ^ 2 * ((n - 4)! : ℚ)) * ladderS n

/-! ### Polynomial identities -/

/-- The coefficients of `H(p w)` up to `w^3`, as a polynomial identity modulo `w^4` (with `P`
for `p` and `U` for `1/(p+1)`). -/
theorem Hgen_trunc_identity {B : Type*} [CommRing B] (X P U : B) (hX : X ^ 4 = 0) :
    ladderH (P + 3) X (U * X) (1 - X + X ^ 2 - X ^ 3)
      (1 + 2 * U * X + 4 * U ^ 2 * X ^ 2 + 8 * U ^ 3 * X ^ 3) =
      1 + (P*U - 2*P + U - 7) * X + (P^2 - 2*P*U^2 - 2*P*U + 10*P - 2*U^2 - 2*U + 22) * X ^ 2 +
        (-2*P^2*U - 3*P^2 + 8*P*U^2 - 2*P*U - 24*P + 8*U^2 + 2*U - 46) * X ^ 3 := by
  simp only [ladderH, ladderD]
  linear_combination (2*P^2*U*X^10 - 6*P^2*U*X^9 + 12*P^2*U*X^8 - 20*P^2*U*X^7 + 28*P^2*U*X^6
      - 32*P^2*U*X^5 + 32*P^2*U*X^4 - 28*P^2*U*X^3 + 20*P^2*U*X^2 - 12*P^2*U*X + 6*P^2*U - P^2*X^9
      + 3*P^2*X^8 - 6*P^2*X^7 + 10*P^2*X^6 - 14*P^2*X^5 + 16*P^2*X^4 - 16*P^2*X^3 + 14*P^2*X^2
      - 10*P^2*X + 6*P^2 - 64*P*U^6*X^16 + 256*P*U^6*X^15 - 640*P*U^6*X^14 + 1280*P*U^6*X^13
      - 2048*P*U^6*X^12 + 2752*P*U^6*X^11 - 3200*P*U^6*X^10 + 3200*P*U^6*X^9 - 2752*P*U^6*X^8
      + 2048*P*U^6*X^7 - 1280*P*U^6*X^6 + 640*P*U^6*X^5 - 256*P*U^6*X^4 + 64*P*U^6*X^3
      + 2*P*U^2*X^16 - 8*P*U^2*X^15 + 20*P*U^2*X^14 - 38*P*U^2*X^13 + 56*P*U^2*X^12 - 66*P*U^2*X^11
      + 60*P*U^2*X^10 - 38*P*U^2*X^9 + 42*P*U^2*X^7 - 76*P*U^2*X^6 + 102*P*U^2*X^5 - 104*P*U^2*X^4
      + 90*P*U^2*X^3 - 68*P*U^2*X^2 + 40*P*U^2*X - 20*P*U^2 - P*U*X^15 + 4*P*U*X^14 - 10*P*U*X^13
      + 19*P*U*X^12 - 26*P*U*X^11 + 37*P*U*X^10 - 46*P*U*X^9 + 51*P*U*X^8 - 56*P*U*X^7 + 61*P*U*X^6
      - 58*P*U*X^5 + 49*P*U*X^4 - 42*P*U*X^3 + 27*P*U*X^2 - 14*P*U*X + 8*P*U - 6*P*X^9 + 18*P*X^8
      - 36*P*X^7 + 60*P*X^6 - 84*P*X^5 + 98*P*X^4 - 100*P*X^3 + 90*P*X^2 - 68*P*X + 44*P
      + 512*U^11*X^22 - 2560*U^11*X^21 + 7680*U^11*X^20 - 17920*U^11*X^19 + 33280*U^11*X^18
      - 51712*U^11*X^17 + 69120*U^11*X^16 - 79360*U^11*X^15 + 79360*U^11*X^14 - 69120*U^11*X^13
      + 51712*U^11*X^12 - 33280*U^11*X^11 + 17920*U^11*X^10 - 7680*U^11*X^9 + 2560*U^11*X^8
      - 512*U^11*X^7 + 256*U^10*X^21 - 1280*U^10*X^20 + 3840*U^10*X^19 - 8960*U^10*X^18
      + 16640*U^10*X^17 - 25856*U^10*X^16 + 34560*U^10*X^15 - 39680*U^10*X^14 + 39680*U^10*X^13
      - 34560*U^10*X^12 + 25856*U^10*X^11 - 16640*U^10*X^10 + 8960*U^10*X^9 - 3840*U^10*X^8
      + 1280*U^10*X^7 - 256*U^10*X^6 - 64*U^7*X^23 + 320*U^7*X^22 - 960*U^7*X^21 + 2240*U^7*X^20
      - 4224*U^7*X^19 + 6720*U^7*X^18 - 9280*U^7*X^17 + 11200*U^7*X^16 - 11904*U^7*X^15
      + 11200*U^7*X^14 - 9280*U^7*X^13 + 6720*U^7*X^12 - 4224*U^7*X^11 + 2240*U^7*X^10 - 960*U^7*X^9
      + 320*U^7*X^8 - 64*U^7*X^7 - 32*U^6*X^17 - 32*U^6*X^16 + 288*U^6*X^15 - 800*U^6*X^14
      + 1760*U^6*X^13 - 2912*U^6*X^12 + 4000*U^6*X^11 - 4832*U^6*X^10 + 5024*U^6*X^9 - 4576*U^6*X^8
      + 3680*U^6*X^7 - 2528*U^6*X^6 + 1440*U^6*X^5 - 672*U^6*X^4 + 224*U^6*X^3 - 32*U^6*X^2
      + 4*U^3*X^23 - 26*U^3*X^22 + 98*U^3*X^21 - 278*U^3*X^20 + 642*U^3*X^19 - 1258*U^3*X^18
      + 2146*U^3*X^17 - 3238*U^3*X^16 + 4362*U^3*X^15 - 5278*U^3*X^14 + 5758*U^3*X^13
      - 5666*U^3*X^12 + 5022*U^3*X^11 - 3998*U^3*X^10 + 2838*U^3*X^9 - 1778*U^3*X^8 + 970*U^3*X^7
      - 448*U^3*X^6 + 168*U^3*X^5 - 48*U^3*X^4 + 8*U^3*X^3 - 2*U^2*X^22 + 13*U^2*X^21 - 49*U^2*X^20
      + 139*U^2*X^19 - 319*U^2*X^18 + 619*U^2*X^17 - 1037*U^2*X^16 + 1525*U^2*X^15 - 1989*U^2*X^14
      + 2315*U^2*X^13 - 2421*U^2*X^12 + 2281*U^2*X^11 - 1943*U^2*X^10 + 1495*U^2*X^9 - 1049*U^2*X^8
      + 677*U^2*X^7 - 409*U^2*X^6 + 260*U^2*X^5 - 166*U^2*X^4 + 112*U^2*X^3 - 78*U^2*X^2 + 40*U^2*X
      - 20*U^2 - 3*U*X^15 + 12*U*X^14 - 30*U*X^13 + 57*U*X^12 - 78*U*X^11 + 95*U*X^10 - 92*U*X^9
      + 65*U*X^8 - 28*U*X^7 - 7*U*X^6 + 34*U*X^5 - 53*U*X^4 + 46*U*X^3 - 37*U*X^2 + 26*U*X - 8*U
      - 9*X^9 + 27*X^8 - 54*X^7 + 90*X^6 - 126*X^5 + 150*X^4 - 156*X^3 + 144*X^2 - 114*X + 78) * hX

/-- `H(w)` for `n = 3`, `x = y = w` (the reduction of `H(p w)` modulo `p`) has the partial
fraction form `-8 + 36/(1+w) - 60/(1+w)^2 + 42/(1+w)^3 - 9/(1+w)^4`; the pole at `w = 1/2`
cancels. -/
theorem ladderH_three_identity {B : Type*} [CommRing B] (X i1 i2 : B) (h1 : i1 * (1 + X) = 1)
    (h2 : i2 * (1 - 2 * X) = 1) :
    ladderH 3 X X i1 i2 = -8 + 36 * i1 - 60 * i1 ^ 2 + 42 * i1 ^ 3 - 9 * i1 ^ 4 := by
  simp only [ladderH, ladderD]
  linear_combination ((8*X^6 + 4*X^5 - 4*X^4)*i1^6*i2^1*((i1*(1+X))^0)*(i2*(1-2*X))^1 + (-8*X^5
      + 4*X^4)*i1^6*i2^0*((i1*(1+X))^0)*(i2*(1-2*X))^2 + (8*X^5 - 4*X^4 - 2*X^3
      + X^2)*i1^5*i2^2*((i1*(1+X))^0+(i1*(1+X))^1)*(i2*(1-2*X))^0 + (-16*X^5
      + 8*X^4)*i1^5*i2^1*((i1*(1+X))^0+(i1*(1+X))^1)*(i2*(1-2*X))^1 + (6*X^5 + 7*X^4
      - 5*X^3)*i1^5*i2^0*((i1*(1+X))^0+(i1*(1+X))^1)*(i2*(1-2*X))^2 + (24*X^5 - 4*X^4
      - 4*X^3)*i1^4*i2^1*((i1*(1+X))^0+(i1*(1+X))^1+(i1*(1+X))^2)*(i2*(1-2*X))^1 + (-6*X^5 + 3*X^4
      - 2*X^3 + X^2 - 9)*i1^4*i2^0*((i1*(1+X))^0+(i1*(1+X))^1+(i1*(1+X))^2)*(i2*(1-2*X))^2
      + (-24*X^4 + 20*X^3
      - 4*X^2)*i1^3*i2^1*((i1*(1+X))^0+(i1*(1+X))^1+(i1*(1+X))^2+(i1*(1+X))^3)*(i2*(1-2*X))^1
      + (18*X^5 - 9*X^4 - 24*X^3 + 12*X^2
      + 42)*i1^3*i2^0*((i1*(1+X))^0+(i1*(1+X))^1+(i1*(1+X))^2+(i1*(1+X))^3)*(i2*(1-2*X))^2
      + (-36*X^4 + 30*X^3 - 6*X^2
      - 60)*i1^2*i2^0*((i1*(1+X))^0+(i1*(1+X))^1+(i1*(1+X))^2+(i1*(1+X))^3+
        (i1*(1+X))^4)*(i2*(1-2*X))^2
      + (18*X^3 - 15*X^2 + 5*X
      + 35)*i1^1*i2^0*((i1*(1+X))^0+(i1*(1+X))^1+(i1*(1+X))^2+(i1*(1+X))^3+(i1*(1+X))^4+
        (i1*(1+X))^5)*(i2*(1-2*X))^2
      + (-8)*i1^0*i2^0*((i1*(1+X))^0+(i1*(1+X))^1+(i1*(1+X))^2+(i1*(1+X))^3+(i1*(1+X))^4+
        (i1*(1+X))^5+(i1*(1+X))^6)*(i2*(1-2*X))^2) * h1
      + ((4*X^6 - X^4 + 2*X^3 - X^2)*i1^7*i2^0*((i2*(1-2*X))^0+(i2*(1-2*X))^1) + (8*X^6 + 4*X^5
      - 4*X^4)*i1^6*i2^1*((i2*(1-2*X))^0) + (-8*X^5
      + 4*X^4)*i1^6*i2^0*((i2*(1-2*X))^0+(i2*(1-2*X))^1) + (-16*X^5
      + 8*X^4)*i1^5*i2^1*((i2*(1-2*X))^0) + (6*X^5 + 7*X^4
      - 5*X^3)*i1^5*i2^0*((i2*(1-2*X))^0+(i2*(1-2*X))^1) + (24*X^5 - 4*X^4
      - 4*X^3)*i1^4*i2^1*((i2*(1-2*X))^0) + (-6*X^5 + 3*X^4 - 2*X^3 + X^2
      - 9)*i1^4*i2^0*((i2*(1-2*X))^0+(i2*(1-2*X))^1) + (-24*X^4 + 20*X^3
      - 4*X^2)*i1^3*i2^1*((i2*(1-2*X))^0) + (18*X^5 - 9*X^4 - 24*X^3 + 12*X^2
      + 42)*i1^3*i2^0*((i2*(1-2*X))^0+(i2*(1-2*X))^1) + (-36*X^4 + 30*X^3 - 6*X^2
      - 60)*i1^2*i2^0*((i2*(1-2*X))^0+(i2*(1-2*X))^1) + (18*X^3 - 15*X^2 + 5*X
      + 35)*i1^1*i2^0*((i2*(1-2*X))^0+(i2*(1-2*X))^1)
      + (-8)*i1^0*i2^0*((i2*(1-2*X))^0+(i2*(1-2*X))^1)) * h2

/-! ### Geometric series and the generic series `H(p w)` -/

section Generic

variable {A : Type*} [CommRing A]

/-- The geometric series `Σ aᵏ Xᵏ = 1 / (1 - a X)`. -/
noncomputable def geomSeries (a : A) : A⟦X⟧ := rescale a (mk 1)

/-- `(Σ aᵏ Xᵏ) (1 - a X) = 1`. -/
theorem geomSeries_mul (a : A) : geomSeries a * (1 - C a * X) = 1 := by
  have := congrArg (rescale a) (mk_one_mul_one_sub_eq_one A)
  simpa [geomSeries, map_sub, rescale_X] using this

/-- Ring homomorphisms commute with geometric series. -/
theorem map_geomSeries {B : Type*} [CommRing B] (f : A →+* B) (a : A) :
    map f (geomSeries a) = geomSeries (f a) := by
  ext n; simp [geomSeries, coeff_rescale, coeff_map]

/-- Substituting `X ↦ b X` in `Σ aᵏ Xᵏ` gives `Σ (a b)ᵏ Xᵏ`. -/
theorem rescale_geomSeries (a b : A) : rescale b (geomSeries a) = geomSeries (a * b) :=
  rescale_rescale _ _ _

/-- `[Xʲ] (1 - a X)^{-(d+1)} = aʲ C(d + j, d)`. -/
theorem coeff_geomSeries_pow (a : A) (d j : ℕ) :
    coeff j (geomSeries a ^ (d + 1)) = a ^ j * ((d + j).choose d : A) := by
  rw [geomSeries, ← map_pow, mk_one_pow_eq_mk_choose_add, coeff_rescale, coeff_mk]

/-- Substitution `X ↦ a X` fixes constants. -/
theorem rescale_C_eq (a c : A) : rescale a (C c) = C c := by
  ext n; simp only [coeff_rescale, coeff_C]; split_ifs with h <;> simp [h]

/-- Ring homomorphisms commute with the polynomial expression `H`. -/
theorem map_ladderH {B : Type*} [CommRing B] (f : A →+* B) (n x y i₁ i₂ : A) :
    f (ladderH n x y i₁ i₂) = ladderH (f n) (f x) (f y) (f i₁) (f i₂) := by
  simp [ladderH, ladderD, map_ofNat f 2]

/-- The series `H(p w)` for `n = p + 3` with `P` in place of `p` and `U` in place of
`1 / (p + 1)`: `x = w`, `y = U w`, `n = P + 3`. -/
noncomputable def Hgen (P U : A) : A⟦X⟧ :=
  ladderH (C P + 3) X (C U * X) (geomSeries (-1)) (geomSeries (2 * U))

/-- Coefficientwise ring homomorphisms commute with `Hgen`. -/
theorem map_Hgen {B : Type*} [CommRing B] (f : A →+* B) (P U : A) :
    map f (Hgen P U) = Hgen (f P) (f U) := by
  simp [Hgen, map_ladderH, map_geomSeries, map_ofNat f 2, map_ofNat (map f) 3]

/-- `1 / (1 + X)` as a geometric series. -/
theorem geomSeries_neg_one_mul : geomSeries (-1 : A) * (1 + X) = 1 := by
  simpa using geomSeries_mul (-1 : A)

/-- The coefficients `η₀, …, η₃` of `H(p w)`, as polynomials in `P` and `U`. -/
theorem coeff_Hgen_lt_four (P U : A) :
    coeff 0 (Hgen P U) = 1 ∧ coeff 1 (Hgen P U) = P*U - 2*P + U - 7 ∧
    coeff 2 (Hgen P U) = P^2 - 2*P*U^2 - 2*P*U + 10*P - 2*U^2 - 2*U + 22 ∧
    coeff 3 (Hgen P U) = -2*P^2*U - 3*P^2 + 8*P*U^2 - 2*P*U - 24*P + 8*U^2 + 2*U - 46 := by
  set I : Ideal A⟦X⟧ := Ideal.span {X ^ 4}
  let π := Ideal.Quotient.mk I
  set poly : A⟦X⟧ := C 1 * X ^ 0 + C (P*U - 2*P + U - 7) * X ^ 1 +
    C (P^2 - 2*P*U^2 - 2*P*U + 10*P - 2*U^2 - 2*U + 22) * X ^ 2 +
    C (-2*P^2*U - 3*P^2 + 8*P*U^2 - 2*P*U - 24*P + 8*U^2 + 2*U - 46) * X ^ 3 with hpoly
  have hX4 : π X ^ 4 = 0 := by
    rw [← map_pow, Ideal.Quotient.eq_zero_iff_mem]
    exact Ideal.mem_span_singleton_self _
  have hg1 : π (geomSeries (-1)) = 1 - π X + π X ^ 2 - π X ^ 3 := by
    have : π (geomSeries (-1)) = π (1 - X + X ^ 2 - X ^ 3) := by
      rw [Ideal.Quotient.eq, Ideal.mem_span_singleton]
      exact ⟨geomSeries (-1), by
        linear_combination (1 - X + X ^ 2 - X ^ 3) * geomSeries_neg_one_mul (A := A)⟩
    simpa using this
  have hg2 : π (geomSeries (2 * U)) = 1 + 2 * π (C U) * π X + 4 * π (C U) ^ 2 * π X ^ 2 +
      8 * π (C U) ^ 3 * π X ^ 3 := by
    have h := geomSeries_mul (2 * U)
    have : π (geomSeries (2 * U)) =
        π (1 + 2 * C U * X + 4 * C U ^ 2 * X ^ 2 + 8 * C U ^ 3 * X ^ 3) := by
      rw [Ideal.Quotient.eq, Ideal.mem_span_singleton]
      refine ⟨16 * C U ^ 4 * geomSeries (2 * U), ?_⟩
      simp only [map_mul, map_ofNat] at h
      linear_combination (1 + 2 * C U * X + 4 * C U ^ 2 * X ^ 2 + 8 * C U ^ 3 * X ^ 3) * h
    simpa [map_ofNat π 2, map_ofNat π 4, map_ofNat π 8] using this
  have key : π (Hgen P U) = π poly := by
    rw [Hgen, map_ladderH, hg1, hg2]
    simp only [map_add, map_mul, map_ofNat]
    rw [Hgen_trunc_identity _ _ _ hX4]
    simp [hpoly, map_add, map_mul, map_sub, map_pow, map_ofNat, map_neg]
    ring
  rw [Ideal.Quotient.eq, Ideal.mem_span_singleton] at key
  obtain ⟨r, hr⟩ := key
  have hc : ∀ j < 4, coeff j (Hgen P U) = coeff j poly := by
    intro j hj
    have := congrArg (coeff j) hr
    rw [map_sub, coeff_X_pow_mul', ite_eq_right_iff.2 (fun h => absurd h (by omega))] at this
    exact sub_eq_zero.1 this
  refine ⟨?_, ?_, ?_, ?_⟩ <;>
  · rw [hc _ (by norm_num), hpoly]
    simp only [LinearMap.map_add, coeff_C_mul_X_pow]
    norm_num

end Generic

/-! ### Reduction modulo `p` -/

section Residue

variable {R : Type*} [CommRing R]

/-- `1 / (1 - 2 X)` as a geometric series. -/
theorem geomSeries_two_mul : geomSeries (2 : R) * (1 - 2 * X) = 1 := by
  simpa [map_ofNat C 2] using geomSeries_mul (2 : R)

/-- The series `H₀(w) = H(p w)|_{p = 0}`:
`H₀ = -8 + 36/(1+w) - 60/(1+w)² + 42/(1+w)³ - 9/(1+w)⁴`. -/
theorem Hgen_zero_one : Hgen (0 : R) 1 =
    C (-8) + C 36 * geomSeries (-1) ^ (0 + 1) - C 60 * geomSeries (-1) ^ (1 + 1) +
      C 42 * geomSeries (-1) ^ (2 + 1) -
      C 9 * geomSeries (-1) ^ (3 + 1) := by
  have h := ladderH_three_identity (X : R⟦X⟧) (geomSeries (-1)) (geomSeries 2)
    geomSeries_neg_one_mul geomSeries_two_mul
  simp only [Hgen, map_zero, zero_add, map_one, one_mul, mul_one]
  rw [h]
  simp [map_neg, map_ofNat C 8, map_ofNat C 36, map_ofNat C 60, map_ofNat C 42, map_ofNat C 9]

/-- The coefficients `η_j⁽⁰⁾ = (-1)^j q(j)` of `H₀` for `j ≥ 1`, with
`q(j) = 36 - 60 (j+1) + 42 C(j+2, 2) - 9 C(j+3, 3)`. -/
theorem coeff_Hgen_zero_one {j : ℕ} (hj : 1 ≤ j) :
    coeff j (Hgen (0 : R) 1) = (-1) ^ j * (36 - 60 * (1 + j : R)
      + 42 * ((2 + j).choose 2 : R) - 9 * ((3 + j).choose 3 : R)) := by
  rw [Hgen_zero_one]
  simp only [map_add, map_sub, coeff_C_mul, coeff_geomSeries_pow, coeff_C]
  simp only [show j ≠ 0 by omega, ↓reduceIte, Nat.choose_zero_right, Nat.choose_one_right]
  push_cast
  ring

end Residue

/-! ### Factorial sums modulo `p` -/

/-- `2 C(m + 2, 2) = (m + 2)(m + 1)`. -/
theorem choose_two_mul (m : ℕ) : (m + 2).choose 2 * 2 = (m + 2) * (m + 1) := by
  have := Nat.descFactorial_eq_factorial_mul_choose (m + 2) 2
  rw [Nat.descFactorial_succ, Nat.descFactorial_succ, Nat.descFactorial_zero,
    show m + 2 - 1 = m + 1 by omega, show Nat.factorial 2 = 2 from rfl] at this
  simp only [Nat.sub_zero, mul_one] at this
  linarith

/-- `6 C(m + 3, 3) = (m + 3)(m + 2)(m + 1)`. -/
theorem choose_three_mul (m : ℕ) : (m + 3).choose 3 * 6 = (m + 3) * (m + 2) * (m + 1) := by
  have := Nat.descFactorial_eq_factorial_mul_choose (m + 3) 3
  rw [Nat.descFactorial_succ, Nat.descFactorial_succ, Nat.descFactorial_succ,
    Nat.descFactorial_zero, show m + 3 - 1 = m + 2 by omega, show m + 3 - 2 = m + 1 by omega,
    show Nat.factorial 3 = 6 from rfl] at this
  simp only [Nat.sub_zero, mul_one] at this
  linarith

section FactorialSums

variable {p : ℕ} [hp : Fact p.Prime]

/-- A natural number `0 < m < p` is nonzero in `ZMod p`. -/
theorem zmod_natCast_ne_zero_of_lt {m : ℕ} (h0 : 0 < m) (hm : m < p) : (m : ZMod p) ≠ 0 := by
  rw [Ne, ZMod.natCast_eq_zero_iff]
  exact fun h => absurd (Nat.le_of_dvd h0 h) (by omega)

/-- `(p - 1)(p - 2) ⋯ (p - i) ≡ (-1)^i i! (mod p)` for `i < p`. -/
theorem descFactorial_pred_cast {i : ℕ} (hi : i < p) :
    ((p - 1).descFactorial i : ZMod p) = (-1) ^ i * (i ! : ZMod p) := by
  induction i with
  | zero => simp
  | succ i ih =>
    rw [Nat.descFactorial_succ, Nat.factorial_succ, Nat.cast_mul, ih (by omega),
      Nat.cast_sub (by omega), Nat.cast_sub hp.out.one_le, ZMod.natCast_self]
    push_cast
    ring

/-- Shifted factorial sums: `Σ_{i<p} (r+i)! c^{r+i} = K - Σ_{l<r} l! c^l` in `ZMod p`, since
`l! ≡ 0` for `l ≥ p`. -/
theorem sum_factorial_shift (c : ZMod p) (r : ℕ) :
    ∑ i ∈ Finset.range p, ((r + i)! : ZMod p) * c ^ (r + i) =
      ∑ l ∈ Finset.range p, (l ! : ZMod p) * c ^ l -
        ∑ l ∈ Finset.range r, (l ! : ZMod p) * c ^ l := by
  have h1 := Finset.sum_range_add (fun l => (l ! : ZMod p) * c ^ l) r p
  have h2 := Finset.sum_range_add (fun l => (l ! : ZMod p) * c ^ l) p r
  have h3 : ∑ x ∈ Finset.range r, ((p + x)! : ZMod p) * c ^ (p + x) = 0 := by
    refine Finset.sum_eq_zero fun x _ => ?_
    rw [(ZMod.natCast_eq_zero_iff _ _).2 (Nat.dvd_factorial hp.out.pos (by omega)), zero_mul]
  rw [add_comm r p, h2, h3, add_zero] at h1
  rw [h1]
  ring

/-- The terms `j ≥ 4` modulo `p`:
`Σ_{i<p} 6 (-1)^i i! 6^{p-1-i} η⁽⁰⁾_{i+4} = 972 - 432 K_6(p)` in `ZMod p`. -/
theorem sum_tail_residue (hp5 : 5 ≤ p) :
    ∑ i ∈ Finset.range p, 6 * ((-1) ^ i * (i ! : ZMod p)) * 6 ^ (p - 1 - i) *
      coeff (4 + i) (Hgen (0 : ZMod p) 1) = 972 - 432 * kurepaSum 6 p := by
  have h6 : (6 : ZMod p) ≠ 0 := by
    have := zmod_natCast_ne_zero_of_lt (p := p) (m := 2) (by norm_num) (by omega)
    have h3 := zmod_natCast_ne_zero_of_lt (p := p) (m := 3) (by norm_num) (by omega)
    push_cast at this h3
    have := mul_ne_zero this h3
    norm_num at this
    exact this
  set c : ZMod p := (6 : ZMod p)⁻¹ with hcdef
  have hc : 6 * c = 1 := mul_inv_cancel₀ h6
  have hK : kurepaSum 6 p = ∑ l ∈ Finset.range p, (l ! : ZMod p) * c ^ l := by
    simp [kurepaSum, hcdef]
  have hterm : ∀ i ∈ Finset.range p, 6 * ((-1) ^ i * (i ! : ZMod p)) * 6 ^ (p - 1 - i) *
      coeff (4 + i) (Hgen (0 : ZMod p) 1) =
      216 * (((0 + i)! : ZMod p) * c ^ (0 + i)) + 648 * (((1 + i)! : ZMod p) * c ^ (1 + i)) +
      648 * (((2 + i)! : ZMod p) * c ^ (2 + i)) - 1944 * (((3 + i)! : ZMod p) * c ^ (3 + i)) := by
    intro i hi
    have hi : i < p := Finset.mem_range.1 hi
    rw [coeff_Hgen_zero_one (by omega)]
    have hpow : (6 : ZMod p) ^ (p - 1 - i) = c ^ i := by
      have h1 : (6 : ZMod p) ^ (p - 1 - i) * 6 ^ i = 1 := by
        rw [← pow_add, show p - 1 - i + i = p - 1 by omega, ZMod.pow_card_sub_one_eq_one h6]
      calc (6 : ZMod p) ^ (p - 1 - i) = 6 ^ (p - 1 - i) * (6 * c) ^ i := by
            rw [hc, one_pow, mul_one]
        _ = c ^ i := by rw [mul_pow, ← mul_assoc, h1, one_mul]
    have hc2 : (((2 + (4 + i)).choose 2 : ℕ) : ZMod p) * 2 = (6 + i) * (5 + i) := by
      have := congrArg (Nat.cast : ℕ → ZMod p) (choose_two_mul (4 + i))
      rw [show 4 + i + 2 = 2 + (4 + i) by ring] at this
      push_cast at this
      linear_combination this
    have hc3 : (((3 + (4 + i)).choose 3 : ℕ) : ZMod p) * 6 = (7 + i) * (6 + i) * (5 + i) := by
      have := congrArg (Nat.cast : ℕ → ZMod p) (choose_three_mul (4 + i))
      rw [show 4 + i + 3 = 3 + (4 + i) by ring] at this
      push_cast at this
      linear_combination this
    have hsq : ((-1 : ZMod p) ^ i) ^ 2 = 1 := by
      rw [← pow_mul, mul_comm, pow_mul]; simp
    simp only [zero_add, show 1 + i = i + 1 by ring, show 2 + i = (i + 1) + 1 by ring,
      show 3 + i = ((i + 1) + 1) + 1 by ring, Nat.factorial_succ]
    push_cast
    rw [hpow]
    set F : ZMod p := (i ! : ZMod p)
    set C2 : ZMod p := (((2 + (4 + i)).choose 2 : ℕ) : ZMod p)
    set C3 : ZMod p := (((3 + (4 + i)).choose 3 : ℕ) : ZMod p)
    set s : ZMod p := (-1) ^ i
    have hs4 : (-1 : ZMod p) ^ (4 + i) = s := by rw [pow_add]; norm_num [s]
    rw [hs4]
    linear_combination (F * c ^ i * (6 * (36 - 300 - 60 * (i : ZMod p)) + 126 * (6 + i) * (5 + i) -
        9 * (7 + i) * (6 + i) * (5 + i))) * hsq + 126 * s ^ 2 * F * c ^ i * hc2 -
        9 * s ^ 2 * F * c ^ i * hc3 -
        (108 * (i + 1) + 18 * (i + 2) * (i + 1) * (6 * c + 1) -
          9 * (i + 3) * (i + 2) * (i + 1) * (36 * c ^ 2 + 6 * c + 1)) * F * c ^ i * hc
  rw [Finset.sum_congr rfl hterm, Finset.sum_sub_distrib, Finset.sum_add_distrib,
    Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum, ← Finset.mul_sum,
    ← Finset.mul_sum,
    sum_factorial_shift, sum_factorial_shift, sum_factorial_shift, sum_factorial_shift, ← hK]
  simp [Finset.sum_range_succ]
  linear_combination (324 + 648 * c) * hc

end FactorialSums

/-! ### The sum `Σ` modulo `p ^ 2` -/

section SigmaResidue

variable {p : ℕ} [hp : Fact p.Prime]

/-- `(p + 3)_4 = (p + 3)(p + 2)(p + 1) p`. -/
theorem descFactorial_add_three_four (p : ℕ) :
    (p + 3).descFactorial 4 = (p + 3) * (p + 2) * (p + 1) * p := by
  rw [Nat.descFactorial_succ, Nat.descFactorial_succ, Nat.descFactorial_succ,
    Nat.descFactorial_succ, Nat.descFactorial_zero]
  rw [show p + 3 - 3 = p by omega, show p + 3 - 2 = p + 1 by omega, show p + 3 - 1 = p + 2 by omega,
    Nat.sub_zero]
  ring

/-- **Theorem 6.1, core.** Let `A` be a commutative ring with a ring homomorphism
`ρ : A → ZMod p`, `p ≥ 5` prime, and `u ∈ A` with `u (p + 1) = 1`. With
`η_j = [w^j] H(p w)` (`Hgen p u`) and
`Σ = Σ_{j ≤ p+3} (p+3)_j ((p+2)(p+3))^{p+3-j} η_j`, one has `Σ = p t` with
`ρ t = 540 - 432 K_6(p)`. -/
theorem sigma_residue {A : Type*} [CommRing A] (ρ : A →+* ZMod p) (hp5 : 5 ≤ p) (u : A)
    (hu : u * ((p : A) + 1) = 1) :
    ∃ t : A, ∑ j ∈ Finset.range (p + 4), ((p + 3).descFactorial j : A) *
        (((p : A) + 2) * ((p : A) + 3)) ^ (p + 3 - j) * coeff j (Hgen (p : A) u) = p * t ∧
      ρ t = 540 - 432 * kurepaSum 6 p := by
  obtain ⟨h0, h1, h2, h3⟩ := coeff_Hgen_lt_four (p : A) u
  have hρp : ρ (p : A) = 0 := by rw [map_natCast, ZMod.natCast_self]
  have hρu : ρ u = 1 := by
    have := congrArg ρ hu
    simpa [hρp] using this
  have hη : ∀ j, ρ (coeff j (Hgen (p : A) u)) = coeff j (Hgen (0 : ZMod p) 1) := by
    intro j
    rw [← coeff_map, map_Hgen, hρp, hρu]
  set P : A := (p : A) with hP
  set r : A := -6*P^5*u - 82*P^4*u - 454*P^3*u - 1294*P^2*u - 1980*P*u - 1080*u with hr
  have hE : ∑ j ∈ Finset.range 4, ((p + 3).descFactorial j : A) *
      ((P + 2) * (P + 3)) ^ (p + 3 - j) * coeff j (Hgen P u) =
      ((P + 2) * (P + 3)) ^ (p - 1) * (P * (-432 + P * r)) := by
    simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add]
    rw [h0, h1, h2, h3, show p + 3 - 0 = (p - 1) + 4 by omega,
      show p + 3 - 1 = (p - 1) + 3 by omega,
      show p + 3 - 2 = (p - 1) + 2 by omega, show p + 3 - 3 = (p - 1) + 1 by omega]
    simp only [Nat.descFactorial_succ, Nat.descFactorial_zero, show p + 3 - 1 = p + 2 by omega,
      show p + 3 - 2 = p + 1 by omega, Nat.sub_zero]
    push_cast
    rw [← hP]
    linear_combination (((P + 2) * (P + 3)) ^ (p - 1) * (P^7 - 2*P^6*u + 20*P^6 - 22*P^5*u
        + 160*P^5 -
      98*P^4*u + 664*P^4 - 234*P^3*u + 1527*P^3 - 340*P^2*u + 1888*P^2 - 312*P*u + 636*P - 144*u +
      144)) * hu
  set g : ℕ → A := fun i => (P + 3) * (P + 2) * (P + 1) * ((p - 1).descFactorial i : A) *
    ((P + 2) * (P + 3)) ^ (p - 1 - i) * coeff (4 + i) (Hgen P u) with hg
  have hT : ∀ i, ((p + 3).descFactorial (4 + i) : A) * ((P + 2) * (P + 3)) ^ (p + 3 - (4 + i)) *
      coeff (4 + i) (Hgen P u) = P * g i := by
    intro i
    have hd := Nat.descFactorial_mul_descFactorial (n := p + 3) (k := 4) (m := 4 + i) (by omega)
    rw [show p + 3 - 4 = p - 1 by omega, show 4 + i - 4 = i by omega,
      descFactorial_add_three_four] at hd
    rw [← hd, show p + 3 - (4 + i) = p - 1 - i by omega, hg]
    push_cast
    ring
  refine ⟨((P + 2) * (P + 3)) ^ (p - 1) * (-432 + P * r) + ∑ i ∈ Finset.range p, g i,
    ?_, ?_⟩
  · rw [show p + 4 = 4 + p by ring, Finset.sum_range_add, hE,
      Finset.sum_congr rfl (fun i _ => hT i),
      ← Finset.mul_sum]
    ring
  · have h6 : (6 : ZMod p) ≠ 0 := by
      have h2' := zmod_natCast_ne_zero_of_lt (p := p) (m := 2) (by norm_num) (by omega)
      have h3' := zmod_natCast_ne_zero_of_lt (p := p) (m := 3) (by norm_num) (by omega)
      push_cast at h2' h3'
      have := mul_ne_zero h2' h3'
      norm_num at this
      exact this
    have hc6 : ρ ((P + 2) * (P + 3)) = 6 := by
      simp only [map_mul, map_add, hρp, map_ofNat]; norm_num
    rw [map_add, map_mul, map_pow, hc6, ZMod.pow_card_sub_one_eq_one h6, map_add, map_mul, hρp,
      map_sum]
    have hgi : ∀ i ∈ Finset.range p,
        ρ (g i) = 6 * ((-1) ^ i * (i ! : ZMod p)) * 6 ^ (p - 1 - i) *
        coeff (4 + i) (Hgen (0 : ZMod p) 1) := by
      intro i hi
      rw [hg]
      simp only [map_mul, map_pow, map_add, hρp, map_ofNat, map_one, hc6, map_natCast, hη]
      rw [descFactorial_pred_cast (Finset.mem_range.1 hi)]
      norm_num
    rw [Finset.sum_congr rfl hgi, sum_tail_residue hp5, map_neg, map_ofNat]
    ring

end SigmaResidue

/-! ### From the definition to the sum `Σ` -/

/-- `1 / (1 + a X)` in `ℚ⟦X⟧` is a geometric series. -/
theorem inv_one_add_C_mul_X (a : ℚ) : (1 + C a * X)⁻¹ = geomSeries (-a) := by
  rw [PowerSeries.inv_eq_iff_mul_eq_one (by simp)]
  simpa using geomSeries_mul (-a)

/-- `1 / (1 - 2 b X)` in `ℚ⟦X⟧` is a geometric series. -/
theorem inv_one_sub_two_C_mul_X (b : ℚ) : (1 - 2 * (C b * X))⁻¹ = geomSeries (2 * b) := by
  rw [PowerSeries.inv_eq_iff_mul_eq_one (by simp)]
  have := geomSeries_mul (2 * b)
  rw [map_mul, map_ofNat C 2] at this
  linear_combination this

/-- `H(z)` with the inverses written as geometric series. -/
theorem ladderSeries_eq (n : ℕ) : ladderSeries n =
    ladderH (n : ℚ⟦X⟧) (C (1 / ((n : ℚ) - 3)) * X)
      (C (1 / (((n : ℚ) - 2) * ((n : ℚ) - 3))) * X) (geomSeries (-(1 / ((n : ℚ) - 3))))
      (geomSeries (2 * (1 / (((n : ℚ) - 2) * ((n : ℚ) - 3))))) := by
  simp only [ladderSeries, ladderH, inv_one_add_C_mul_X, inv_one_sub_two_C_mul_X]

/-- Substituting `z = p w` for `n = p + 3`: `H(p w)` is the series `Hgen p (1 / (p + 1))`. -/
theorem rescale_ladderSeries {p : ℕ} (hp : 1 ≤ p) :
    rescale (p : ℚ) (ladderSeries (p + 3)) = Hgen (p : ℚ) (1 / ((p : ℚ) + 1)) := by
  have hp0 : (p : ℚ) ≠ 0 := by exact_mod_cast (show p ≠ 0 by omega)
  have hp1 : (p : ℚ) + 1 ≠ 0 := by positivity
  rw [ladderSeries_eq, map_ladderH, Hgen]
  push_cast
  have e1 : (p : ℚ) + 3 - 3 = p := by ring
  have e2 : (p : ℚ) + 3 - 2 = p + 1 := by ring
  rw [e1, e2]
  simp only [map_mul, rescale_X, rescale_C_eq, rescale_geomSeries, map_add, map_natCast, map_ofNat]
  have h1 : C (1 / (p : ℚ)) * ((p : ℚ⟦X⟧) * X) = X := by
    rw [← map_natCast C p, ← mul_assoc, ← map_mul, one_div_mul_cancel hp0, map_one, one_mul]
  have h2 : C (1 / (((p : ℚ) + 1) * p)) * ((p : ℚ⟦X⟧) * X) =
      C (1 / ((p : ℚ) + 1)) * X := by
    rw [← map_natCast C p, ← mul_assoc, ← map_mul,
      show 1 / (((p : ℚ) + 1) * p) * p = 1 / ((p : ℚ) + 1) by field_simp]
  have h3 : -(1 / (p : ℚ)) * p = -1 := by field_simp
  have h4 : 2 * (1 / (((p : ℚ) + 1) * p)) * p = 2 * (1 / ((p : ℚ) + 1)) := by field_simp
  rw [h1, h2, h3, h4]

/-- The first steps of the proof of Theorem 6.1: for `n = p + 3`,
`g_n(-2) = (p+1)^{p+3} ((p-1)!)^{p+2} / (2 (p+3)^2) · Σ` with
`Σ = Σ_{j ≤ p+3} (p+3)_j ((p+2)(p+3))^{p+3-j} η_j` and `η_j = [w^j] H(p w)`. -/
theorem ladderTwo_eq_sum {p : ℕ} (hp : 1 ≤ p) :
    ladderTwo (p + 3) =
      ((p : ℚ) + 1) ^ (p + 3) * ((p - 1)! : ℚ) ^ (p + 2) / (2 * ((p : ℚ) + 3) ^ 2) *
      ∑ j ∈ Finset.range (p + 4), ((p + 3).descFactorial j : ℚ) *
        (((p : ℚ) + 2) * ((p : ℚ) + 3)) ^ (p + 3 - j) *
          coeff j (Hgen (p : ℚ) (1 / ((p : ℚ) + 1))) := by
  have hp0 : (p : ℚ) ≠ 0 := by exact_mod_cast (show p ≠ 0 by omega)
  have hcoeff : ∀ j, coeff j (ladderSeries (p + 3)) =
      coeff j (Hgen (p : ℚ) (1 / ((p : ℚ) + 1))) / (p : ℚ) ^ j := by
    intro j
    rw [← rescale_ladderSeries hp, coeff_rescale]
    field_simp
  rw [ladderTwo, ladderS, mul_comm (rescale _ _), coeff_mul,
    Finset.Nat.sum_antidiagonal_eq_sum_range_succ (fun i j => coeff i (ladderSeries (p + 3)) *
      coeff j (rescale _ (exp ℚ))), Finset.mul_sum, Finset.mul_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun k hk => ?_
  have hk : k ≤ p + 3 := by have := Finset.mem_range.1 hk; omega
  rw [hcoeff, coeff_rescale, coeff_exp]
  simp only [Algebra.algebraMap_self, RingHom.id_apply]
  have hf := Nat.factorial_mul_descFactorial hk
  have hfac : (p + 1)! = (p + 1) * p * (p - 1)! := by
    rw [Nat.factorial_succ, show p = (p - 1) + 1 by omega, Nat.factorial_succ]
    simp
    ring
  rw [show p + 3 - 2 = p + 1 by omega, show p + 3 - 4 = p - 1 by omega, hfac]
  have hf' : ((p + 3)! : ℚ) = ((p + 3 - k)! : ℚ) * ((p + 3).descFactorial k : ℚ) := by
    exact_mod_cast hf.symm
  have hpow : (p : ℚ) ^ (p + 3) = (p : ℚ) ^ k * (p : ℚ) ^ (p + 3 - k) := by
    rw [← pow_add, Nat.add_sub_cancel' hk]
  have hF : ((p + 3 - k)! : ℚ) ≠ 0 := by positivity
  have hF2 : ((p - 1)! : ℚ) ≠ 0 := by positivity
  rw [hf']
  push_cast
  rw [div_pow, mul_pow, mul_pow, hpow, show (p : ℚ) + 3 - 1 = p + 2 by ring,
    show (p : ℚ) + 3 - 3 = p by ring]
  field_simp
  ring

/-! ### Theorem 6.1 -/

section MainTheorem

variable {p : ℕ} [hp : Fact p.Prime]

/-- A `p`-adic integer with nonzero residue is a unit. -/
theorem padicInt_isUnit_of_toZMod_ne_zero {z : ℤ_[p]} (h : PadicInt.toZMod z ≠ 0) :
    IsUnit z := by
  rw [← IsLocalRing.notMem_maximalIdeal, ← PadicInt.ker_toZMod, RingHom.mem_ker]
  exact h

/-- The coefficients `η_j = [w^j] H(p w)` of the rational series, viewed in `ℚ_[p]`, are the
coefficients of the series over `ℤ_[p]` (with `u = 1/(p+1)` in `ℤ_[p]`). -/
theorem coe_coeff_Hgen {u : ℤ_[p]} (hu : u * ((p : ℤ_[p]) + 1) = 1) (j : ℕ) :
    ((coeff j (Hgen (p : ℚ) (1 / ((p : ℚ) + 1))) : ℚ) : ℚ_[p]) =
      ((coeff j (Hgen (p : ℤ_[p]) u) : ℤ_[p]) : ℚ_[p]) := by
  have e1 := coeff_map (Rat.castHom ℚ_[p]) j (Hgen (p : ℚ) (1 / ((p : ℚ) + 1)))
  have e2 := coeff_map (PadicInt.Coe.ringHom (p := p)) j (Hgen (p : ℤ_[p]) u)
  rw [map_Hgen] at e1 e2
  have hu' : PadicInt.Coe.ringHom (p := p) u = 1 / ((p : ℚ_[p]) + 1) := by
    have := congrArg (PadicInt.Coe.ringHom (p := p)) hu
    rw [map_mul, map_add, map_natCast, map_one] at this
    exact eq_one_div_of_mul_eq_one_left this
  rw [hu', map_natCast] at e2
  calc ((coeff j (Hgen (p : ℚ) (1 / ((p : ℚ) + 1))) : ℚ) : ℚ_[p])
      = Rat.castHom ℚ_[p] (coeff j (Hgen (p : ℚ) (1 / ((p : ℚ) + 1)))) := rfl
    _ = coeff j (Hgen (p : ℚ_[p]) (1 / ((p : ℚ_[p]) + 1))) := by
      rw [← e1, map_natCast, map_div₀, map_one, map_add, map_natCast, map_one]
    _ = _ := e2

/-- **Theorem 6.1.** For every prime `p ≥ 5` and `n = p + 3`, the closed form
`g_n(-2) = ladderTwo n` of Theorem 5.5 satisfies `g_n(-2) ≡ 6 p (4 K_6(p) - 5) (mod p ^ 2)`.

Formulation: in `ℚ_[p]`, `g_n(-2) = p t` with `t` a `p`-adic integer whose residue modulo `p` is
`6 (4 K_6(p) - 5)`. Equivalently, `g_n(-2) / p` is `p`-integral with that residue. -/
theorem ladderTwo_add_three_modSq (hp5 : 5 ≤ p) :
    ∃ t : ℤ_[p], ((ladderTwo (p + 3) : ℚ) : ℚ_[p]) = p * t ∧
      PadicInt.toZMod t = 6 * (4 * kurepaSum 6 p - 5) := by
  have hp1 : 1 ≤ p := by omega
  have hU : IsUnit ((p : ℤ_[p]) + 1) := padicInt_isUnit_of_toZMod_ne_zero (by simp)
  obtain ⟨u, hu⟩ := hU.exists_left_inv
  have h18 : (18 : ZMod p) ≠ 0 := by
    have h2' := zmod_natCast_ne_zero_of_lt (p := p) (m := 2) (by norm_num) (by omega)
    have h3' := zmod_natCast_ne_zero_of_lt (p := p) (m := 3) (by norm_num) (by omega)
    push_cast at h2' h3'
    have := mul_ne_zero (mul_ne_zero h2' h3') h3'
    norm_num at this
    exact this
  have hW : IsUnit (2 * ((p : ℤ_[p]) + 3) ^ 2) := padicInt_isUnit_of_toZMod_ne_zero (by
    simp only [map_mul, map_pow, map_add, map_natCast, ZMod.natCast_self, map_ofNat]
    norm_num
    exact h18)
  obtain ⟨w, hw⟩ := hW.exists_left_inv
  obtain ⟨t, ht, htρ⟩ := sigma_residue (PadicInt.toZMod) hp5 u hu
  refine ⟨((p : ℤ_[p]) + 1) ^ (p + 3) * ((p - 1)! : ℤ_[p]) ^ (p + 2) * w * t, ?_, ?_⟩
  · rw [ladderTwo_eq_sum hp1]
    have hκw : ((w : ℤ_[p]) : ℚ_[p]) * (2 * ((p : ℚ_[p]) + 3) ^ 2) = 1 := by
      have := congrArg (fun z : ℤ_[p] => (z : ℚ_[p])) hw
      push_cast at this
      exact this
    have hS := congrArg (PadicInt.Coe.ringHom (p := p)) ht
    simp only [map_sum, map_mul, map_pow, map_add, map_natCast, map_ofNat] at hS
    push_cast
    simp only [coe_coeff_Hgen hu]
    have hS' : ∑ j ∈ Finset.range (p + 4), ((p + 3).descFactorial j : ℚ_[p]) *
        (((p : ℚ_[p]) + 2) * ((p : ℚ_[p]) + 3)) ^ (p + 3 - j) *
        ((coeff j (Hgen (p : ℤ_[p]) u) : ℤ_[p]) : ℚ_[p]) = p * (t : ℚ_[p]) := hS
    rw [hS', div_eq_mul_inv, ← eq_inv_of_mul_eq_one_left hκw]
    ring
  · have hodd : Odd (p + 2) := by
      rcases hp.out.eq_two_or_odd' with h | h
      · omega
      · exact h.add_even even_two
    have hw' : PadicInt.toZMod w * 18 = 1 := by
      have := congrArg PadicInt.toZMod hw
      simp only [map_mul, map_pow, map_add, map_natCast, ZMod.natCast_self, map_ofNat,
        map_one] at this
      linear_combination this
    simp only [map_mul, map_pow, map_add, map_natCast, ZMod.natCast_self, zero_add, one_pow,
      map_one,
      ZMod.wilsons_lemma, hodd.neg_one_pow, htρ]
    linear_combination (24 * kurepaSum 6 p - 30) * hw'

/-- **Theorem 6.1**, rational form. For every prime `p ≥ 5`, write
`g_{p+3}(-2) / p = a / b` in lowest terms (`a = num`, `b = den`). Then `p ∤ b` (so
`g_{p+3}(-2) / p`
is `p`-integral) and `a b⁻¹ ≡ 6 (4 K_6(p) - 5) (mod p)`. -/
theorem ladderTwo_add_three_div_residue (hp5 : 5 ≤ p) :
    ¬ p ∣ (ladderTwo (p + 3) / p).den ∧
      ((ladderTwo (p + 3) / p).num : ZMod p) * ((ladderTwo (p + 3) / p).den : ZMod p)⁻¹ =
        6 * (4 * kurepaSum 6 p - 5) := by
  obtain ⟨t, ht, htρ⟩ := ladderTwo_add_three_modSq hp5
  set q : ℚ := ladderTwo (p + 3) / p with hqdef
  have hp0 : (p : ℚ_[p]) ≠ 0 := by exact_mod_cast hp.out.ne_zero
  have hq : ((q : ℚ) : ℚ_[p]) = (t : ℚ_[p]) := by
    rw [hqdef, Rat.cast_div, ht, Rat.cast_natCast]
    field_simp
  have hnum : (q.den : ℤ_[p]) * t = (q.num : ℤ_[p]) := by
    apply Subtype.ext
    simp only [PadicInt.coe_mul, PadicInt.coe_natCast, PadicInt.coe_intCast]
    rw [← hq]
    exact_mod_cast Rat.den_mul_eq_num q
  have hz := congrArg PadicInt.toZMod hnum
  rw [map_mul, map_natCast, map_intCast, htρ] at hz
  have hden : (q.den : ZMod p) ≠ 0 := by
    intro h0
    rw [h0, zero_mul, eq_comm, ZMod.intCast_zmod_eq_zero_iff_dvd] at hz
    have h1 : p ∣ q.num.natAbs := Int.natCast_dvd.1 hz
    have h2 : p ∣ q.den := (ZMod.natCast_eq_zero_iff _ _).1 h0
    have := Nat.dvd_gcd h1 h2
    rw [q.reduced] at this
    exact hp.out.not_dvd_one this
  refine ⟨fun h => hden ((ZMod.natCast_eq_zero_iff _ _).2 h), ?_⟩
  rw [← hz]
  field_simp

end MainTheorem

/-! ### The values `g_4(-2) = 24` and `g_5(-2) = 23976` -/

section SmallValues

/-- Series that agree modulo `X^m` have the same coefficients below `m`. -/
theorem coeff_eq_of_mk_eq {A : Type*} [CommRing A] {m : ℕ} {f g : A⟦X⟧}
    (h : Ideal.Quotient.mk (Ideal.span {(X : A⟦X⟧) ^ m}) f =
      Ideal.Quotient.mk (Ideal.span {(X : A⟦X⟧) ^ m}) g) {j : ℕ} (hj : j < m) :
    coeff j f = coeff j g := by
  rw [Ideal.Quotient.eq, Ideal.mem_span_singleton] at h
  obtain ⟨r, hr⟩ := h
  have := congrArg (coeff j) hr
  rw [map_sub, coeff_X_pow_mul', ite_eq_right_iff.2 (fun h => absurd h (by omega))] at this
  exact sub_eq_zero.1 this

/-- Modulo `X^m` the geometric series is its truncation. -/
theorem mk_geomSeries {A : Type*} [CommRing A] (a : A) (m : ℕ) :
    Ideal.Quotient.mk (Ideal.span {(X : A⟦X⟧) ^ m}) (geomSeries a) =
      Ideal.Quotient.mk (Ideal.span {(X : A⟦X⟧) ^ m})
        (∑ k ∈ Finset.range m, (C a * X) ^ k) := by
  rw [Ideal.Quotient.eq, Ideal.mem_span_singleton]
  refine ⟨C a ^ m * geomSeries a, ?_⟩
  have hG := geomSeries_mul a
  have hS := geom_sum_mul (C a * X) m
  linear_combination geomSeries a * hS + (∑ k ∈ Finset.range m, (C a * X) ^ k) * hG

/-- `H(s w)` for arbitrary `n` and `s`. -/
theorem rescale_ladderSeries_gen (n : ℕ) (s : ℚ) : rescale s (ladderSeries n) =
    ladderH (n : ℚ⟦X⟧) (C (1 / ((n : ℚ) - 3) * s) * X)
      (C (1 / (((n : ℚ) - 2) * ((n : ℚ) - 3)) * s) * X)
      (geomSeries (-(1 / ((n : ℚ) - 3)) * s))
      (geomSeries (2 * (1 / (((n : ℚ) - 2) * ((n : ℚ) - 3))) * s)) := by
  rw [ladderSeries_eq, map_ladderH]
  simp only [map_mul, rescale_X, rescale_C_eq, rescale_geomSeries, map_natCast]
  rw [← mul_assoc, ← map_mul, ← mul_assoc, ← map_mul]

/-- `H(2 w)` for `n = 4` modulo `w^5`. -/
theorem ladderH_four_trunc {B : Type*} [CommRing B] (x : B) (hx : x ^ 5 = 0) :
    ladderH 4 (2 * x) x (1 - 2 * x + 4 * x ^ 2 - 8 * x ^ 3 + 16 * x ^ 4)
      (1 + 2 * x + 4 * x ^ 2 + 8 * x ^ 3 + 16 * x ^ 4) =
      1 - 16 * x + 120 * x ^ 2 - 560 * x ^ 3 + 1952 * x ^ 4 := by
  simp only [ladderH, ladderD]
  linear_combination (-17179869184*x^29 + 51539607552*x^28 - 94489280512*x^27 + 133143986176*x^26
      - 157840048128*x^25 + 163208757248*x^24 - 150860726272*x^23 + 126567317504*x^22
      - 97442070528*x^21 + 69155684352*x^20 - 45449478144*x^19 + 27749515264*x^18 - 15762194432*x^17
      + 8323596288*x^16 - 4088397824*x^15 + 1868562432*x^14 - 794296320*x^13 + 312606720*x^12
      - 113180672*x^11 + 37617664*x^10 - 11288576*x^9 + 2826240*x^8 - 389120*x^7 - 139264*x^6
      + 175104*x^5 - 123392*x^4 + 70912*x^3 - 34432*x^2 + 14720*x - 5728) * hx

/-- `H(6 w)` for `n = 5` modulo `w^6`. -/
theorem ladderH_five_trunc {B : Type*} [CommRing B] (x : B) (hx : x ^ 6 = 0) :
    ladderH 5 (3 * x) x (1 - 3 * x + 9 * x ^ 2 - 27 * x ^ 3 + 81 * x ^ 4 - 243 * x ^ 5)
      (1 + 2 * x + 4 * x ^ 2 + 8 * x ^ 3 + 16 * x ^ 4 + 32 * x ^ 5) =
      1 - 30 * x + 390 * x ^ 2 - 2880 * x ^ 3 + 15795 * x ^ 4 - 73710 * x ^ 5 := by
  simp only [ladderH, ladderD]
  linear_combination (4929033702345897060*x^35 - 13611522052979906400*x^34
      + 19764245268775444185*x^33 - 20642694328978392915*x^32 + 17514804785844698955*x^31
      - 12866353007793556005*x^30 + 8474484122588822310*x^29 - 5095337988044847330*x^28
      + 2828843353980546795*x^27 - 1462945119843544785*x^26 + 709788773655267210*x^25
      - 324602696596796280*x^24 + 140280281466707070*x^23 - 57418923187451205*x^22
      + 22301024609509020*x^21 - 8227797207560820*x^20 + 2884101536555730*x^19
      - 960409983933090*x^18 + 304207195731345*x^17 - 91780929629055*x^16 + 26441112195900*x^15
      - 7259263967610*x^14 + 1882689691410*x^13 - 460773845730*x^12 + 104925161430*x^11
      - 20910096510*x^10 + 2742874195*x^9 + 398517605*x^8 - 502263990*x^7 + 259731360*x^6
      - 109340550*x^5 + 41055480*x^4 - 14047980*x^3 + 4331590*x^2 - 1202850*x + 310311) * hx

/-- The coefficients `h_0, …, h_4` of `H(z)` for `n = 4`. -/
theorem coeff_ladderSeries_four {j : ℕ} (hj : j < 5) :
    coeff j (ladderSeries 4) = coeff j (C 1 * X ^ 0 + C (-16) * X ^ 1 + C 120 * X ^ 2 +
      C (-560) * X ^ 3 + C (1952 : ℚ) * X ^ 4) / 2 ^ j := by
  have hr : rescale (2 : ℚ) (ladderSeries 4) =
      ladderH 4 (2 * X) X (geomSeries (-2)) (geomSeries 2) := by
    rw [rescale_ladderSeries_gen]
    norm_num [map_ofNat C 2]
  set π := Ideal.Quotient.mk (Ideal.span {(X : ℚ⟦X⟧) ^ 5})
  have hx : π X ^ 5 = 0 := by
    rw [← map_pow, Ideal.Quotient.eq_zero_iff_mem]
    exact Ideal.mem_span_singleton_self _
  have hq : π (rescale (2 : ℚ) (ladderSeries 4)) =
      π (C 1 * X ^ 0 + C (-16) * X ^ 1 + C 120 * X ^ 2 +
      C (-560) * X ^ 3 + C (1952 : ℚ) * X ^ 4) := by
    rw [hr, map_ladderH, mk_geomSeries, mk_geomSeries]
    simp only [Finset.sum_range_succ, Finset.sum_range_zero, map_add, map_mul, map_pow, map_neg,
      map_ofNat, map_one, map_neg, zero_add, pow_zero]
    convert ladderH_four_trunc (π X) hx using 2 <;> ring
  have := coeff_eq_of_mk_eq hq hj
  rw [coeff_rescale] at this
  rw [← this]
  field_simp

/-- Sanity check of the closed form: `g_4(-2) = 24`. -/
theorem ladderTwo_four : ladderTwo 4 = 24 := by
  rw [ladderTwo, ladderS, mul_comm (rescale _ _), coeff_mul,
    Finset.Nat.sum_antidiagonal_eq_sum_range_succ (fun i j => coeff i (ladderSeries 4) *
      coeff j (rescale _ (exp ℚ)))]
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add]
  rw [coeff_ladderSeries_four (by norm_num), coeff_ladderSeries_four (by norm_num),
    coeff_ladderSeries_four (by norm_num), coeff_ladderSeries_four (by norm_num),
    coeff_ladderSeries_four (by norm_num)]
  simp only [LinearMap.map_add, coeff_C_mul_X_pow, coeff_rescale, coeff_exp,
    Algebra.algebraMap_self, RingHom.id_apply]
  norm_num [Nat.factorial]

/-- The coefficients `h_0, …, h_5` of `H(z)` for `n = 5`. -/
theorem coeff_ladderSeries_five {j : ℕ} (hj : j < 6) :
    coeff j (ladderSeries 5) = coeff j (C 1 * X ^ 0 + C (-30) * X ^ 1 + C 390 * X ^ 2 +
      C (-2880) * X ^ 3 + C 15795 * X ^ 4 + C (-73710 : ℚ) * X ^ 5) / 6 ^ j := by
  have hr : rescale (6 : ℚ) (ladderSeries 5) =
      ladderH 5 (3 * X) X (geomSeries (-3)) (geomSeries 2) := by
    rw [rescale_ladderSeries_gen]
    norm_num [map_ofNat C 3]
  set π := Ideal.Quotient.mk (Ideal.span {(X : ℚ⟦X⟧) ^ 6})
  have hx : π X ^ 6 = 0 := by
    rw [← map_pow, Ideal.Quotient.eq_zero_iff_mem]
    exact Ideal.mem_span_singleton_self _
  have hq : π (rescale (6 : ℚ) (ladderSeries 5)) =
      π (C 1 * X ^ 0 + C (-30) * X ^ 1 + C 390 * X ^ 2 +
      C (-2880) * X ^ 3 + C 15795 * X ^ 4 + C (-73710 : ℚ) * X ^ 5) := by
    rw [hr, map_ladderH, mk_geomSeries, mk_geomSeries]
    simp only [Finset.sum_range_succ, Finset.sum_range_zero, map_add, map_mul, map_pow, map_neg,
      map_ofNat, map_one, map_neg, zero_add, pow_zero]
    convert ladderH_five_trunc (π X) hx using 2 <;> ring
  have := coeff_eq_of_mk_eq hq hj
  rw [coeff_rescale] at this
  rw [← this]
  field_simp

/-- Sanity check of the closed form: `g_5(-2) = 23976`. -/
theorem ladderTwo_five : ladderTwo 5 = 23976 := by
  rw [ladderTwo, ladderS, mul_comm (rescale _ _), coeff_mul,
    Finset.Nat.sum_antidiagonal_eq_sum_range_succ (fun i j => coeff i (ladderSeries 5) *
      coeff j (rescale _ (exp ℚ)))]
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add]
  rw [coeff_ladderSeries_five (by norm_num), coeff_ladderSeries_five (by norm_num),
    coeff_ladderSeries_five (by norm_num), coeff_ladderSeries_five (by norm_num),
    coeff_ladderSeries_five (by norm_num), coeff_ladderSeries_five (by norm_num)]
  simp only [LinearMap.map_add, coeff_C_mul_X_pow, coeff_rescale, coeff_exp,
    Algebra.algebraMap_self, RingHom.id_apply]
  norm_num [Nat.factorial]

end SmallValues

end AlonTarsiOrders
