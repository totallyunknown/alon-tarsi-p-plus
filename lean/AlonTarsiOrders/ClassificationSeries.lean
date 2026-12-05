/-
Copyright (c) 2026 Nils Juenemann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Nils Juenemann
-/
import AlonTarsiOrders.SecondDigit

/-!
# The two forms of the generating function of Theorem 5.5

Theorem 5.5 of the paper writes `S_n = n! [z^n] e^{n(n-1) z/(n-3)} (1-2y)/(1+x)^3 𝒟'(z)` with
`𝒟' = (1 + m + h + p)^2 + J`, where (in the notation of the paper `m = M`, `h = M'`, `p = C`)
`m = -n x + (n-1) y`, `h = -x y/(1+x)`, `p = 2 y^2/((1+x)(1-2y))`,
`J = x - y^2/((1+x)^2 (1-2y)^2) - x^2/(1+x)`,
and `x = α z`, `y = β z`, `α = 1/(n-3)`, `β = 1/((n-2)(n-3))` (`leibnizD`, `leibnizSeries`). This is the form
produced by the Leibniz expansion (see `AlonTarsiOrders.Classification`). The definitions `AlonTarsiOrders.ladderD`,
`AlonTarsiOrders.ladderSeries` and `AlonTarsiOrders.ladderS` of `SecondDigit`, on which `TheoremFiveSix` and the
reduction modulo `p ^ 2` are built, use an equivalent form `(1-2y)/(1+x) 𝒟(z)` with the bounded part
`𝒟 = (1 + M + G₁ + G₂)^2 + n y + 2 (H₁ + H₂) + T₁ + T₂ + T₃ + T₄` (here `M = -n x`), which does not appear in the
paper. This file proves that the two series agree (`ladderSeries_eq_leibnizSeries`, `𝒟 = 𝒟' / (1+x)^2`), using
`x = (n-2) y`.

## Meaning of the terms of `𝒟'`

Free structures (the factor `e^{n(n-1)z/(n-3)} (1-2y)/(1+x)^3`): isolated vertices fixed by `π`, cycles of `π` used
entirely by `σ`, entirely by `τ`, or consisting of common arcs, and cycles of common arcs on vertices fixed by `π`.
Special structures: `m` a mark of one layer on an isolated vertex, `h` a mark of one layer on a cycle of `π` used by
the other layer, `p` a cycle of `π` used by one layer whose common arcs form one block (a path of the other layer),
and `J` the structures carrying both layers' path or mark: both marks on one isolated vertex (`x`), a cycle of `π`
with one run of each layer (`-y^2/((1+x)^2(1-2y)^2)`), a path of common arcs on vertices fixed by `π`
(`-x^2/(1+x)`).
-/

namespace AlonTarsiOrders

open PowerSeries

section Generic

variable {A : Type*} [CommRing A]

/-- The bounded part `𝒟' = (1 + m + h + p)^2 + J` of the Leibniz route, as a polynomial in `n`, `x`, `y` and the
inverses `i₁ = 1/(1+x)`, `i₂ = 1/(1-2y)`. -/
def leibnizD (n x y i₁ i₂ : A) : A :=
  let m := -n * x + (n - 1) * y
  let h := -x * y * i₁
  let p := 2 * y ^ 2 * i₂ * i₁
  let J := x - y ^ 2 * i₁ ^ 2 * i₂ ^ 2 - x ^ 2 * i₁
  (1 + m + h + p) ^ 2 + J

/-- Ring homomorphisms commute with `ladderD`. -/
theorem map_ladderD {B : Type*} [CommRing B] (f : A →+* B) (n x y i₁ i₂ : A) :
    f (ladderD n x y i₁ i₂) = ladderD (f n) (f x) (f y) (f i₁) (f i₂) := by
  simp [ladderD, map_ofNat f 2]

/-- Ring homomorphisms commute with `leibnizD`. -/
theorem map_leibnizD {B : Type*} [CommRing B] (f : A →+* B) (n x y i₁ i₂ : A) :
    f (leibnizD n x y i₁ i₂) = leibnizD (f n) (f x) (f y) (f i₁) (f i₂) := by
  simp [leibnizD, map_ofNat f 2]

end Generic

/-- The identity `𝒟 = 𝒟' / (1+x)^2` in a field, for `x = (n-2) y`. -/
theorem ladderD_eq_leibnizD_field {K : Type*} [Field K] (n y : K) (h₁ : 1 + (n - 2) * y ≠ 0)
    (h₂ : 1 - 2 * y ≠ 0) :
    ladderD n ((n - 2) * y) y (1 + (n - 2) * y)⁻¹ (1 - 2 * y)⁻¹ =
      ((1 + (n - 2) * y)⁻¹) ^ 2 * leibnizD n ((n - 2) * y) y (1 + (n - 2) * y)⁻¹ (1 - 2 * y)⁻¹ := by
  simp only [ladderD, leibnizD]
  field_simp
  ring

/-- The series `(1-2y)/(1+x)^3 · 𝒟'` of the Leibniz route over `ℚ`. -/
noncomputable def leibnizSeries (n : ℕ) : ℚ⟦X⟧ :=
  let α : ℚ := 1 / ((n : ℚ) - 3)
  let β : ℚ := 1 / (((n : ℚ) - 2) * ((n : ℚ) - 3))
  let x : ℚ⟦X⟧ := C α * X
  let y : ℚ⟦X⟧ := C β * X
  (1 - 2 * y) * (1 + x)⁻¹ ^ 3 * leibnizD (n : ℚ⟦X⟧) x y (1 + x)⁻¹ (1 - 2 * y)⁻¹

/-- The two forms of the series of Theorem 5.5 agree: `(1-2y)/(1+x) 𝒟 = (1-2y)/(1+x)^3 𝒟'` for `n ≥ 4`. -/
theorem ladderSeries_eq_leibnizSeries {n : ℕ} (hn : 4 ≤ n) : ladderSeries n = leibnizSeries n := by
  have hn' : (4 : ℚ) ≤ n := by exact_mod_cast hn
  have h2 : (n : ℚ) - 2 ≠ 0 := by intro h; linarith
  have h3 : (n : ℚ) - 3 ≠ 0 := by intro h; linarith
  set β : ℚ := 1 / (((n : ℚ) - 2) * ((n : ℚ) - 3)) with hβ
  set y : ℚ⟦X⟧ := C β * X with hy
  have hα : C (1 / ((n : ℚ) - 3)) * X = ((n : ℚ⟦X⟧) - 2) * y := by
    have : (1 / ((n : ℚ) - 3)) = ((n : ℚ) - 2) * β := by
      rw [hβ]; field_simp
    rw [this, hy, map_mul, ← map_natCast (C (R := ℚ)) n, ← map_ofNat (C (R := ℚ)) 2, ← map_sub]
    ring
  simp only [ladderSeries, leibnizSeries]
  rw [hα]
  set N : ℚ⟦X⟧ := (n : ℚ⟦X⟧) with hN
  have hcs : constantCoeff (1 + (N - 2) * y) ≠ 0 := by simp [hy, hN]
  have hct : constantCoeff (1 - 2 * y) ≠ 0 := by simp [hy]
  have hs := PowerSeries.mul_inv_cancel _ hcs
  have ht := PowerSeries.mul_inv_cancel _ hct
  apply IsFractionRing.injective ℚ⟦X⟧ (FractionRing ℚ⟦X⟧)
  set φ := algebraMap ℚ⟦X⟧ (FractionRing ℚ⟦X⟧) with hφ
  have hinj := IsFractionRing.injective ℚ⟦X⟧ (FractionRing ℚ⟦X⟧)
  have hs0 : φ (1 + (N - 2) * y) ≠ 0 := fun h => by
    have := congrArg constantCoeff (hinj (h.trans (map_zero φ).symm)); simp [hy, hN] at this
  have ht0 : φ (1 - 2 * y) ≠ 0 := fun h => by
    have := congrArg constantCoeff (hinj (h.trans (map_zero φ).symm)); simp [hy] at this
  have hsi : φ (1 + (N - 2) * y)⁻¹ = (φ (1 + (N - 2) * y))⁻¹ :=
    eq_inv_of_mul_eq_one_right (by rw [← map_mul, hs, map_one])
  have hti : φ (1 - 2 * y)⁻¹ = (φ (1 - 2 * y))⁻¹ :=
    eq_inv_of_mul_eq_one_right (by rw [← map_mul, ht, map_one])
  rw [map_mul, map_mul, map_mul, map_mul, map_pow, map_ladderD, map_leibnizD, hsi, hti]
  have e1 : φ (1 + (N - 2) * y) = 1 + (φ N - 2) * φ y := by simp [map_ofNat φ 2]
  have e2 : φ (1 - 2 * y) = 1 - 2 * φ y := by simp [map_ofNat φ 2]
  have e3 : φ ((N - 2) * y) = (φ N - 2) * φ y := by simp [map_ofNat φ 2]
  rw [e1, e2, e3]
  rw [e1] at hs0
  rw [e2] at ht0
  rw [ladderD_eq_leibnizD_field _ _ hs0 ht0]
  ring

/-- `S_n` of Theorem 5.5 in the form stated in the paper:
`S_n = n! [z^n] e^{n(n-1) z/(n-3)} (1-2y)/(1+x)^3 𝒟'(z)` for `n ≥ 4`. -/
theorem ladderS_eq_leibniz {n : ℕ} (hn : 4 ≤ n) :
    ladderS n = (n.factorial : ℚ) *
      coeff n (rescale ((n : ℚ) * ((n : ℚ) - 1) / ((n : ℚ) - 3)) (exp ℚ) * leibnizSeries n) := by
  rw [ladderS, ladderSeries_eq_leibnizSeries hn]

end AlonTarsiOrders
