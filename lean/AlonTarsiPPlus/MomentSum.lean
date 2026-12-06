/-
Copyright (c) 2026 Nils Juenemann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Nils Juenemann
-/
import Mathlib
import AlonTarsiPPlus.ScalingSeries
import AlonTarsiPPlus.SourceCriterion

/-!
# The moment series `H_P` (Section 3.6) and its coefficients (Lemma 3.12)

Notation of Section 3.6, with `r = 4`: `β = 1 + 36 z`, `κ = (1 - 72 z)/β`, `x = z κ^2 e_4` and
`B_d(x) = Σ_j (-x)^j / (j! (j + d)!)`. A charge-balanced monomial is `μ = t^a u^b T^d λ^α` with `d = |a - b|` and
`α ∈ ℕ^4`; it is given by `(a, b, α)` (`ChargeMonomial`), and `M = max(a, b)`. A charge-balanced polynomial with
rational coefficients is a finitely supported `P : ChargeMonomial →₀ ℚ`.

* `diag` ((3.7)): `Diag(μ) = (-1)^{max(b-a,0)} z^M κ^d e_4^d λ^α B_d(x)`, and `diagPoly P` its linear extension;
* `momentHPoly` ((3.8)): `H_P(z) = β^{-49} 𝓜_4[e^{-120 z e_1 + 6 z e_2/β} Diag(P)]`, with `𝓜_4 = Z_4 R_4` applied
  coefficientwise (`mapM`); `momentH a b α` is `H_μ`, and `momentHPoly_eq_sum`: `H_P = Σ_μ P_μ H_μ`;
* `coeff_momentH` (**Lemma 3.12 (a)**): with `𝓜(α, k, l) = 𝓜_4(λ^α e_4^k e_2^l)` (`weightM`) and the integers
  `G_q(k_1, k_2, k_3) = [z^q] (1 - 72 z)^{k_1} (1 + 36 z)^{-k_2} (1 + 120 z)^{-k_3}` (`gCoeff`),
  `[z^n] H_μ = Σ_{j, l ≥ 0, M + j + l ≤ n} (-1)^{j + max(b-a,0)} 6^l 𝓜(α, d + j, l) / (j! (j + d)! l!)
  G_{n-M-j-l}(d + 2j, 49 + d + 2j + l, 28 + |α| + 4(d + j) + 2l)`, which is (3.10);
* `factorial_dvd_weightM`, `hInt`, `coeff_momentH_eq_hInt` (**Lemma 3.12 (b)**): `j! (j + d)! l!` divides
  `𝓜(α, d + j, l)` (Part I, Lemma 6.1, with `g = e_2`), so `H_μ` has integer coefficients `hInt a b α n`.

Formal power series are those of Mathlib. `geo c = Σ c^n z^n` is `(1 - c z)^{-1}` (`one_sub_mul_geo`), so `β^{-1}` is
`geo (-36)`; `expS c = Σ c^n z^n / n!` is `e^{c z}`; `substX φ G = Σ_k φ_k (z G)^k` is the substitution `φ(z G)`, so
`e^{6 z e_2/β} = substX expSeries1 (6 e_2 β^{-1})` and `B_d(z κ^2 e_4) = substX (seriesB d) (κ^2 e_4)`. The exponential
of the sum is written as the product `e^{-120 z e_1} e^{6 z e_2/β}`.
-/

namespace AlonTarsiPPlus

open Finset
open scoped Nat

/-! ### Definitions of Section 3.6 -/

/-- `𝓜_4` applied coefficientwise to a power series in `z`. -/
noncomputable def mapM (F : PowerSeries Lam) : PowerSeries ℚ :=
  PowerSeries.mk fun n => radialMomentQ (PowerSeries.coeff n F)

theorem mapM_add (F G : PowerSeries Lam) : mapM (F + G) = mapM F + mapM G := by
  ext n
  simp [mapM, radialMomentQ_add]

theorem mapM_smul (c : ℚ) (F : PowerSeries Lam) : mapM (c • F) = c • mapM F := by
  ext n
  simp [mapM, radialMomentQ_smul]

theorem mapM_sum {κ : Type*} (s : Finset κ) (F : κ → PowerSeries Lam) :
    mapM (∑ i ∈ s, F i) = ∑ i ∈ s, mapM (F i) := by
  ext n
  simp [mapM, map_sum, radialMomentQ_sum]

/-- `e_2` with integer coefficients. -/
noncomputable abbrev eTwo : MvPolynomial (Fin 4) ℤ := MvPolynomial.esymm (Fin 4) ℤ 2

/-- `κ = (1 - 72 z)/β`, `β = 1 + 36 z`. -/
noncomputable def kappa : PowerSeries ℚ := (1 - PowerSeries.C (72 : ℚ) * PowerSeries.X) * geo (-36 : ℚ)

/-- `B_d(x) = Σ_j (-x)^j / (j! (j + d)!)`, as a power series in `x`. -/
noncomputable def seriesB (d : ℕ) : PowerSeries ℚ :=
  PowerSeries.mk fun j => (-1 : ℚ) ^ j / ((j ! : ℚ) * ((j + d)! : ℚ))

/-- `e^x = Σ x^n / n!`, as a power series in `x`. -/
noncomputable def expSeries1 : PowerSeries ℚ := PowerSeries.mk fun n => ((n ! : ℚ))⁻¹

/-- `d = |a - b|`. -/
def shiftD (a b : ℕ) : ℕ := max a b - min a b

/-- The charge-balanced monomials `μ = t^a u^b T^{|a-b|} λ^α`, given by `(a, b, α)`. -/
abbrev ChargeMonomial := ℕ × ℕ × (Fin 4 →₀ ℕ)

/-- (3.7): `Diag(μ) = (-1)^{max(b-a,0)} z^M κ^d e_4^d λ^α B_d(z κ^2 e_4)` for `μ = t^a u^b T^d λ^α`. -/
noncomputable def diag (a b : ℕ) (α : Fin 4 →₀ ℕ) : PowerSeries Lam :=
  PowerSeries.C ((-1 : Lam) ^ (b - a)) * PowerSeries.X ^ max a b * toLam (kappa ^ shiftD a b) *
    PowerSeries.C (toQ (eTop 4 ^ shiftD a b * MvPolynomial.monomial α 1)) *
    substX (seriesB (shiftD a b)) (toLam (kappa ^ 2) * PowerSeries.C (toQ (eTop 4)))

/-- `Diag(P)` for a charge-balanced polynomial `P` with rational coefficients (linear extension of (3.7)). -/
noncomputable def diagPoly (P : ChargeMonomial →₀ ℚ) : PowerSeries Lam :=
  P.sum fun μ c => c • diag μ.1 μ.2.1 μ.2.2

/-- The factor `e^{-120 z e_1} e^{6 z e_2/β}` of (3.8). -/
noncomputable def expFactor : PowerSeries Lam :=
  expS (-120 * toQ (eOne 4)) * substX expSeries1 (PowerSeries.C (6 * toQ eTwo) * toLam (geo (-36 : ℚ)))

/-- (3.8): `H_P(z) = β^{-49} 𝓜_4[e^{-120 z e_1 + 6 z e_2/β} Diag(P)]`. -/
noncomputable def momentHPoly (P : ChargeMonomial →₀ ℚ) : PowerSeries ℚ :=
  geo (-36 : ℚ) ^ 49 * mapM (expFactor * diagPoly P)

/-- The integrand `e^{-120 z e_1} e^{6 z e_2/β} Diag(μ)` of a monomial. -/
noncomputable def integrand (a b : ℕ) (α : Fin 4 →₀ ℕ) : PowerSeries Lam := expFactor * diag a b α

/-- `H_μ` for a monomial `μ = t^a u^b T^d λ^α`: (3.8) with `P = μ`. -/
noncomputable def momentH (a b : ℕ) (α : Fin 4 →₀ ℕ) : PowerSeries ℚ := geo (-36 : ℚ) ^ 49 * mapM (integrand a b α)

/-- `H_P = Σ_μ P_μ H_μ`: (3.8) is linear in `P`. -/
theorem momentHPoly_eq_sum (P : ChargeMonomial →₀ ℚ) :
    momentHPoly P = P.sum fun μ c => c • momentH μ.1 μ.2.1 μ.2.2 := by
  simp only [momentHPoly, diagPoly, Finsupp.sum, mul_sum, mul_smul_comm, mapM_sum, mapM_smul, momentH, integrand]

/-- `(1 - 72 z)^{k_1} (1 + 36 z)^{-k_2} (1 + 120 z)^{-k_3}` with integer coefficients. -/
noncomputable def gSeries (k₁ k₂ k₃ : ℕ) : PowerSeries ℤ :=
  (1 - PowerSeries.C (72 : ℤ) * PowerSeries.X) ^ k₁ * geo (-36 : ℤ) ^ k₂ * geo (-120 : ℤ) ^ k₃

/-- `G_q(k_1, k_2, k_3) = [z^q] (1 - 72 z)^{k_1} (1 + 36 z)^{-k_2} (1 + 120 z)^{-k_3}`, an integer. -/
noncomputable def gCoeff (q k₁ k₂ k₃ : ℕ) : ℤ := PowerSeries.coeff q (gSeries k₁ k₂ k₃)

/-- The radial weight `𝓜(α, k, l) = 𝓜_4(λ^α e_4^k e_2^l) = Z_4 R_4(λ^α e_4^k e_2^l)`. -/
noncomputable def weightM (α : Fin 4 →₀ ℕ) (k l : ℕ) : ℤ :=
  radialMoment 4 (MvPolynomial.monomial α 1 * eTop 4 ^ k * eTwo ^ l)

/-! ### Homogeneity -/

theorem isHomogeneous_eTop : (eTop 4).IsHomogeneous 4 := by
  have := MvPolynomial.IsHomogeneous.prod (σ := Fin 4) (R := ℤ) univ (fun i => MvPolynomial.X i) (fun _ => 1)
    (fun i _ => MvPolynomial.isHomogeneous_X ℤ i)
  simpa [eTop] using this

theorem isHomogeneous_eTwo : eTwo.IsHomogeneous 2 := by
  refine MvPolynomial.IsHomogeneous.sum _ _ _ fun t ht => ?_
  have := MvPolynomial.IsHomogeneous.prod (σ := Fin 4) (R := ℤ) t (fun i => MvPolynomial.X i) (fun _ => 1)
    (fun i _ => MvPolynomial.isHomogeneous_X ℤ i)
  simpa [(mem_powersetCard.1 ht).2] using this

theorem isHomogeneous_hpoly (α : Fin 4 →₀ ℕ) (k l : ℕ) :
    (MvPolynomial.monomial α 1 * eTop 4 ^ k * eTwo ^ l).IsHomogeneous (α.degree + 4 * k + 2 * l) := by
  have h := ((MvPolynomial.isHomogeneous_monomial (R := ℤ) (1 : ℤ) (rfl : α.degree = α.degree)).mul
    (isHomogeneous_eTop.pow k)).mul (isHomogeneous_eTwo.pow l)
  convert h using 1

theorem eTwo_coeff_zero : eTwo.coeff 0 = 0 :=
  isHomogeneous_eTwo.coeff_eq_zero (by simp)

/-! ### Lemma 3.12 (a) -/

section MomentSum

variable (a b : ℕ) (α : Fin 4 →₀ ℕ)

/-- The scalar factor `κ^{d + 2j} β^{-l}`. -/
noncomputable def psiS (d j l : ℕ) : PowerSeries ℚ := kappa ^ (d + 2 * j) * geo (-36 : ℚ) ^ l

/-- The coefficient `(-1)^{max(b-a,0)} 6^l / l! · (-1)^j / (j! (j + d)!)`. -/
noncomputable def cJL (j l : ℕ) : ℚ :=
  (-1 : ℚ) ^ (b - a) * 6 ^ l * ((l ! : ℚ))⁻¹ * ((-1 : ℚ) ^ j / ((j ! : ℚ) * ((j + shiftD a b)! : ℚ)))

/-- The exponent `28 + |α| + 4(d + j) + 2l`. -/
def hdeg (d j l : ℕ) : ℕ := 28 + α.degree + 4 * (d + j) + 2 * l

theorem coeff_mapM_integrand (n : ℕ) :
    PowerSeries.coeff n (mapM (integrand a b α)) =
      ∑ l ∈ range (n + 1), ∑ j ∈ range (n - l + 1),
        if max a b ≤ n - l - j then
          cJL a b j l * (weightM α (shiftD a b + j) l : ℚ) *
            PowerSeries.coeff (n - l - j - max a b)
              (psiS (shiftD a b) j l * geo (-120 : ℚ) ^ hdeg α (shiftD a b) j l)
        else 0 := by
  set d := shiftD a b
  set M := max a b
  set c : Lam := -120 * toQ (eOne 4)
  set Gl : PowerSeries Lam := PowerSeries.C (6 * toQ eTwo) * toLam (geo (-36 : ℚ))
  set Gj : PowerSeries Lam := toLam (kappa ^ 2) * PowerSeries.C (toQ (eTop 4))
  set Rest : PowerSeries Lam := expS c * PowerSeries.C ((-1 : Lam) ^ (b - a)) * PowerSeries.X ^ M *
    toLam (kappa ^ d) * PowerSeries.C (toQ (eTop 4 ^ d * MvPolynomial.monomial α 1))
  have e1 : integrand a b α = substX expSeries1 Gl * (substX (seriesB d) Gj * Rest) := by
    simp only [integrand, expFactor, diag, Gl, Gj, Rest, c, d, M]
    ring
  rw [mapM, PowerSeries.coeff_mk, e1, coeff_substX_mul, radialMomentQ_sum]
  refine sum_congr rfl fun l hl => ?_
  rw [radialMomentQ_smul, show Gl ^ l * (substX (seriesB d) Gj * Rest) =
      substX (seriesB d) Gj * (Gl ^ l * Rest) by ring, coeff_substX_mul, radialMomentQ_sum, mul_sum]
  refine sum_congr rfl fun j hj => ?_
  rw [radialMomentQ_smul]
  have e2 : Gj ^ j * (Gl ^ l * Rest) = PowerSeries.X ^ M *
      (toLam (PowerSeries.C ((-1 : ℚ) ^ (b - a) * 6 ^ l) * psiS d j l) *
        (PowerSeries.C (toQ (MvPolynomial.monomial α 1 * eTop 4 ^ (d + j) * eTwo ^ l)) * expS c)) := by
    simp only [Gj, Gl, Rest, psiS, map_mul, map_pow, map_neg, map_one, map_ofNat]
    ring
  rw [e2, PowerSeries.coeff_X_pow_mul']
  simp only [expSeries1, seriesB, PowerSeries.coeff_mk]
  split_ifs with h1
  · rw [radialMomentQ_coeff_scaling _ (isHomogeneous_hpoly α (d + j) l), mul_assoc, PowerSeries.coeff_C_mul]
    simp only [cJL, weightM, hdeg, d]
    rw [show 28 + (α.degree + 4 * (shiftD a b + j) + 2 * l) =
      28 + α.degree + 4 * (shiftD a b + j) + 2 * l by ring]
    ring
  · simp [radialMomentQ_zero]

end MomentSum

theorem sum_range_succ_eq_of_vanish {A : Type*} [AddCommMonoid A] {m N : ℕ} (h : m ≤ N) {G : ℕ → A}
    (hz : ∀ l, m < l → l ≤ N → G l = 0) : ∑ l ∈ range (N + 1), G l = ∑ l ∈ range (m + 1), G l := by
  symm
  refine sum_subset (range_subset_range.2 (by omega)) fun l hl hl' => ?_
  rw [mem_range, not_lt] at hl'
  rw [mem_range] at hl
  exact hz l (by omega) (by omega)

theorem map_gSeries (k₁ k₂ k₃ : ℕ) :
    PowerSeries.map (Int.castRingHom ℚ) (gSeries k₁ k₂ k₃) =
      (1 - PowerSeries.C (72 : ℚ) * PowerSeries.X) ^ k₁ * geo (-36 : ℚ) ^ k₂ * geo (-120 : ℚ) ^ k₃ := by
  rw [gSeries, map_mul, map_mul, map_pow, map_pow, map_pow, map_sub, map_one, map_mul, PowerSeries.map_C,
    PowerSeries.map_X, map_geo, map_geo]
  norm_num

section MomentSum2

variable (a b : ℕ) (α : Fin 4 →₀ ℕ)

/-- **Lemma 3.12 (a)**, formula (3.10). For `μ = t^a u^b T^d λ^α` with `d = |a - b|` and `M = max(a, b)`,
`[z^n] H_μ = Σ_{j, l ≥ 0, M + j + l ≤ n} (-1)^{j + max(b-a,0)} 6^l 𝓜(α, d + j, l) / (j! (j + d)! l!)
G_{n-M-j-l}(d + 2j, 49 + d + 2j + l, 28 + |α| + 4(d + j) + 2l)`; the integers `G_q` are `gCoeff`. -/
theorem coeff_momentH (n : ℕ) :
    PowerSeries.coeff n (momentH a b α) =
      ∑ j ∈ range (n + 1), ∑ l ∈ range (n + 1),
        if max a b + j + l ≤ n then
          (-1 : ℚ) ^ (j + (b - a)) * 6 ^ l * (weightM α (shiftD a b + j) l : ℚ) /
              ((j ! : ℚ) * ((j + shiftD a b)! : ℚ) * (l ! : ℚ)) *
            (gCoeff (n - (max a b + j + l)) (shiftD a b + 2 * j) (49 + shiftD a b + 2 * j + l)
              (28 + α.degree + 4 * (shiftD a b + j) + 2 * l) : ℚ)
        else 0 := by
  set F : PowerSeries ℚ := ∑ l ∈ range (n + 1), ∑ j ∈ range (n + 1),
    PowerSeries.C (cJL a b j l * (weightM α (shiftD a b + j) l : ℚ)) * PowerSeries.X ^ (max a b + j + l) *
      (psiS (shiftD a b) j l * geo (-120 : ℚ) ^ hdeg α (shiftD a b) j l) with hF
  have hT : ∀ m, PowerSeries.coeff m F = ∑ l ∈ range (n + 1), ∑ j ∈ range (n + 1),
      if max a b + j + l ≤ m then cJL a b j l * (weightM α (shiftD a b + j) l : ℚ) *
        PowerSeries.coeff (m - (max a b + j + l))
          (psiS (shiftD a b) j l * geo (-120 : ℚ) ^ hdeg α (shiftD a b) j l) else 0 := by
    intro m
    simp only [hF, map_sum]
    refine sum_congr rfl fun l _ => sum_congr rfl fun j _ => ?_
    rw [mul_assoc, PowerSeries.coeff_C_mul, PowerSeries.coeff_X_pow_mul']
    split_ifs <;> simp
  have htr : ∀ m ≤ n, PowerSeries.coeff m (mapM (integrand a b α)) = PowerSeries.coeff m F := by
    intro m hm
    rw [coeff_mapM_integrand, hT, sum_range_succ_eq_of_vanish hm]
    · refine sum_congr rfl fun l hl => ?_
      rw [mem_range] at hl
      rw [sum_range_succ_eq_of_vanish (show m - l ≤ n by omega)]
      · refine sum_congr rfl fun j hj => ?_
        rw [mem_range] at hj
        by_cases h : max a b ≤ m - l - j
        · rw [if_pos h, if_pos (by omega), show m - l - j - max a b = m - (max a b + j + l) by omega]
        · rw [if_neg h, if_neg (by omega)]
      · intro j hj1 _
        rw [if_neg (by omega)]
    · intro l hl1 _
      exact sum_eq_zero fun j _ => if_neg (by omega)
  have hK : PowerSeries.coeff n (momentH a b α) = PowerSeries.coeff n (F * geo (-36 : ℚ) ^ 49) := by
    rw [momentH, mul_comm (geo (-36 : ℚ) ^ 49)]
    exact coeff_mul_congr htr
  rw [hK, hF, sum_mul, map_sum, sum_comm]
  refine sum_congr rfl fun l _ => ?_
  rw [sum_mul, map_sum]
  refine sum_congr rfl fun j _ => ?_
  rw [show PowerSeries.C (cJL a b j l * (weightM α (shiftD a b + j) l : ℚ)) *
        PowerSeries.X ^ (max a b + j + l) *
        (psiS (shiftD a b) j l * geo (-120 : ℚ) ^ hdeg α (shiftD a b) j l) * geo (-36 : ℚ) ^ 49 =
      PowerSeries.C (cJL a b j l * (weightM α (shiftD a b + j) l : ℚ)) *
        (PowerSeries.X ^ (max a b + j + l) * PowerSeries.map (Int.castRingHom ℚ)
          (gSeries (shiftD a b + 2 * j) (49 + shiftD a b + 2 * j + l) (hdeg α (shiftD a b) j l))) by
    rw [map_gSeries, psiS, kappa, mul_pow]
    ring]
  rw [PowerSeries.coeff_C_mul, PowerSeries.coeff_X_pow_mul']
  split_ifs with h
  · rw [PowerSeries.coeff_map, gCoeff, hdeg, cJL]
    have hden : ((j ! : ℚ) * ((j + shiftD a b)! : ℚ) * (l ! : ℚ)) ≠ 0 := by positivity
    simp only [eq_intCast]
    field_simp
    ring
  · rw [mul_zero]

end MomentSum2

/-! ### Lemma 3.12 (b) -/

/-- **Lemma 3.12 (b)**, divisibility: `j! (j + d)! l!` divides `𝓜(α, d + j, l)` (the proof of Part I, Lemma 6.1, with
`g = e_2`). -/
theorem factorial_dvd_weightM (α : Fin 4 →₀ ℕ) (d j l : ℕ) :
    ((j ! * (j + d)! * l ! : ℕ) : ℤ) ∣ weightM α (d + j) l :=
  factorial_dvd_radialMoment_pow (by norm_num) eTwo eTwo_coeff_zero α d j l

/-- The integer `𝓜(α, d + j, l) / (j! (j + d)! l!)` of Lemma 3.12 (b). -/
noncomputable def weightQuot (α : Fin 4 →₀ ℕ) (d j l : ℕ) : ℤ :=
  weightM α (d + j) l / ((j ! * (j + d)! * l ! : ℕ) : ℤ)

theorem weightQuot_mul (α : Fin 4 →₀ ℕ) (d j l : ℕ) :
    ((j ! * (j + d)! * l ! : ℕ) : ℤ) * weightQuot α d j l = weightM α (d + j) l :=
  Int.mul_ediv_cancel' (factorial_dvd_weightM α d j l)

/-- The coefficient `[z^n] H_μ` as an integer (Lemma 3.12 (b)). -/
noncomputable def hInt (a b : ℕ) (α : Fin 4 →₀ ℕ) (n : ℕ) : ℤ :=
  ∑ j ∈ range (n + 1), ∑ l ∈ range (n + 1),
    if max a b + j + l ≤ n then
      (-1) ^ (j + (b - a)) * 6 ^ l * weightQuot α (shiftD a b) j l *
        gCoeff (n - (max a b + j + l)) (shiftD a b + 2 * j) (49 + shiftD a b + 2 * j + l)
          (28 + α.degree + 4 * (shiftD a b + j) + 2 * l)
    else 0

/-- **Lemma 3.12 (b).** `H_μ` has integer coefficients: `[z^n] H_μ = hInt a b α n`. -/
theorem coeff_momentH_eq_hInt (a b : ℕ) (α : Fin 4 →₀ ℕ) (n : ℕ) :
    PowerSeries.coeff n (momentH a b α) = (hInt a b α n : ℚ) := by
  rw [coeff_momentH, hInt, Int.cast_sum]
  refine sum_congr rfl fun j _ => ?_
  rw [Int.cast_sum]
  refine sum_congr rfl fun l _ => ?_
  split_ifs
  · have hw := weightQuot_mul α (shiftD a b) j l
    have hden : ((j ! : ℚ) * ((j + shiftD a b)! : ℚ) * (l ! : ℚ)) ≠ 0 := by positivity
    rw [← hw]
    push_cast
    field_simp
  · simp

end AlonTarsiPPlus
