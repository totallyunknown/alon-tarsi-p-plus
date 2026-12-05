/-
Copyright (c) 2026 Nils Juenemann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Nils Juenemann
-/
import AlonTarsiOrders.ClassificationPowers
import AlonTarsiOrders.ClassificationSeries
import AlonTarsiOrders.ClassificationEGF

/-!
# The exponential generating function of the cycle weights (Theorem 5.5, Section 5.4)

The weight of a cycle of `θ` of length `l` is `cycleWeight n l ∈ ℚ[t, s]/(t², s²)`: for `l = 1` (a fixed point of
`θ`) the mark polynomial `n + 2a(n-1) + α + (s + t) m₁ + s t α`, `m₁ = -(a(n-1) + α)`, and for `l ≥ 2` the trace
combination `cycW α β l` of `ClassificationPowers`. The main result `sum_permSum_eq` evaluates
`L(∑_θ ∏_C W(#C)) = n! [z^n] e^{n(n-1)z/(n-3)} leibnizSeries n`, where `L` adds the four coefficients.

Method: the exponential formula (`derivative_egf_permSum`) gives `F' = G F` for `F = egf (permSum W)`; the explicit
candidate `e^{cz} E₀ (1 + Γ (s + t) + (J + Γ²) s t)` satisfies the same equation (`E₀ = (1-2y)/(1+x)^3`,
`Γ = m + h + p`, `J` as in `leibnizD`), by three identities in `ℚ⟦X⟧` proved in the fraction field.
-/

namespace AlonTarsiOrders

namespace ClassificationGF

open PowerSeries ClassificationPowers ClassificationEGF

/-! ### Derivatives -/

theorem deriv_mul (f g : ℚ⟦X⟧) : d⁄dX (f * g) = f * d⁄dX g + g * d⁄dX f := by
  rw [Derivation.leibniz, smul_eq_mul, smul_eq_mul]

theorem deriv_C_mul_X (a : ℚ) : d⁄dX (C a * X : ℚ⟦X⟧) = C a := by
  rw [deriv_mul, derivative_X, derivative_C]; ring

theorem deriv_inv_of_mul {f fi : ℚ⟦X⟧} (h : f * fi = 1) : d⁄dX fi = -(fi ^ 2 * d⁄dX f) := by
  have h' := congrArg (d⁄dX) h
  rw [deriv_mul, Derivation.map_one_eq_zero] at h'
  linear_combination fi * h' - d⁄dX fi * h

/-- The geometric series `1/(1 - r X)`. -/
theorem mk_pow_eq (r : ℚ) : PowerSeries.mk (fun k => r ^ k) = (1 - C r * X)⁻¹ := by
  rw [PowerSeries.eq_inv_iff_mul_eq_one (by simp)]
  ext k
  rcases k with _ | k
  · simp
  · rw [mul_sub, mul_one, map_sub, ← mul_assoc, mul_comm _ (C r), mul_assoc, coeff_C_mul, coeff_succ_mul_X]
    simp [pow_succ]; ring

theorem mul_inv_one_sub (r : ℚ) : (1 - C r * X : ℚ⟦X⟧) * (1 - C r * X)⁻¹ = 1 :=
  PowerSeries.mul_inv_cancel _ (by simp)

theorem deriv_geo (r : ℚ) : d⁄dX ((1 - C r * X)⁻¹ : ℚ⟦X⟧) = C r * (1 - C r * X)⁻¹ ^ 2 := by
  rw [deriv_inv_of_mul (mul_inv_one_sub r), map_sub, Derivation.map_one_eq_zero, deriv_C_mul_X]
  ring

/-- `∑ (k+1) r^(k+1) X^k = r/(1 - r X)^2`. -/
theorem mk_T1 (r : ℚ) : PowerSeries.mk (fun k => ((k : ℚ) + 1) * r ^ (k + 1)) = C r * (1 - C r * X)⁻¹ ^ 2 := by
  have hd : d⁄dX (PowerSeries.mk (fun k => r ^ k)) = PowerSeries.mk (fun k => ((k : ℚ) + 1) * r ^ (k + 1)) := by
    ext k; simp [coeff_derivative]; ring
  rw [← hd, mk_pow_eq, deriv_geo]

/-- `∑ (k+1)^2 r^(k+1) X^k = r/(1 - r X)^2 + 2 r^2 X/(1 - r X)^3`. -/
theorem mk_T2 (r : ℚ) : PowerSeries.mk (fun k => ((k : ℚ) + 1) ^ 2 * r ^ (k + 1)) =
    C r * (1 - C r * X)⁻¹ ^ 2 + 2 * C (r ^ 2) * X * (1 - C r * X)⁻¹ ^ 3 := by
  have hd : d⁄dX (X * PowerSeries.mk (fun k => ((k : ℚ) + 1) * r ^ (k + 1))) =
      PowerSeries.mk (fun k => ((k : ℚ) + 1) ^ 2 * r ^ (k + 1)) := by
    ext k
    rw [coeff_derivative, mul_comm X, coeff_succ_mul_X]
    simp; ring
  rw [← hd, mk_T1, pow_two, deriv_mul, derivative_X, deriv_mul, deriv_mul, derivative_C, deriv_geo, map_pow]
  ring

/-! ### Passing to the fraction field -/

/-- The fraction field of `ℚ⟦X⟧`. -/
abbrev K := FractionRing ℚ⟦X⟧

/-- The embedding into the fraction field. -/
noncomputable abbrev φ : ℚ⟦X⟧ →+* K := algebraMap ℚ⟦X⟧ K

theorem φ_injective : Function.Injective φ := IsFractionRing.injective ℚ⟦X⟧ K

instance : CharZero K := ⟨fun a b h => by
  have : φ (a : ℚ⟦X⟧) = φ (b : ℚ⟦X⟧) := by simpa using h
  have := congrArg constantCoeff (φ_injective this)
  simpa using this⟩

theorem φ_C (q : ℚ) : φ (C q) = (q : K) := eq_ratCast (φ.comp (C (R := ℚ))) q

theorem φ_ne_zero {f : ℚ⟦X⟧} (h : constantCoeff f ≠ 0) : φ f ≠ 0 := fun h' => by
  have := congrArg constantCoeff (φ_injective (h'.trans (map_zero φ).symm))
  simp at this; exact h this

theorem φ_inv {f : ℚ⟦X⟧} (h : constantCoeff f ≠ 0) : φ f⁻¹ = (φ f)⁻¹ :=
  eq_inv_of_mul_eq_one_right (by rw [← map_mul, PowerSeries.mul_inv_cancel _ h, map_one])

/-! ### The three identities in `ℚ⟦X⟧` -/

section Identities

variable (α β : ℚ)

/-- `1/(1 + α X)`. -/
noncomputable abbrev ui : ℚ⟦X⟧ := (1 + C α * X)⁻¹

/-- `1/(1 - 2 β X)`. -/
noncomputable abbrev vi : ℚ⟦X⟧ := (1 - 2 * (C β * X))⁻¹

theorem u_mul_ui : (1 + C α * X : ℚ⟦X⟧) * ui α = 1 := PowerSeries.mul_inv_cancel _ (by simp)

theorem v_mul_vi : (1 - 2 * (C β * X) : ℚ⟦X⟧) * vi β = 1 := PowerSeries.mul_inv_cancel _ (by simp)

theorem deriv_ui : d⁄dX (ui α) = -(C α * ui α ^ 2) := by
  rw [deriv_inv_of_mul (u_mul_ui α), map_add, Derivation.map_one_eq_zero, deriv_C_mul_X]; ring

theorem two_C_mul (β : ℚ) : (2 : ℚ⟦X⟧) * (C β * X) = C (2 * β) * X := by
  rw [map_mul, map_ofNat, mul_assoc]

theorem deriv_vi : d⁄dX (vi β) = 2 * C β * vi β ^ 2 := by
  rw [deriv_inv_of_mul (v_mul_vi β), map_sub, Derivation.map_one_eq_zero, two_C_mul, deriv_C_mul_X, map_mul,
    map_ofNat]
  ring

theorem geo_neg : (1 - C (-α) * X : ℚ⟦X⟧)⁻¹ = ui α := by rw [map_neg, neg_mul, sub_neg_eq_add]

theorem geo_two : (1 - C (2 * β) * X : ℚ⟦X⟧)⁻¹ = vi β := by
  rw [vi, two_C_mul]

theorem φ_X_ne_u : (1 : K) + (α : K) * φ X ≠ 0 := by
  have := φ_ne_zero (f := 1 + C α * X) (by simp)
  simpa [φ_C, map_ofNat] using this

theorem φ_X_ne_v : (1 : K) - 2 * ((β : K) * φ X) ≠ 0 := by
  have := φ_ne_zero (f := 1 - 2 * (C β * X)) (by simp)
  simpa [φ_C, map_ofNat] using this

theorem φ_ui : φ (ui α) = ((1 : K) + (α : K) * φ X)⁻¹ := by
  rw [φ_inv (by simp)]; simp [φ_C, map_ofNat]

theorem φ_vi : φ (vi β) = ((1 : K) - 2 * ((β : K) * φ X))⁻¹ := by
  rw [φ_inv (by simp)]; simp [φ_C, map_ofNat]

/-- Passing an identity between rational expressions in `X`, `1/(1 + α X)`, `1/(1 - 2 β X)` to the fraction
field. -/
macro "to_frac" : tactic => `(tactic| (
  apply φ_injective
  simp only [map_add, map_sub, map_mul, map_pow, map_neg, map_one, map_zero, map_ofNat, map_natCast, φ_C, φ_ui,
    φ_vi]
  push_cast
  have hu := φ_X_ne_u α
  have hv := φ_X_ne_v β
  have hu2 : 1 + φ X * (α : K) ≠ 0 := fun h => hu (by linear_combination h)
  have hv2 : 1 - (β : K) * φ X * 2 ≠ 0 := fun h => hv (by linear_combination h)
  field_simp
  ring))

theorem deriv_two : d⁄dX (2 : ℚ⟦X⟧) = 0 := by rw [← map_ofNat C 2]; exact derivative_C

/-- Expanding derivatives. -/
macro "deriv_simp" : tactic => `(tactic| simp only [deriv_mul, map_add, map_sub, map_neg, derivative_C,
  derivative_X, Derivation.map_one_eq_zero, deriv_ui, deriv_vi, pow_succ, pow_zero, deriv_two, mul_one, one_mul,
  mul_zero, zero_mul, add_zero, zero_add, neg_zero, sub_zero])

/-- `E₀ = (1 - 2y)/(1 + x)^3`. -/
noncomputable def E0 : ℚ⟦X⟧ := (1 - 2 * (C β * X)) * ui α ^ 3

theorem deriv_E0 : d⁄dX (E0 α β) = (C (-3 * α) * ui α - C (2 * β) * vi β) * E0 α β := by
  rw [E0]
  deriv_simp
  simp only [map_mul, map_neg, map_ofNat]
  linear_combination (2 * C β * ui α * ui α * ui α) * v_mul_vi β

/-- `Γ = m + h + p` (the part of `𝒟'` of one layer). -/
noncomputable def Gam (n : ℚ) : ℚ⟦X⟧ :=
  -C n * (C α * X) + (C n - 1) * (C β * X) + -(C α * X) * (C β * X) * ui α +
    2 * (C β * X) ^ 2 * vi β * ui α

theorem deriv_Gam (n : ℚ) (hd : α + 2 * β ≠ 0) :
    d⁄dX (Gam α β n) = C (-n * α + (n - 1) * β - β) +
      C (β / (α + 2 * β)) * (C (2 * β) * vi β ^ 2 + C α * ui α ^ 2) := by
  rw [Gam]
  deriv_simp
  have hd' : (α : K) + 2 * (β : K) ≠ 0 := by exact_mod_cast hd
  have hd'' : (β : K) * 2 + (α : K) ≠ 0 := by rwa [add_comm, mul_comm] at hd'
  have hd''' : (α : K) + (β : K) * 2 ≠ 0 := by rwa [mul_comm] at hd'
  to_frac

/-- `J = x - y^2/((1+x)^2 (1-2y)^2) - x^2/(1+x)`. -/
noncomputable def Jser : ℚ⟦X⟧ :=
  C α * X - (C β * X) ^ 2 * ui α ^ 2 * vi β ^ 2 - (C α * X) ^ 2 * ui α

/-- The series of the `s t` coefficients of the cycle weights, through `mk_T1`, `mk_T2`. -/
theorem mk_wST (hd : α + 2 * β ≠ 0) : PowerSeries.mk (fun k => wST α β (k + 1)) =
    C (1 / (α + 2 * β) ^ 3) * (-(C (α ^ 3 + 6 * α ^ 2 * β + 11 * α * β ^ 2 + 10 * β ^ 3) *
      PowerSeries.mk (fun k => ((k : ℚ) + 1) * (-α) ^ (k + 1)) + C (α * β ^ 2 + 2 * β ^ 3) *
      PowerSeries.mk (fun k => ((k : ℚ) + 1) ^ 2 * (-α) ^ (k + 1))) -
      (C (α * β ^ 2 - 2 * β ^ 3) * PowerSeries.mk (fun k => ((k : ℚ) + 1) * (2 * β) ^ (k + 1)) +
      C (α * β ^ 2 + 2 * β ^ 3) * PowerSeries.mk (fun k => ((k : ℚ) + 1) ^ 2 * (2 * β) ^ (k + 1)))) := by
  ext k
  simp only [coeff_mk, map_sub, map_neg, map_add, add_mul, sub_mul, neg_mul, mul_add, mul_sub, mul_neg,
    coeff_C_mul, wST]
  push_cast
  have hdC : α + β * 2 ≠ 0 := by rwa [mul_comm] at hd
  field_simp
  ring

theorem deriv_Jser (hd : α + 2 * β ≠ 0) :
    d⁄dX (Jser α β) = C (α - wST α β 1) + PowerSeries.mk (fun k => wST α β (k + 1)) := by
  rw [mk_wST α β hd, mk_T1, mk_T1, mk_T2, mk_T2, geo_neg, geo_two, Jser]
  deriv_simp
  simp only [wST]
  have hd' : (α : K) + 2 * (β : K) ≠ 0 := by exact_mod_cast hd
  have hdB : (β : K) * 2 + (α : K) ≠ 0 := by rwa [add_comm, mul_comm] at hd'
  have hdC : (α : K) + (β : K) * 2 ≠ 0 := by rwa [mul_comm] at hd'
  to_frac

end Identities

/-! ### Assembly in `LA⟦X⟧` -/

section Assembly

theorem algebraMap_LA (q : ℚ) : algebraMap ℚ LA q = mkA q 0 0 0 := by
  rw [Algebra.algebraMap_eq_smul_one, mkA_one, mkA_smul]; simp

/-- The linear functional `L`: the sum of the four coefficients. -/
def Lfun (x : LA) : ℚ := x.fst.fst + x.fst.snd + x.snd.fst + x.snd.snd

@[simp] theorem Lfun_mkA (a b c d : ℚ) : Lfun (mkA a b c d) = a + b + c + d := by simp [Lfun]

/-- The coefficient map `ℚ⟦X⟧ → LA⟦X⟧`. -/
noncomputable abbrev ι : ℚ⟦X⟧ →+* LA⟦X⟧ := PowerSeries.map (algebraMap ℚ LA)

theorem deriv_ι (f : ℚ⟦X⟧) : d⁄dX (ι f) = ι (d⁄dX f) := by
  refine PowerSeries.ext fun k => ?_
  erw [coeff_derivative, coeff_map, coeff_map, coeff_derivative]
  simp

theorem constantCoeff_ι (f : ℚ⟦X⟧) : constantCoeff (ι f) = algebraMap ℚ LA (constantCoeff f) := by
  rw [← coeff_zero_eq_constantCoeff_apply, ← coeff_zero_eq_constantCoeff_apply, coeff_map]

theorem derivLA_mul (f g : LA⟦X⟧) : d⁄dX (f * g) = f * d⁄dX g + g * d⁄dX f := by
  rw [Derivation.leibniz, smul_eq_mul, smul_eq_mul]

/-- The nilpotent `s` and `t` as constant series. -/
noncomputable abbrev Ss : LA⟦X⟧ := C (mkA 0 0 1 0)
noncomputable abbrev Tt : LA⟦X⟧ := C (mkA 0 1 0 0)

theorem Ss_sq : Ss ^ 2 = 0 := by rw [← map_pow, pow_two, mkA_mul]; simp [← mkA_zero]
theorem Tt_sq : Tt ^ 2 = 0 := by rw [← map_pow, pow_two, mkA_mul]; simp [← mkA_zero]

theorem deriv_rescale_exp (c : ℚ) : d⁄dX (rescale c (exp ℚ)) = C c * rescale c (exp ℚ) := by
  ext k
  simp only [coeff_derivative, coeff_rescale, coeff_exp, coeff_C_mul]
  rw [Nat.factorial_succ]
  push_cast
  field_simp
  ring

/-- **Solving the differential equation.** For a cycle weight `W` whose generating function is
`ι g0 + ι g1 (s + t) + ι g3 s t`, with `(e E)' = g0 e E`, `Γ' = g1`, `J' = g3`, the exponential generating function
of `permSum W` is `e E (1 + Γ (s + t) + (J + Γ²) s t)`. -/
theorem egf_permSum_eq (W : ℕ → LA) (g0 g1 g3 Ex Gm Jj : ℚ⟦X⟧)
    (hg : PowerSeries.mk (fun k => W (k + 1)) = ι g0 + ι g1 * (Ss + Tt) + ι g3 * (Ss * Tt))
    (hEx : d⁄dX Ex = g0 * Ex) (hGm : d⁄dX Gm = g1) (hJj : d⁄dX Jj = g3)
    (h0 : constantCoeff Ex = 1) (hG0 : constantCoeff Gm = 0) (hJ0 : constantCoeff Jj = 0) :
    egf (permSum W) = ι Ex * (1 + ι Gm * (Ss + Tt) + ι (Jj + Gm ^ 2) * (Ss * Tt)) := by
  refine eq_of_derivative_eq_mul (derivative_egf_permSum W) ?_ ?_
  · have hdM : d⁄dX (1 + ι Gm * (Ss + Tt) + ι (Jj + Gm ^ 2) * (Ss * Tt)) =
        ι g1 * (Ss + Tt) + (ι g3 + 2 * ι Gm * ι g1) * (Ss * Tt) := by
      simp only [map_add, Derivation.map_one_eq_zero, derivLA_mul, derivative_C, deriv_ι, hGm, hJj, pow_two,
        map_mul, mul_zero, add_zero, zero_add]
      ring
    rw [hg, derivLA_mul, hdM, deriv_ι, hEx, map_mul]
    linear_combination (-(ι Ex) * (ι g1 * ι Gm + (ι g1 * ι (Jj + Gm ^ 2) + ι g3 * ι Gm) * Tt +
      ι g3 * ι (Jj + Gm ^ 2) * Tt ^ 2)) * Ss_sq +
      (-(ι Ex) * (ι g1 * ι Gm + (ι g1 * ι (Jj + Gm ^ 2) + ι g3 * ι Gm) * Ss)) * Tt_sq
  · rw [constantCoeff_egf_permSum]
    simp only [map_mul, map_add, map_one, map_pow, constantCoeff_ι, h0, hG0, hJ0, constantCoeff_C, map_zero]
    simp

end Assembly

/-! ### The cycle weights of the Leibniz sum -/

section Weights

variable (n : ℕ)

/-- `α = 1/(n-3)`. -/
noncomputable def αn : ℚ := 1 / ((n : ℚ) - 3)

/-- `β = 1/((n-2)(n-3))`. -/
noncomputable def βn : ℚ := 1 / (((n : ℚ) - 2) * ((n : ℚ) - 3))

/-- The weight of a fixed point of `θ`: free `n + 2a(n-1) + α`, one mark `-(a(n-1) + α)`, two marks `α`. -/
noncomputable def wfix : LA :=
  mkA (n + 2 * (1 / ((n : ℚ) - 2)) * (n - 1) + 1 / ((n : ℚ) - 3))
    (-((1 / ((n : ℚ) - 2)) * (n - 1) + 1 / ((n : ℚ) - 3)))
    (-((1 / ((n : ℚ) - 2)) * (n - 1) + 1 / ((n : ℚ) - 3))) (1 / ((n : ℚ) - 3))

/-- The weight of a cycle of `θ` of length `l`. -/
noncomputable def cycleWeight (l : ℕ) : LA := if l = 1 then wfix n else cycW (αn n) (βn n) l

theorem coeff_ι_mul_C (f : ℚ⟦X⟧) (x : LA) (k : ℕ) : coeff k (ι f * C x) = algebraMap ℚ LA (coeff k f) * x := by
  rw [coeff_mul_C, coeff_map]

/-- **The generating function of the cycle weights.** -/
theorem Lfun_permSum (hn : 4 ≤ n) :
    Lfun (permSum (cycleWeight n) n) = (n.factorial : ℚ) *
      coeff n (rescale ((n : ℚ) * ((n : ℚ) - 1) / ((n : ℚ) - 3)) (exp ℚ) * leibnizSeries n) := by
  have hn' : (4 : ℚ) ≤ n := by exact_mod_cast hn
  have h2 : (n : ℚ) - 2 ≠ 0 := by intro h; linarith
  have h3 : (n : ℚ) - 3 ≠ 0 := by intro h; linarith
  set α := αn n with hα
  set β := βn n with hβ
  set c : ℚ := (n : ℚ) * ((n : ℚ) - 1) / ((n : ℚ) - 3) with hc
  have hαpos : 0 < α := by rw [hα, αn]; exact div_pos one_pos (by linarith)
  have hβpos : 0 < β := by rw [hβ, βn]; exact div_pos one_pos (mul_pos (by linarith) (by linarith))
  have hd : α + 2 * β ≠ 0 := by linarith
  set g0 : ℚ⟦X⟧ := C c + C (-3 * α) * PowerSeries.mk (fun k => (-α) ^ k) -
    C (2 * β) * PowerSeries.mk (fun k => (2 * β) ^ k) with hg0
  set g1 : ℚ⟦X⟧ := C (-(n : ℚ) * α + ((n : ℚ) - 1) * β - β) + C (β / (α + 2 * β)) *
    (PowerSeries.mk (fun k => ((k : ℚ) + 1) * (2 * β) ^ (k + 1)) -
      PowerSeries.mk (fun k => ((k : ℚ) + 1) * (-α) ^ (k + 1))) with hg1
  set g3 : ℚ⟦X⟧ := C (α - wST α β 1) + PowerSeries.mk (fun k => wST α β (k + 1)) with hg3
  set Ex : ℚ⟦X⟧ := rescale c (exp ℚ) * E0 α β with hEx
  have hEx' : d⁄dX Ex = g0 * Ex := by
    rw [hEx, deriv_mul, deriv_E0, deriv_rescale_exp, hg0, mk_pow_eq, mk_pow_eq, geo_neg, geo_two]
    ring
  have hGm : d⁄dX (Gam α β n) = g1 := by
    rw [deriv_Gam α β n hd, hg1, mk_T1, mk_T1, geo_neg, geo_two, map_neg]
    ring
  have hJj : d⁄dX (Jser α β) = g3 := deriv_Jser α β hd
  have hST : Ss + Tt = C (mkA 0 1 1 0) := by
    rw [Ss, Tt, ← RingHom.map_add, mkA_add]; norm_num
  have hST2 : Ss * Tt = C (mkA 0 0 0 1) := by
    rw [Ss, Tt, ← RingHom.map_mul, mkA_mul]; norm_num
  have hg : PowerSeries.mk (fun k => cycleWeight n (k + 1)) = ι g0 + ι g1 * (Ss + Tt) + ι g3 * (Ss * Tt) := by
    rw [hST, hST2]
    refine PowerSeries.ext fun k => ?_
    rw [coeff_mk, map_add, map_add, coeff_ι_mul_C, coeff_ι_mul_C, coeff_map]
    simp only [algebraMap_LA, mkA_add, mkA_sub, mkA_mul, hg0, hg1, hg3, map_add, map_sub, coeff_C_mul, coeff_mk,
      coeff_C]
    rcases k with _ | k
    · simp only [cycleWeight, wfix, ↓reduceIte, wST]
      rw [mkA_inj]
      have hn0 : (n : ℚ) ≠ 0 := by intro h; linarith
      have hn22 : (n : ℚ) - 2 + 2 ≠ 0 := by intro h; linarith
      refine ⟨?_, ?_, ?_, ?_⟩ <;> rw [hα, hβ, αn, βn] <;> (try rw [hc]) <;> push_cast <;> field_simp <;>
        (try simp only [mul_inv_cancel₀ hn0]) <;> ring
    · simp only [cycleWeight, show k + 1 + 1 ≠ 1 by omega, ↓reduceIte, cycW]
      rw [mkA_inj, ← hα, ← hβ]
      have hdC : α + β * 2 ≠ 0 := by linarith
      refine ⟨?_, ?_, ?_, ?_⟩ <;> push_cast <;> (try field_simp) <;> ring
  have hcu : constantCoeff (ui α) = 1 := by simp [ui]
  have hcv : constantCoeff (vi β) = 1 := by simp [vi]
  have h0 : constantCoeff Ex = 1 := by
    rw [hEx, map_mul, E0, map_mul, map_pow, hcu, ← coeff_zero_eq_constantCoeff_apply, coeff_rescale]
    simp
  have hG0 : constantCoeff (Gam α β n) = 0 := by simp [Gam]
  have hJ0 : constantCoeff (Jser α β) = 0 := by simp [Jser]
  have hF := egf_permSum_eq (cycleWeight n) g0 g1 g3 Ex (Gam α β n) (Jser α β) hg hEx' hGm hJj h0 hG0 hJ0
  have hcoef : permSum (cycleWeight n) n = (n.factorial : ℚ) • coeff n (egf (permSum (cycleWeight n))) := by
    erw [coeff_egf]
    rw [smul_smul, mul_inv_cancel₀ (by positivity), one_smul]
  have hser : rescale c (exp ℚ) * leibnizSeries n =
      Ex + 2 * (Ex * Gam α β n) + Ex * (Jser α β + Gam α β n ^ 2) := by
    simp only [leibnizSeries, leibnizD, hEx, E0, Gam, Jser, ui, vi, hα, hβ, αn, βn, ← map_natCast C n]
    ring
  rw [hcoef, hF, hser, hST, hST2]
  rw [mul_add, mul_add, mul_one, ← mul_assoc, ← mul_assoc, ← map_mul, ← map_mul, map_add, map_add,
    coeff_ι_mul_C, coeff_ι_mul_C, coeff_map, map_add, map_add]
  simp only [algebraMap_LA, mkA_mul, mkA_add, mkA_smul, Lfun_mkA]
  rw [show (2 : ℚ⟦X⟧) = C 2 from (map_ofNat C 2).symm, coeff_C_mul]
  ring

end Weights


end ClassificationGF



end AlonTarsiOrders
