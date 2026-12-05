/-
Copyright (c) 2026 Nils Juenemann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Nils Juenemann
-/
import Mathlib
import AlonTarsiPPlus.RadialOperator
import AlonTarsiPPlus.Scaling

/-!
# The moment functional `R_r` and the radial operator (Part I, Lemma 4.1 (c), radial side)

`radMomK h = Σ_a h_a Σ_ν v_ν ∏_i (a_i + ν_i)!` for `Δ_r^4 = Σ_ν v_ν λ^ν` is `Z_r R_r` over a field `K` of
characteristic zero (the `K`-linear extension of `radialMoment`), and
`radialFunctionalK h = radMomK h / Z_r` is `R_r` (`radialFunctionalK_map`: on integer polynomials it is
`radialFunctional`).

* `radMomK_eq_factK`: `Z_r R_r(h) = L(Δ^4 h)` with `L(λ^c) = ∏ c_i!` (`factK`).
* `factK_pderiv_X_mul`: `L(∂_i(λ_i q)) = L(λ_i q)`, the integration by parts against `e^{-e_1}` on the
  orthant in algebraic form.
* `vand_pow_four_mul_radialL`: `Δ^4 L h = Σ_i ∂_i(λ_i (∂_i h) Δ^4)`.
* `radMomK_radialL`: if `h` is homogeneous of degree `d` and `L h` is a polynomial `h₁`, then
  `R_r(h₁) = d R_r(h)`.
* `normalisingConstant_pos`: `Z_r > 0` for every `r`, since `Z_r = L(g²)` with `g = Δ²` and
  `L(g²) = Σ_κ (Σ_α g_α ∏_i α_i! binom(α_i, κ_i))²` (from `(a + b)! = Σ_k a! binom(a,k) b! binom(b,k)`).
-/

namespace AlonTarsiPPlus

open MvPolynomial Finset
open scoped Nat

section RadialMoment

variable {K : Type*} [Field K] {r : ℕ}

/-- `Δ^4 L h = Σ_i ∂_i(λ_i (∂_i h) Δ^4)`. -/
theorem vand_pow_four_mul_radialL (h : MvPolynomial (Fin r) K) :
    ιL (vandK r ^ 4) * radialL h = ιL (∑ i, pderiv i (X i * (pderiv i h * vandK r ^ 4))) := by
  have hterm : ∀ i, ιL (pderiv i (X i * (pderiv i h * vandK r ^ 4))) =
      ιL (vandK r ^ 4) * (ιL (X i * pderiv i (pderiv i h) + pderiv i h) +
        4 * (ιL (X i * pderiv i h) * ∑ j ∈ univ.erase i, (ιL (X i - X j : MvPolynomial (Fin r) K))⁻¹)) := by
    intro i
    rw [pderiv_mul, pderiv_X_self, pderiv_mul, pderiv_pow]
    simp only [map_add, map_mul, map_pow, map_natCast, vand_logDeriv i]
    norm_num
    ring
  unfold radialL
  conv_rhs => rw [map_sum, Finset.sum_congr rfl fun i _ => hterm i, ← Finset.mul_sum]
  rw [map_sum, Finset.sum_add_distrib, ← Finset.mul_sum]
  have e : ∀ i, ∑ j ∈ univ.erase i, ιL (X i * pderiv i h) / ιL (X i - X j : MvPolynomial (Fin r) K) =
      ιL (X i * pderiv i h) * ∑ j ∈ univ.erase i, (ιL (X i - X j : MvPolynomial (Fin r) K))⁻¹ := by
    intro i
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun j _ => div_eq_mul_inv _ _
  simp only [e]

/-- `L(λ^c) = ∏ c_i!` over `K`. -/
noncomputable def factK (f : MvPolynomial (Fin r) K) : K := ∑ ν ∈ f.support, f.coeff ν * ∏ i, ((ν i)! : K)

theorem factK_eq_of_subset {f : MvPolynomial (Fin r) K} {S : Finset (Fin r →₀ ℕ)} (h : f.support ⊆ S) :
    factK f = ∑ c ∈ S, f.coeff c * ∏ i, ((c i)! : K) :=
  sum_subset h fun c _ hc => by rw [notMem_support_iff.1 hc, zero_mul]

theorem factK_add (f g : MvPolynomial (Fin r) K) : factK (f + g) = factK f + factK g := by
  classical
  rw [factK_eq_of_subset (support_add (p := f) (q := g)),
    factK_eq_of_subset (subset_union_left (s₂ := g.support)),
    factK_eq_of_subset (subset_union_right (s₁ := f.support))]
  simp only [MvPolynomial.coeff_add, add_mul, sum_add_distrib]

theorem factK_zero : factK (0 : MvPolynomial (Fin r) K) = 0 := by simp [factK]

theorem factK_sum {κ : Type*} (s : Finset κ) (f : κ → MvPolynomial (Fin r) K) :
    factK (∑ k ∈ s, f k) = ∑ k ∈ s, factK (f k) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [factK_zero]
  | insert a s ha ih => rw [sum_insert ha, sum_insert ha, factK_add, ih]

theorem factK_monomial (c : Fin r →₀ ℕ) (x : K) :
    factK (monomial c x) = x * ∏ i, ((c i)! : K) := by
  rw [factK_eq_of_subset (S := {c}) (support_monomial_subset), sum_singleton, coeff_monomial, ite_eq_left rfl]

theorem factK_smul (a : K) (f : MvPolynomial (Fin r) K) : factK (a • f) = a * factK f := by
  rw [factK_eq_of_subset (support_smul (a := a) (f := f)), factK, mul_sum]
  simp only [coeff_smul, smul_eq_mul, mul_assoc]

/-- Integration by parts: `L(∂_i(λ_i q)) = L(λ_i q)`. -/
theorem factK_pderiv_X_mul (i : Fin r) (q : MvPolynomial (Fin r) K) :
    factK (pderiv i (X i * q)) = factK (X i * q) := by
  classical
  conv_lhs => rw [q.as_sum]
  conv_rhs => rw [q.as_sum]
  simp only [Finset.mul_sum, map_sum, factK_sum]
  refine Finset.sum_congr rfl fun c _ => ?_
  rw [X, monomial_mul_monomial, pderiv_monomial, factK_monomial, factK_monomial, one_mul]
  have h1 : (Finsupp.single i 1 + c - Finsupp.single i 1 : Fin r →₀ ℕ) = c := by
    rw [add_comm, add_tsub_cancel_right]
  rw [h1]
  have h2 := prod_factorial_add_single c i
  have h3 : ∏ j, (((Finsupp.single i 1 + c : Fin r →₀ ℕ) j)! : K) =
      ((c i + 1 : ℕ) : K) * ∏ j, ((c j)! : K) := by
    rw [add_comm]
    exact_mod_cast congrArg (Int.cast : ℤ → K) h2
  rw [h3]
  simp only [Finsupp.add_apply, Finsupp.single_eq_same]
  push_cast
  ring

/-- `Z_r R_r` over `K`: the `K`-linear extension of `radialMoment`. -/
noncomputable def radMomK (h : MvPolynomial (Fin r) K) : K :=
  ∑ a ∈ h.support, h.coeff a * (monomialMoment r a : K)

/-- `R_r` over `K`. -/
noncomputable def radialFunctionalK (h : MvPolynomial (Fin r) K) : K :=
  radMomK h / (normalisingConstant r : K)

theorem map_vandermonde : (vandermonde r).map (Int.castRingHom K) = vandK r := by
  simp [vandermonde, vandK, map_prod, map_sub]

theorem radMomK_eq_of_subset {f : MvPolynomial (Fin r) K} {S : Finset (Fin r →₀ ℕ)} (h : f.support ⊆ S) :
    radMomK f = ∑ c ∈ S, f.coeff c * (monomialMoment r c : K) :=
  sum_subset h fun c _ hc => by rw [notMem_support_iff.1 hc, zero_mul]

theorem factK_map_mul_monomial (g : MvPolynomial (Fin r) ℤ) (a : Fin r →₀ ℕ) (x : K) :
    factK (g.map (Int.castRingHom K) * monomial a x) =
      x * ∑ ν ∈ g.support, (g.coeff ν : K) * ∏ i, ((a i + ν i)! : K) := by
  conv_lhs => rw [g.as_sum]
  simp only [map_sum, map_monomial, Finset.sum_mul, monomial_mul_monomial, factK_sum, factK_monomial,
    Finset.mul_sum]
  refine Finset.sum_congr rfl fun ν _ => ?_
  simp only [Finsupp.add_apply, eq_intCast]
  rw [show ∏ i, ((ν i + a i)! : K) = ∏ i, ((a i + ν i)! : K) from
    prod_congr rfl fun i _ => by rw [add_comm]]
  ring

/-- `Z_r R_r(h) = L(Δ^4 h)`. -/
theorem radMomK_eq_factK (h : MvPolynomial (Fin r) K) : radMomK h = factK (vandK r ^ 4 * h) := by
  conv_rhs => rw [h.as_sum, Finset.mul_sum]
  rw [factK_sum, radMomK]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [← map_vandermonde, ← map_pow, factK_map_mul_monomial, monomialMoment]
  push_cast
  rfl

theorem radMomK_add (f g : MvPolynomial (Fin r) K) : radMomK (f + g) = radMomK f + radMomK g := by
  rw [radMomK_eq_factK, radMomK_eq_factK, radMomK_eq_factK, mul_add, factK_add]

theorem radMomK_smul (a : K) (f : MvPolynomial (Fin r) K) : radMomK (a • f) = a * radMomK f := by
  rw [radMomK_eq_factK, radMomK_eq_factK, mul_smul_comm, factK_smul]

theorem radMomK_C (c : K) : radMomK (C c : MvPolynomial (Fin r) K) = c * (normalisingConstant r : K) := by
  rw [show (C c : MvPolynomial (Fin r) K) = monomial 0 c from rfl,
    radMomK_eq_of_subset (S := {0}) support_monomial_subset, sum_singleton, coeff_monomial, ite_eq_left rfl,
    normalisingConstant_eq]

theorem homIn_id_of_isHomogeneous {h : MvPolynomial (Fin r) K} {d : ℕ} (hh : h.IsHomogeneous d) :
    HomIn id h d := by
  intro μ hμ
  have := hh (mem_support_iff.1 hμ)
  rw [Finsupp.weight_apply, Finsupp.sum_fintype _ _ (fun _ => by simp)] at this
  simpa using this

/-- **Lemma 4.1 (c), radial side**: `R_r(L h) = deg(h) R_r(h)` for homogeneous `h` whose image `L h` is
a polynomial `h₁`. -/
theorem radMomK_radialL [CharZero K] {h h₁ : MvPolynomial (Fin r) K} {d : ℕ} (hh : h.IsHomogeneous d)
    (h1 : ιL h₁ = radialL h) : radMomK h₁ = d * radMomK h := by
  have key : vandK r ^ 4 * h₁ = ∑ i, pderiv i (X i * (pderiv i h * vandK r ^ 4)) := by
    apply IsFractionRing.injective (MvPolynomial (Fin r) K) (FractionRing (MvPolynomial (Fin r) K))
    rw [map_mul, h1]
    exact vand_pow_four_mul_radialL h
  have heul : ∑ i, X i * pderiv i h = d • h := euler id (homIn_id_of_isHomogeneous hh)
  rw [radMomK_eq_factK, radMomK_eq_factK, key, factK_sum]
  simp only [factK_pderiv_X_mul]
  rw [← factK_sum]
  have e : ∑ i, X i * (pderiv i h * vandK r ^ 4) = (∑ i, X i * pderiv i h) * vandK r ^ 4 := by
    rw [Finset.sum_mul]
    exact Finset.sum_congr rfl fun i _ => by ring
  rw [e, heul, ← Nat.cast_smul_eq_nsmul K, smul_mul_assoc, factK_smul, mul_comm h]

/-! ### `Z_r > 0` -/

theorem factorial_add_eq_sum (a b B : ℕ) (ha : a ≤ B) :
    (a + b)! = ∑ k ∈ range (B + 1), (a ! * a.choose k) * (b ! * b.choose k) := by
  have h1 : (a + b).choose a = ∑ k ∈ range (a + 1), a.choose k * b.choose k := by
    rw [Nat.add_choose_eq, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk, ← Finset.sum_range_reflect]
    refine Finset.sum_congr rfl fun k hk => ?_
    have hk' := Finset.mem_range.1 hk
    rw [show a + 1 - 1 - k = a - k by omega, Nat.choose_symm (by omega),
      show a - (a - k) = k by omega]
  have h2 : ∑ k ∈ range (B + 1), a.choose k * b.choose k =
      ∑ k ∈ range (a + 1), a.choose k * b.choose k := by
    refine (Finset.sum_subset (Finset.range_subset_range.2 (by omega)) fun k _ hk => ?_).symm
    rw [Nat.choose_eq_zero_of_lt (by simp at hk; omega), zero_mul]
  have h3 := Nat.add_choose_mul_factorial_mul_factorial b a
  rw [add_comm a b, ← h3, add_comm b a, h1, ← h2, Finset.sum_mul, Finset.sum_mul]
  exact Finset.sum_congr rfl fun k _ => by ring

theorem factMoment_mul_self (g : MvPolynomial (Fin r) ℤ) :
    factMoment (g * g) = ∑ α ∈ g.support, ∑ β ∈ g.support,
      g.coeff α * g.coeff β * ∏ i, ((α i + β i)! : ℤ) := by
  conv_lhs => rw [g.as_sum]
  rw [Finset.sum_mul_sum, factMoment_sum]
  refine Finset.sum_congr rfl fun α _ => ?_
  rw [factMoment_sum]
  refine Finset.sum_congr rfl fun β _ => ?_
  rw [monomial_mul_monomial, factMoment_monomial]
  simp [Finsupp.add_apply]

/-- `L(g²) > 0` for `g ≠ 0`. -/
theorem factMoment_mul_self_pos {g : MvPolynomial (Fin r) ℤ} (hg : g ≠ 0) : 0 < factMoment (g * g) := by
  classical
  set B := g.totalDegree
  have hB : ∀ α ∈ g.support, ∀ i, α i ≤ B := by
    intro α hα i
    refine le_trans ?_ (le_totalDegree hα)
    rw [Finsupp.sum_fintype _ _ (fun _ => rfl)]
    exact Finset.single_le_sum (f := fun j => α j) (fun _ _ => Nat.zero_le _) (Finset.mem_univ i)
  set T := Fintype.piFinset fun _ : Fin r => range (B + 1)
  let ℓ : (Fin r →₀ ℕ) → (Fin r → ℕ) → ℤ := fun α κ => ∏ i, (((α i)! * (α i).choose (κ i) : ℕ) : ℤ)
  let S : (Fin r → ℕ) → ℤ := fun κ => ∑ α ∈ g.support, g.coeff α * ℓ α κ
  have hprod : ∀ α ∈ g.support, ∀ β ∈ g.support,
      ∏ i, ((α i + β i)! : ℤ) = ∑ κ ∈ T, ℓ α κ * ℓ β κ := by
    intro α hα β _
    rw [show ∏ i, ((α i + β i)! : ℤ) = ∏ i, ∑ k ∈ range (B + 1),
        (((α i)! * (α i).choose k : ℕ) : ℤ) * (((β i)! * (β i).choose k : ℕ) : ℤ) from
      Finset.prod_congr rfl fun i _ => by exact_mod_cast factorial_add_eq_sum _ _ _ (hB α hα i)]
    rw [Finset.prod_univ_sum]
    simp only [ℓ, ← Finset.prod_mul_distrib]
    rfl
  have hsq : factMoment (g * g) = ∑ κ ∈ T, S κ * S κ := by
    rw [factMoment_mul_self]
    simp only [S, Finset.sum_mul_sum]
    rw [Finset.sum_congr rfl fun α hα => Finset.sum_congr rfl fun β hβ => by
      rw [hprod α hα β hβ, Finset.mul_sum]]
    have e1 : ∀ α : Fin r →₀ ℕ, ∑ β ∈ g.support, ∑ κ ∈ T, g.coeff α * g.coeff β * (ℓ α κ * ℓ β κ) =
        ∑ κ ∈ T, ∑ β ∈ g.support, g.coeff α * g.coeff β * (ℓ α κ * ℓ β κ) := fun α => Finset.sum_comm
    rw [Finset.sum_congr rfl fun α _ => e1 α, Finset.sum_comm]
    exact Finset.sum_congr rfl fun κ _ => Finset.sum_congr rfl fun α _ =>
      Finset.sum_congr rfl fun β _ => by ring
  rw [hsq]
  obtain ⟨μ, hμ⟩ := Finset.exists_maximal (s := g.support) (support_nonempty.2 hg)
  have hκ : (⇑μ : Fin r → ℕ) ∈ T :=
    Fintype.mem_piFinset.2 fun i => Finset.mem_range.2 (Nat.lt_succ_of_le (hB μ hμ.1 i))
  have hS : S μ ≠ 0 := by
    have e : S μ = g.coeff μ * ℓ μ μ := by
      simp only [S]
      rw [Finset.sum_eq_single μ]
      · intro α hα hne
        have hz : ℓ α μ = 0 := by
          by_contra hne'
          have hle : μ ≤ α := Finsupp.le_def.2 fun i => by
            by_contra hlt
            rw [not_le] at hlt
            apply hne'
            exact Finset.prod_eq_zero (Finset.mem_univ i) (by simp [Nat.choose_eq_zero_of_lt hlt])
          exact hne (le_antisymm (hμ.2 hα hle) hle)
        rw [hz, mul_zero]
      · intro h; exact absurd hμ.1 h
    rw [e]
    refine mul_ne_zero (mem_support_iff.1 hμ.1) ?_
    simp only [ℓ, Nat.choose_self, mul_one]
    exact Finset.prod_ne_zero_iff.2 fun i _ => by exact_mod_cast Nat.factorial_ne_zero _
  calc (0 : ℤ) < S μ * S μ := mul_self_pos.2 hS
    _ ≤ ∑ κ ∈ T, S κ * S κ := Finset.single_le_sum (f := fun κ => S κ * S κ)
        (fun κ _ => mul_self_nonneg _) hκ

theorem vandermonde_ne_zero : vandermonde r ≠ 0 := by
  refine Finset.prod_ne_zero_iff.2 fun i _ => Finset.prod_ne_zero_iff.2 fun j hj => ?_
  exact sub_ne_zero.2 fun h => (ne_of_lt (Finset.mem_Ioi.1 hj)) (X_injective h)

/-- **`Z_r > 0`** for every `r` (Part I, Lemma 4.3 gives its value; positivity suffices here). -/
theorem normalisingConstant_pos (r : ℕ) : 0 < normalisingConstant r := by
  rw [normalisingConstant_eq, monomialMoment_zero,
    show vandermonde r ^ 4 = vandermonde r ^ 2 * vandermonde r ^ 2 by ring]
  exact factMoment_mul_self_pos (pow_ne_zero 2 vandermonde_ne_zero)

theorem factK_map (g : MvPolynomial (Fin r) ℤ) :
    factK (g.map (Int.castRingHom K)) = (factMoment g : K) := by
  rw [factK_eq_of_subset (MvPolynomial.support_map_subset _ _), factMoment]
  push_cast
  simp [coeff_map]

/-- On integer polynomials `radialFunctionalK` is `radialFunctional`. -/
theorem radialFunctionalK_map [CharZero K] (f : MvPolynomial (Fin r) ℤ) :
    radialFunctionalK (f.map (Int.castRingHom K)) = ((radialFunctional r f : ℚ) : K) := by
  rw [radialFunctionalK, radialFunctional, Rat.cast_div, Rat.cast_intCast, Rat.cast_intCast,
    radMomK_eq_factK, radialMoment_eq_factMoment, ← map_vandermonde, ← map_pow, ← map_mul, factK_map]

end RadialMoment

end AlonTarsiPPlus
