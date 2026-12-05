/-
Copyright (c) 2026 Nils Juenemann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Nils Juenemann
-/
import Mathlib
import AlonTarsiPPlus.NormalisingConstant

/-!
# The scaling lemma (Part I, Lemma 4.2)

For `f ∈ ℤ[λ_1, ..., λ_r]` homogeneous of degree `D`,
`𝓜_r(e_1^k f) = (r(2r - 1) + D)(r(2r - 1) + D + 1) ⋯ (r(2r - 1) + D + k - 1) 𝓜_r(f)` (`radialMoment_eOne_pow_mul`),
where `𝓜_r = Z_r R_r` is the moment functional `radialMoment r`. The proof is algebraic: `𝓜_r(f) = L(Δ_r^4 f)` with
`L(λ^c) = ∏_i c_i!` (`radialMoment_eq_factMoment`), `Δ_r^4` is homogeneous of degree `2r(r - 1)`
(`isHomogeneous_vandermonde_pow`), and `L(e_1 g) = (D' + r) L(g)` for `g` homogeneous of degree `D'`
(`factMoment_eOne_mul`), since `e_1 λ^c = Σ_i λ^{c + e_i}` and `Σ_i (c_i + 1) = |c| + r`.
-/

namespace AlonTarsiPPlus

open Finset MvPolynomial
open scoped Nat

variable {r : ℕ}

/-- `e_1 = λ_1 + ⋯ + λ_r`. -/
noncomputable def eOne (r : ℕ) : MvPolynomial (Fin r) ℤ := ∑ i : Fin r, X i

/-! ### The functional `L(λ^c) = ∏_i c_i!` -/

theorem factMoment_eq_of_subset {f : MvPolynomial (Fin r) ℤ} {S : Finset (Fin r →₀ ℕ)} (h : f.support ⊆ S) :
    factMoment f = ∑ c ∈ S, f.coeff c * ∏ i, ((c i)! : ℤ) :=
  sum_subset h fun c _ hc => by rw [notMem_support_iff.1 hc, zero_mul]

theorem factMoment_add (f g : MvPolynomial (Fin r) ℤ) : factMoment (f + g) = factMoment f + factMoment g := by
  classical
  rw [factMoment_eq_of_subset (support_add (p := f) (q := g)),
    factMoment_eq_of_subset (subset_union_left (s₂ := g.support)),
    factMoment_eq_of_subset (subset_union_right (s₁ := f.support))]
  simp only [MvPolynomial.coeff_add, add_mul, sum_add_distrib]

theorem factMoment_zero : factMoment (0 : MvPolynomial (Fin r) ℤ) = 0 := by
  simp [factMoment]

theorem factMoment_sum {κ : Type*} (s : Finset κ) (f : κ → MvPolynomial (Fin r) ℤ) :
    factMoment (∑ k ∈ s, f k) = ∑ k ∈ s, factMoment (f k) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [factMoment_zero]
  | insert a s ha ih => rw [sum_insert ha, sum_insert ha, factMoment_add, ih]

theorem factMoment_monomial (c : Fin r →₀ ℕ) (x : ℤ) :
    factMoment (monomial c x) = x * ∏ i, ((c i)! : ℤ) := by
  rw [factMoment_eq_of_subset (S := {c}) (support_monomial_subset), sum_singleton, coeff_monomial, if_pos rfl]

/-- `∏_j ((c + e_i)_j)! = (c_i + 1) ∏_j (c_j)!`. -/
theorem prod_factorial_add_single (c : Fin r →₀ ℕ) (i : Fin r) :
    ∏ j, (((c + Finsupp.single i 1 : Fin r →₀ ℕ) j)! : ℤ) = ((c i + 1 : ℕ) : ℤ) * ∏ j, ((c j)! : ℤ) := by
  classical
  rw [← mul_prod_erase univ _ (mem_univ i), ← mul_prod_erase univ _ (mem_univ i)]
  have h : ∏ j ∈ univ.erase i, (((c + Finsupp.single i 1 : Fin r →₀ ℕ) j)! : ℤ) =
      ∏ j ∈ univ.erase i, ((c j)! : ℤ) :=
    prod_congr rfl fun j hj => by
      rw [Finsupp.add_apply, Finsupp.single_apply, if_neg (Ne.symm (ne_of_mem_erase hj)), add_zero]
  rw [h, Finsupp.add_apply, Finsupp.single_eq_same, Nat.factorial_succ]
  push_cast
  ring

/-- `L(e_1 λ^c) = (|c| + r) L(λ^c)`. -/
theorem factMoment_eOne_mul_monomial (c : Fin r →₀ ℕ) (x : ℤ) :
    factMoment (eOne r * monomial c x) = ((c.degree + r : ℕ) : ℤ) * factMoment (monomial c x) := by
  have h : eOne r * monomial c x = ∑ i : Fin r, monomial (c + Finsupp.single i 1) x := by
    rw [eOne, sum_mul]
    refine sum_congr rfl fun i _ => ?_
    rw [X, monomial_mul_monomial, one_mul, add_comm]
  rw [h, factMoment_sum, factMoment_monomial]
  simp only [factMoment_monomial, prod_factorial_add_single]
  have hdeg : ∑ i : Fin r, ((c i + 1 : ℕ) : ℤ) = ((c.degree + r : ℕ) : ℤ) := by
    push_cast
    rw [sum_add_distrib, sum_const, card_univ, Fintype.card_fin, Finsupp.degree_eq_sum]
    simp
  rw [show ∑ i : Fin r, x * (((c i + 1 : ℕ) : ℤ) * ∏ j, ((c j)! : ℤ)) =
      (∑ i : Fin r, ((c i + 1 : ℕ) : ℤ)) * (x * ∏ j, ((c j)! : ℤ)) by rw [sum_mul]; exact sum_congr rfl fun _ _ => by ring,
    hdeg]

/-- `L(e_1 g) = (D + r) L(g)` for `g` homogeneous of degree `D`. -/
theorem factMoment_eOne_mul {g : MvPolynomial (Fin r) ℤ} {D : ℕ} (hg : g.IsHomogeneous D) :
    factMoment (eOne r * g) = ((D + r : ℕ) : ℤ) * factMoment g := by
  conv_lhs => rw [g.as_sum, mul_sum]
  conv_rhs => rw [g.as_sum]
  rw [factMoment_sum, factMoment_sum, mul_sum]
  refine sum_congr rfl fun c hc => ?_
  rw [factMoment_eOne_mul_monomial]
  have : c.degree = D := by
    rw [hg.degree_eq_sum_deg_support hc]
    rfl
  rw [this]

theorem isHomogeneous_eOne : (eOne r).IsHomogeneous 1 :=
  IsHomogeneous.sum _ _ _ fun i _ => isHomogeneous_X ℤ i

/-- `L(e_1^k g) = (D + r)(D + r + 1) ⋯ (D + r + k - 1) L(g)` for `g` homogeneous of degree `D`. -/
theorem factMoment_eOne_pow_mul {g : MvPolynomial (Fin r) ℤ} {D : ℕ} (hg : g.IsHomogeneous D) (k : ℕ) :
    factMoment (eOne r ^ k * g) = ((D + r).ascFactorial k : ℤ) * factMoment g := by
  induction k with
  | zero => simp
  | succ k ih =>
    have hk : (eOne r ^ k * g).IsHomogeneous (k + D) := by
      have := (isHomogeneous_eOne (r := r)).pow k |>.mul hg
      rwa [one_mul] at this
    rw [pow_succ, mul_comm (eOne r ^ k) (eOne r), mul_assoc, factMoment_eOne_mul hk, ih,
      Nat.ascFactorial_succ]
    push_cast
    ring

/-! ### `𝓜_r(f) = L(Δ_r^4 f)` -/

theorem radialMoment_eq_of_subset {f : MvPolynomial (Fin r) ℤ} {S : Finset (Fin r →₀ ℕ)} (h : f.support ⊆ S) :
    radialMoment r f = ∑ a ∈ S, f.coeff a * monomialMoment r a :=
  sum_subset h fun c _ hc => by rw [notMem_support_iff.1 hc, zero_mul]

theorem radialMoment_add (f g : MvPolynomial (Fin r) ℤ) :
    radialMoment r (f + g) = radialMoment r f + radialMoment r g := by
  classical
  rw [radialMoment_eq_of_subset (support_add (p := f) (q := g)),
    radialMoment_eq_of_subset (subset_union_left (s₂ := g.support)),
    radialMoment_eq_of_subset (subset_union_right (s₁ := f.support))]
  simp only [MvPolynomial.coeff_add, add_mul, sum_add_distrib]

theorem radialMoment_sum {κ : Type*} (s : Finset κ) (f : κ → MvPolynomial (Fin r) ℤ) :
    radialMoment r (∑ k ∈ s, f k) = ∑ k ∈ s, radialMoment r (f k) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [radialMoment]
  | insert a s ha ih => rw [sum_insert ha, sum_insert ha, radialMoment_add, ih]

theorem radialMoment_monomial (a : Fin r →₀ ℕ) (x : ℤ) :
    radialMoment r (monomial a x) = x * monomialMoment r a := by
  rw [radialMoment_eq_of_subset (S := {a}) (support_monomial_subset), sum_singleton, coeff_monomial, if_pos rfl]

theorem radialMoment_C_mul (c : ℤ) (f : MvPolynomial (Fin r) ℤ) :
    radialMoment r (C c * f) = c * radialMoment r f := by
  rw [C_mul', radialMoment_eq_of_subset (support_smul (a := c) (f := f)), radialMoment, mul_sum]
  simp only [coeff_smul, smul_eq_mul, mul_assoc]

/-- `𝓜_r(f) = L(Δ_r^4 f)`. -/
theorem radialMoment_eq_factMoment (f : MvPolynomial (Fin r) ℤ) :
    radialMoment r f = factMoment (vandermonde r ^ 4 * f) := by
  conv_lhs => rw [f.as_sum]
  conv_rhs => rw [f.as_sum, mul_sum]
  rw [radialMoment_sum, factMoment_sum]
  refine sum_congr rfl fun a _ => ?_
  rw [radialMoment_monomial, monomialMoment]
  conv_rhs => rw [(vandermonde r ^ 4).as_sum, sum_mul]
  rw [factMoment_sum, mul_sum]
  refine sum_congr rfl fun ν _ => ?_
  rw [monomial_mul_monomial, factMoment_monomial]
  simp only [Finsupp.add_apply]
  rw [show ∏ i, ((ν i + a i)! : ℤ) = ∏ i, ((a i + ν i)! : ℤ) from prod_congr rfl fun i _ => by rw [add_comm]]
  ring

/-- `Δ_r^4` is homogeneous of degree `2r(r - 1)`. -/
theorem isHomogeneous_vandermonde_pow : (vandermonde r ^ 4).IsHomogeneous (2 * r * (r - 1)) := by
  have h : (vandermonde r).IsHomogeneous (∑ i : Fin r, ∑ j ∈ Ioi i, (if i ∈ (univ : Finset (Fin r)) ∧
      j ∈ (univ : Finset (Fin r)) then 1 else 0)) := by
    refine IsHomogeneous.prod _ _ _ fun i _ => IsHomogeneous.prod _ _ _ fun j _ => ?_
    simpa using (isHomogeneous_X ℤ i).sub (isHomogeneous_X ℤ j)
  have h4 := h.pow 4
  have := sum_pairs_eq (r := r) univ
  rw [card_univ, Fintype.card_fin] at this
  convert h4 using 1
  rw [show 2 * r * (r - 1) = 2 * (r * (r - 1)) by ring, ← this]
  ring

/-- **Part I, Lemma 4.2** (scaling, first formula). For `f` homogeneous of degree `D`,
`𝓜_r(e_1^k f) = (r(2r - 1) + D) (r(2r - 1) + D + 1) ⋯ (r(2r - 1) + D + k - 1) 𝓜_r(f)`. -/
theorem radialMoment_eOne_pow_mul {f : MvPolynomial (Fin r) ℤ} {D : ℕ} (hf : f.IsHomogeneous D) (k : ℕ) :
    radialMoment r (eOne r ^ k * f) = ((r * (2 * r - 1) + D).ascFactorial k : ℤ) * radialMoment r f := by
  rw [radialMoment_eq_factMoment, radialMoment_eq_factMoment, mul_left_comm,
    factMoment_eOne_pow_mul (isHomogeneous_vandermonde_pow.mul hf)]
  congr 3
  rcases r with _ | r
  · simp
  · simp only [Nat.add_sub_cancel]
    rw [show 2 * (r + 1) - 1 = 2 * r + 1 by omega]
    ring

end AlonTarsiPPlus
