/-
Copyright (c) 2026 Nils Juenemann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Nils Juenemann
-/
import Mathlib
import AlonTarsiPPlus.RadialDivisibility

/-!
# The normalising constant `Z_4` (Part I, Lemma 4.3 for `r = 4`)

`Z_4 = 𝓜_4(1) = Σ_ν v_ν ∏_i ν_i!` for `Δ_4^4 = Σ_ν v_ν λ^ν` equals `3009871872000` (`normalisingConstant_four`), the
value of the product formula `∏_{j=1}^{4} (2j)! (2j-2)!/2` of Part I, Lemma 4.3.

The proof is a finite computation. Every monomial of `Δ_4^4` has degree at most `12` in each variable
(`degLe_vandermonde_four_pow`). On such polynomials the functional `f ↦ Σ_ν f_ν ∏_i ν_i!` is a product quadrature
rule with the `13` nodes `0, ..., 12` and integer weights `quadWeight` (with common denominator `9979200`), which is
exact for `x^k`, `k ≤ 12` (`quad_exact`, `factMoment_eq_quadSum`). The quadrature sum of `Δ_4^4` over the `13^4`
nodes is evaluated by `decide` (`quad_value`).

Consequently `p ∤ Z_4` for every prime `p > 7` (`prime_not_dvd_normalisingConstant_four`).
-/

namespace AlonTarsiPPlus

open Finset MvPolynomial
open scoped Nat

/-! ### Upper bounds for the degree in one variable -/

section DegLe

variable {r : ℕ}

/-- Every monomial `λ^ν` of `f` has degree at most `c` in the variable `i`. -/
def DegLe (i : Fin r) (c : ℕ) (f : MvPolynomial (Fin r) ℤ) : Prop :=
  ∀ ν ∈ f.support, ν i ≤ c

theorem DegLe.mono {i : Fin r} {c c' : ℕ} {f : MvPolynomial (Fin r) ℤ} (hf : DegLe i c f) (h : c ≤ c') :
    DegLe i c' f :=
  fun ν hν => (hf ν hν).trans h

theorem degLe_one (i : Fin r) : DegLe i 0 (1 : MvPolynomial (Fin r) ℤ) := by
  intro ν hν
  rw [show (1 : MvPolynomial (Fin r) ℤ) = monomial 0 1 from rfl, support_monomial] at hν
  simp only [one_ne_zero, ↓reduceIte, mem_singleton] at hν
  simp [hν]

theorem DegLe.mul {i : Fin r} {c c' : ℕ} {f g : MvPolynomial (Fin r) ℤ} (hf : DegLe i c f) (hg : DegLe i c' g) :
    DegLe i (c + c') (f * g) := by
  classical
  intro ν hν
  obtain ⟨a, ha, b, hb, rfl⟩ := Finset.mem_add.1 (support_mul f g hν)
  simp only [Finsupp.add_apply]
  exact Nat.add_le_add (hf a ha) (hg b hb)

theorem DegLe.prod {i : Fin r} {κ : Type*} (T : Finset κ) (c : κ → ℕ) (f : κ → MvPolynomial (Fin r) ℤ)
    (h : ∀ t ∈ T, DegLe i (c t) (f t)) : DegLe i (∑ t ∈ T, c t) (∏ t ∈ T, f t) := by
  classical
  induction T using Finset.induction_on with
  | empty => simpa using degLe_one i
  | insert a T ha ih =>
    rw [sum_insert ha, prod_insert ha]
    exact (h a (mem_insert_self a T)).mul (ih fun t ht => h t (mem_insert_of_mem ht))

theorem DegLe.pow {i : Fin r} {c : ℕ} {f : MvPolynomial (Fin r) ℤ} (hf : DegLe i c f) (n : ℕ) :
    DegLe i (n * c) (f ^ n) := by
  induction n with
  | zero => simpa using degLe_one i
  | succ n ih => rw [pow_succ, add_mul, one_mul]; exact ih.mul hf

theorem degLe_X_sub_X (i a b : Fin r) :
    DegLe i (if i = a ∨ i = b then 1 else 0) (X a - X b : MvPolynomial (Fin r) ℤ) := by
  classical
  intro ν hν
  have h := MvPolynomial.support_sub (Fin r) (X a) (X b) hν
  rw [support_X, support_X, mem_union, mem_singleton, mem_singleton] at h
  rcases h with rfl | rfl <;>
  · simp only [Finsupp.single_apply]
    split_ifs <;> simp_all

end DegLe

/-- Every monomial of `Δ_4^4` has degree at most `12` in each variable. -/
theorem degLe_vandermonde_four_pow (i : Fin 4) : DegLe i 12 (vandermonde 4 ^ 4) := by
  have hc : 4 * ∑ a : Fin 4, ∑ b ∈ Ioi a, (if i = a ∨ i = b then 1 else 0) ≤ 12 := by
    revert i
    decide
  exact ((DegLe.prod (i := i) univ (fun a => ∑ b ∈ Ioi a, if i = a ∨ i = b then 1 else 0)
    (fun a => ∏ b ∈ Ioi a, (X a - X b : MvPolynomial (Fin 4) ℤ))
    (fun a _ => DegLe.prod (Ioi a) _ _ fun b _ => degLe_X_sub_X i a b)).pow 4).mono hc

/-! ### The quadrature rule -/

/-- The weights of the quadrature rule with nodes `0, ..., 12` for `x^k ↦ k!`, times `9979200`. -/
def quadWeight (a : ℕ) : ℤ :=
  [2173685, 10082892, -13675794, 31248580, -48634245, 59118840, -54082644, 37175688, -18740205, 6679420,
    -1565850, 209652, -10819].getD a 0

/-- The quadrature rule is exact for `x^k`, `k ≤ 12`. -/
theorem quad_exact {k : ℕ} (hk : k ≤ 12) :
    ∑ a ∈ range 13, quadWeight a * (a : ℤ) ^ k = 9979200 * (k ! : ℤ) := by
  interval_cases k <;> decide

/-- `f ↦ Σ_ν f_ν ∏_i ν_i!`. -/
noncomputable def factMoment {r : ℕ} (f : MvPolynomial (Fin r) ℤ) : ℤ :=
  ∑ ν ∈ f.support, f.coeff ν * ∏ i, ((ν i)! : ℤ)

theorem monomialMoment_zero (r : ℕ) : monomialMoment r 0 = factMoment (vandermonde r ^ 4) := by
  simp [monomialMoment, factMoment]

/-- The point `(a, b, c, d)`. -/
def quadPoint (a b c d : ℕ) : Fin 4 → ℤ := ![(a : ℤ), b, c, d]

/-- The product quadrature sum of `f`. -/
noncomputable def quadSum (f : MvPolynomial (Fin 4) ℤ) : ℤ :=
  ∑ a ∈ range 13, ∑ b ∈ range 13, ∑ c ∈ range 13, ∑ d ∈ range 13,
    quadWeight a * quadWeight b * quadWeight c * quadWeight d * eval (quadPoint a b c d) f

/-- The quadrature sum factorises over the four variables for a monomial. -/
theorem quadSum_monomial_term (ν : Fin 4 →₀ ℕ) :
    ∑ a ∈ range 13, ∑ b ∈ range 13, ∑ c ∈ range 13, ∑ d ∈ range 13,
      quadWeight a * quadWeight b * quadWeight c * quadWeight d * ∏ i, quadPoint a b c d i ^ ν i =
    ∏ i : Fin 4, ∑ a ∈ range 13, quadWeight a * (a : ℤ) ^ ν i := by
  have h : ∀ a b c d : ℕ, quadWeight a * quadWeight b * quadWeight c * quadWeight d * ∏ i, quadPoint a b c d i ^ ν i =
      quadWeight a * (a : ℤ) ^ ν 0 * (quadWeight b * (b : ℤ) ^ ν 1) * (quadWeight c * (c : ℤ) ^ ν 2) *
        (quadWeight d * (d : ℤ) ^ ν 3) := by
    intro a b c d
    simp only [Fin.prod_univ_four, quadPoint, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
      Matrix.cons_val_three, Matrix.head_cons, Matrix.tail_cons]
    ring
  simp only [h]
  rw [Fin.prod_univ_four]
  simp only [← mul_sum, ← sum_mul]

/-- On polynomials of degree at most `12` in each variable, the quadrature rule computes `9979200^4` times
`f ↦ Σ_ν f_ν ∏_i ν_i!`. -/
theorem factMoment_eq_quadSum (f : MvPolynomial (Fin 4) ℤ) (hf : ∀ i, DegLe i 12 f) :
    (9979200 : ℤ) ^ 4 * factMoment f = quadSum f := by
  have key : ∀ ν ∈ f.support, (9979200 : ℤ) ^ 4 * (f.coeff ν * ∏ i, ((ν i)! : ℤ)) =
      f.coeff ν * ∑ a ∈ range 13, ∑ b ∈ range 13, ∑ c ∈ range 13, ∑ d ∈ range 13,
        quadWeight a * quadWeight b * quadWeight c * quadWeight d * ∏ i, quadPoint a b c d i ^ ν i := by
    intro ν hν
    rw [quadSum_monomial_term]
    have : ∏ i : Fin 4, ∑ a ∈ range 13, quadWeight a * (a : ℤ) ^ ν i = ∏ i : Fin 4, (9979200 * ((ν i)! : ℤ)) :=
      prod_congr rfl fun i _ => quad_exact (hf i ν hν)
    rw [this, prod_mul_distrib, prod_const, card_univ, Fintype.card_fin]
    ring
  rw [factMoment, mul_sum, sum_congr rfl key, quadSum]
  simp only [eval_eq', mul_sum]
  -- move the sum over `ν` outside
  rw [sum_comm]
  refine sum_congr rfl fun a _ => ?_
  rw [sum_comm]
  refine sum_congr rfl fun b _ => ?_
  rw [sum_comm]
  refine sum_congr rfl fun c _ => ?_
  rw [sum_comm]
  refine sum_congr rfl fun d _ => sum_congr rfl fun ν _ => ?_
  ring

/-- The quadrature sum of `Δ_4^4`, evaluated by the kernel. -/
theorem quad_value :
    ∑ a ∈ range 13, ∑ b ∈ range 13, ∑ c ∈ range 13, ∑ d ∈ range 13,
      quadWeight a * quadWeight b * quadWeight c * quadWeight d *
        (((a : ℤ) - b) * ((a : ℤ) - c) * ((a : ℤ) - d) * ((b : ℤ) - c) * ((b : ℤ) - d) * ((c : ℤ) - d)) ^ 4 =
      9979200 ^ 4 * 3009871872000 := by
  decide

theorem eval_vandermonde_four (a b c d : ℕ) :
    eval (quadPoint a b c d) (vandermonde 4) =
      ((a : ℤ) - b) * ((a : ℤ) - c) * ((a : ℤ) - d) * ((b : ℤ) - c) * ((b : ℤ) - d) * ((c : ℤ) - d) := by
  have h0 : Ioi (0 : Fin 4) = {1, 2, 3} := by decide
  have h1 : Ioi (1 : Fin 4) = {2, 3} := by decide
  have h2 : Ioi (2 : Fin 4) = {3} := by decide
  have h3 : Ioi (3 : Fin 4) = ∅ := by decide
  simp [vandermonde, Fin.prod_univ_four, h0, h1, h2, h3, quadPoint, -mul_eq_mul_left_iff, -mul_eq_mul_right_iff]
  ring

/-- **Part I, Lemma 4.3 for `r = 4`**: `Z_4 = 3009871872000`. -/
theorem normalisingConstant_four : normalisingConstant 4 = 3009871872000 := by
  have h := factMoment_eq_quadSum (vandermonde 4 ^ 4) degLe_vandermonde_four_pow
  rw [quadSum] at h
  simp only [map_pow, eval_vandermonde_four] at h
  rw [quad_value] at h
  rw [normalisingConstant_eq, monomialMoment_zero]
  have h0 : (9979200 : ℤ) ^ 4 ≠ 0 := by norm_num
  exact mul_left_cancel₀ h0 h

/-- `Z_4` is not divisible by any prime `p > 7`. -/
theorem prime_not_dvd_normalisingConstant_four {p : ℕ} (hp : p.Prime) (hp7 : 7 < p) :
    ¬ (p : ℤ) ∣ normalisingConstant 4 := by
  rw [normalisingConstant_four, show (3009871872000 : ℤ) = ((2 ^ 19 * 3 ^ 8 * 5 ^ 3 * 7 : ℕ) : ℤ) by norm_num,
    Int.natCast_dvd_natCast]
  intro h
  have hq : ∀ q, q ≤ 7 → 0 < q → ¬ p ∣ q := fun q hq7 hq0 hd => by
    have := Nat.le_of_dvd hq0 hd
    omega
  rcases hp.dvd_mul.1 h with h | h7
  · rcases hp.dvd_mul.1 h with h | h5
    · rcases hp.dvd_mul.1 h with h2 | h3
      · exact hq 2 (by norm_num) (by norm_num) (hp.dvd_of_dvd_pow h2)
      · exact hq 3 (by norm_num) (by norm_num) (hp.dvd_of_dvd_pow h3)
    · exact hq 5 (by norm_num) (by norm_num) (hp.dvd_of_dvd_pow h5)
  · exact hq 7 (by norm_num) (by norm_num) h7

end AlonTarsiPPlus
