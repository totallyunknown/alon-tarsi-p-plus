/-
Copyright (c) 2026 Nils Juenemann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Nils Juenemann
-/
import Mathlib

/-!
# Interpolation on a lower set (Lemma A.9)

Let `A` be a finite lower set in `ℕ^n` (`n = 4` in the paper), and for each coordinate `i` let
`x^{(i)}_0, x^{(i)}_1, ...` be distinct nodes in a field (`x i : ℕ → K` injective). The grid point of `α ∈ A` is
`x_α = (x^{(1)}_{α_1}, ..., x^{(n)}_{α_n})` (`gridPoint`), and the Newton polynomial of `α` is
`N_α(x) = ∏_i ∏_{q < α_i} (x_i - x^{(i)}_q)` (`newtonPoly`).

* `isMonicBelow_newtonPoly`: `N_α` is `x^α` plus monomials `x^β` with `β ≤ α`, `β ≠ α` (triangularity).
* `eval_newtonPoly_eq_zero`, `eval_newtonPoly_self_ne_zero`: `N_α(x_β) = 0` unless `α ≤ β`, and `N_α(x_α) ≠ 0`.
* `eq_zero_of_eval_gridPoint` and `eq_of_eval_gridPoint` (**Lemma A.9**): a polynomial with monomial support in
  `A` is determined by its values at the points `x_α`, `α ∈ A`.

The second statement of Lemma A.9, that the coefficients in the Newton basis are obtained by one-variable divided
differences along each axis, describes the algorithm and is not formalised.
-/

namespace AlonTarsiPPlus

open Finset MvPolynomial

section Interpolation

variable {n : ℕ} {K : Type*} [Field K]

/-- The grid point `x_α = (x^{(i)}_{α_i})_i`. -/
def gridPoint (x : Fin n → ℕ → K) (α : Fin n →₀ ℕ) : Fin n → K := fun i => x i (α i)

/-- The Newton polynomial `N_α = ∏_i ∏_{q < α_i} (X_i - x^{(i)}_q)`. -/
noncomputable def newtonPoly (x : Fin n → ℕ → K) (α : Fin n →₀ ℕ) : MvPolynomial (Fin n) K :=
  ∏ i, ∏ q ∈ range (α i), (X i - C (x i q))

/-- `f` has monomial support in `{β : β ≤ d}` and coefficient `1` at `d`. -/
def IsMonicBelow (d : Fin n →₀ ℕ) (f : MvPolynomial (Fin n) K) : Prop :=
  (∀ β ∈ f.support, β ≤ d) ∧ f.coeff d = 1

theorem isMonicBelow_one : IsMonicBelow (0 : Fin n →₀ ℕ) (1 : MvPolynomial (Fin n) K) := by
  refine ⟨fun β hβ => ?_, by simp⟩
  rw [mem_support_iff, show (1 : MvPolynomial (Fin n) K) = C 1 from rfl, coeff_C] at hβ
  split_ifs at hβ with h
  · exact h ▸ le_rfl
  · exact absurd rfl hβ

theorem IsMonicBelow.mul {d e : Fin n →₀ ℕ} {f g : MvPolynomial (Fin n) K} (hf : IsMonicBelow d f)
    (hg : IsMonicBelow e g) : IsMonicBelow (d + e) (f * g) := by
  classical
  refine ⟨fun β hβ => ?_, ?_⟩
  · obtain ⟨a, ha, b, hb, rfl⟩ := Finset.mem_add.1 (support_mul f g hβ)
    exact add_le_add (hf.1 a ha) (hg.1 b hb)
  · rw [coeff_mul, sum_eq_single (d, e)]
    · rw [hf.2, hg.2, one_mul]
    · rintro ⟨a, b⟩ hab hne
      rw [Finset.HasAntidiagonal.mem_antidiagonal] at hab
      by_cases ha : f.coeff a = 0
      · rw [ha, zero_mul]
      by_cases hb : g.coeff b = 0
      · rw [hb, mul_zero]
      exfalso
      have h1 := Finsupp.le_def.1 (hf.1 a (mem_support_iff.2 ha))
      have h2 := Finsupp.le_def.1 (hg.1 b (mem_support_iff.2 hb))
      apply hne
      have h3 : ∀ i, a i + b i = d i + e i := fun i => by
        have := DFunLike.congr_fun hab i
        simpa using this
      have had : a = d := Finsupp.ext fun i => by have := h1 i; have := h2 i; have := h3 i; omega
      have hbe : b = e := Finsupp.ext fun i => by have := h1 i; have := h2 i; have := h3 i; omega
      rw [had, hbe]
    · intro h
      exfalso
      apply h
      rw [Finset.HasAntidiagonal.mem_antidiagonal]

theorem IsMonicBelow.prod {κ : Type*} (T : Finset κ) (d : κ → Fin n →₀ ℕ) (f : κ → MvPolynomial (Fin n) K)
    (h : ∀ t ∈ T, IsMonicBelow (d t) (f t)) : IsMonicBelow (∑ t ∈ T, d t) (∏ t ∈ T, f t) := by
  classical
  induction T using Finset.induction_on with
  | empty => simpa using isMonicBelow_one
  | insert a T ha ih =>
    rw [sum_insert ha, prod_insert ha]
    exact (h a (mem_insert_self a T)).mul (ih fun t ht => h t (mem_insert_of_mem ht))

theorem isMonicBelow_X_sub_C (i : Fin n) (c : K) :
    IsMonicBelow (Finsupp.single i 1) (X i - C c : MvPolynomial (Fin n) K) := by
  classical
  refine ⟨fun β hβ => ?_, ?_⟩
  · rcases mem_union.1 (MvPolynomial.support_sub (Fin n) _ _ hβ) with h | h
    · rw [support_X, mem_singleton] at h
      exact h ▸ le_rfl
    · rw [mem_support_iff, coeff_C] at h
      split_ifs at h with h0
      · rw [← h0]
        exact Finsupp.le_def.2 fun _ => Nat.zero_le _
      · exact absurd rfl h
  · have h0 : (0 : Fin n →₀ ℕ) ≠ Finsupp.single i 1 := (Finsupp.single_ne_zero.2 one_ne_zero).symm
    simp [coeff_C, h0]

/-- **Triangularity of the Newton basis**: `N_α = x^α + (monomials x^β with β < α)`. -/
theorem isMonicBelow_newtonPoly (x : Fin n → ℕ → K) (α : Fin n →₀ ℕ) : IsMonicBelow α (newtonPoly x α) := by
  have h : IsMonicBelow (∑ i, ∑ _q ∈ range (α i), Finsupp.single i 1) (newtonPoly x α) :=
    IsMonicBelow.prod _ _ _ fun i _ => IsMonicBelow.prod _ _ _ fun q _ => isMonicBelow_X_sub_C i (x i q)
  have hα : ∑ i, ∑ _q ∈ range (α i), Finsupp.single i 1 = α := by
    simp only [sum_const, card_range, Finsupp.smul_single, smul_eq_mul, mul_one]
    exact Finsupp.univ_sum_single α
  rwa [hα] at h

theorem eval_newtonPoly (x : Fin n → ℕ → K) (α β : Fin n →₀ ℕ) :
    eval (gridPoint x β) (newtonPoly x α) = ∏ i, ∏ q ∈ range (α i), (x i (β i) - x i q) := by
  simp [newtonPoly, gridPoint, map_prod]

/-- `N_α(x_β) = 0` unless `α ≤ β`. -/
theorem eval_newtonPoly_eq_zero (x : Fin n → ℕ → K) {α β : Fin n →₀ ℕ} (h : ¬ α ≤ β) :
    eval (gridPoint x β) (newtonPoly x α) = 0 := by
  rw [eval_newtonPoly]
  obtain ⟨i, hi⟩ : ∃ i, β i < α i := by
    by_contra h'
    exact h (Finsupp.le_def.2 fun i => not_lt.1 fun hlt => h' ⟨i, hlt⟩)
  exact prod_eq_zero (mem_univ i) (prod_eq_zero (mem_range.2 hi) (sub_self _))

/-- `N_α(x_α) ≠ 0` for distinct nodes. -/
theorem eval_newtonPoly_self_ne_zero (x : Fin n → ℕ → K) (hx : ∀ i, Function.Injective (x i))
    (α : Fin n →₀ ℕ) : eval (gridPoint x α) (newtonPoly x α) ≠ 0 := by
  rw [eval_newtonPoly]
  refine prod_ne_zero_iff.2 fun i _ => prod_ne_zero_iff.2 fun q hq => sub_ne_zero.2 fun h => ?_
  have := hx i h
  rw [mem_range] at hq
  omega

/-- **Lemma A.9.** Let `A` be a finite lower set and let the nodes be distinct in each coordinate. A polynomial
with monomial support in `A` that vanishes at all grid points `x_α`, `α ∈ A`, is zero. -/
theorem eq_zero_of_eval_gridPoint (x : Fin n → ℕ → K) (hx : ∀ i, Function.Injective (x i)) :
    ∀ (A : Finset (Fin n →₀ ℕ)), (∀ α ∈ A, ∀ β ≤ α, β ∈ A) → ∀ f : MvPolynomial (Fin n) K,
      (∀ β ∈ f.support, β ∈ A) → (∀ α ∈ A, eval (gridPoint x α) f = 0) → f = 0 := by
  intro A
  induction A using Finset.strongInduction with
  | H A ih =>
  intro hA f hsupp hzero
  rcases A.eq_empty_or_nonempty with rfl | hne
  · exact support_eq_empty.1 (eq_empty_of_forall_notMem fun β hβ => notMem_empty β (hsupp β hβ))
  obtain ⟨α, hαmax⟩ := A.exists_maximal hne
  have hαA : α ∈ A := hαmax.1
  have hmax : ∀ β ∈ A, α ≤ β → β = α := fun β hβ h => le_antisymm (hαmax.2 hβ h) h
  have hN := isMonicBelow_newtonPoly x α
  obtain ⟨c, hc⟩ : ∃ c, c = f.coeff α := ⟨_, rfl⟩
  -- `f' = f - c N_α` has support in `A \ {α}` and vanishes on its grid
  have hsupp' : ∀ β ∈ (f - C c * newtonPoly x α).support, β ∈ A.erase α := by
    intro β hβ
    refine mem_erase.2 ⟨?_, ?_⟩
    · rintro rfl
      apply mem_support_iff.1 hβ
      rw [coeff_sub, coeff_C_mul, hN.2, mul_one, hc, sub_self]
    · classical
      rcases mem_union.1 (MvPolynomial.support_sub (Fin n) _ _ hβ) with h | h
      · exact hsupp β h
      · rw [mem_support_iff, coeff_C_mul] at h
        exact hA α hαA β (hN.1 β (mem_support_iff.2 (right_ne_zero_of_mul h)))
  have hA' : ∀ γ ∈ A.erase α, ∀ β ≤ γ, β ∈ A.erase α := by
    intro γ hγ β hβ
    obtain ⟨hγα, hγA⟩ := mem_erase.1 hγ
    refine mem_erase.2 ⟨?_, hA γ hγA β hβ⟩
    rintro rfl
    exact hγα (hmax γ hγA hβ)
  have hzero' : ∀ γ ∈ A.erase α, eval (gridPoint x γ) (f - C c * newtonPoly x α) = 0 := by
    intro γ hγ
    obtain ⟨hγα, hγA⟩ := mem_erase.1 hγ
    rw [eval_sub, eval_mul, eval_C, hzero γ hγA, eval_newtonPoly_eq_zero x fun h => hγα (hmax γ hγA h),
      mul_zero, sub_zero]
  have hf' := ih (A.erase α) (erase_ssubset hαA) hA' _ hsupp' hzero'
  -- so `f = c N_α`, and `c = 0` from the value at `x_α`
  have hf : f = C c * newtonPoly x α := sub_eq_zero.1 hf'
  have hc0 : c = 0 := by
    have := hzero α hαA
    rw [hf, eval_mul, eval_C] at this
    exact (mul_eq_zero.1 this).resolve_right (eval_newtonPoly_self_ne_zero x hx α)
  rw [hf, hc0, C_0, zero_mul]

/-- **Lemma A.9**, uniqueness form: two polynomials with monomial support in a finite lower set `A` that agree at
the grid points `x_α`, `α ∈ A`, are equal. -/
theorem eq_of_eval_gridPoint (x : Fin n → ℕ → K) (hx : ∀ i, Function.Injective (x i)) (A : Finset (Fin n →₀ ℕ))
    (hA : ∀ α ∈ A, ∀ β ≤ α, β ∈ A) (f g : MvPolynomial (Fin n) K) (hf : ∀ β ∈ f.support, β ∈ A)
    (hg : ∀ β ∈ g.support, β ∈ A) (h : ∀ α ∈ A, eval (gridPoint x α) f = eval (gridPoint x α) g) : f = g := by
  classical
  refine sub_eq_zero.1 (eq_zero_of_eval_gridPoint x hx A hA (f - g) (fun β hβ => ?_) fun α hα => ?_)
  · rcases mem_union.1 (MvPolynomial.support_sub (Fin n) f g hβ) with h' | h'
    · exact hf β h'
    · exact hg β h'
  · rw [eval_sub, h α hα, sub_self]

end Interpolation

end AlonTarsiPPlus
