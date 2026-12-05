/-
Copyright (c) 2026 Nils Juenemann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Nils Juenemann
-/
import Mathlib
import AlonTarsiPPlus.PairInvariants

/-!
# The pair Laplacian on the power traces (Part I, proof of Lemma 4.1 (b))

`Lap = Σ_E ∂/∂y_E ∂/∂y'_E` (`lap`) and `Γ(F, G) = Σ_E ∂F/∂y_E ∂G/∂y'_E` (`gam`) on polynomials in the
pair variables. `lap_mul` is the product rule `Lap(FG) = F Lap G + G Lap F + Γ(F, G) + Γ(G, F)`. With
`A_E = e_{ij} - e_{ji}` (`AE`) one has the trace identities (`sum_trace_AE_mul_AE_mul`,
`sum_trace_AE_mul_trace_AE_mul`)
`Σ_E tr(A_E X A_E Z) = tr(X Zᵀ) - tr X tr Z`, `Σ_E tr(A_E X) tr(A_E Z) = tr(X Zᵀ) - tr(X Z)`,
and from them, for `p_k = tr((Y Y')^k)` and `p_0 = n`:

* `lap_pPow`: `Lap p_{k+1} = (k + 1) ((k + 1 - n) p_k - Σ_{s<k} p_s p_{k-s})` (equation (4.2) of the
  paper with `k + 1` for `k`);
* `gam_pPow`: `Γ(p_{a+1}, p_{b+1}) = -2 (a + 1)(b + 1) p_{a+b+1}`.
-/

namespace AlonTarsiPPlus

open MvPolynomial Finset
open scoped Matrix

section Lap

variable {K : Type*} [Field K] {n : ℕ}

/-- `Lap = Σ_E ∂/∂y_E ∂/∂y'_E`. -/
noncomputable def lap : MvPolynomial (PVar n) K →ₗ[K] MvPolynomial (PVar n) K :=
  ∑ E : Pair n, (pderiv (Sum.inl E)).toLinearMap ∘ₗ (pderiv (Sum.inr E)).toLinearMap

theorem lap_apply (F : MvPolynomial (PVar n) K) :
    lap F = ∑ E : Pair n, pderiv (Sum.inl E) (pderiv (Sum.inr E) F) := by
  simp [lap, LinearMap.sum_apply]

/-- `Γ(F, G) = Σ_E ∂F/∂y_E ∂G/∂y'_E`. -/
noncomputable def gam (F G : MvPolynomial (PVar n) K) : MvPolynomial (PVar n) K :=
  ∑ E : Pair n, pderiv (Sum.inl E) F * pderiv (Sum.inr E) G

theorem lap_mul (F G : MvPolynomial (PVar n) K) :
    lap (F * G) = F * lap G + G * lap F + gam F G + gam G F := by
  simp only [lap_apply, gam, pderiv_mul, map_add, Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun E _ => by ring

theorem gam_mul_left (F G H : MvPolynomial (PVar n) K) :
    gam (F * G) H = F * gam G H + G * gam F H := by
  simp only [gam, pderiv_mul, Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun E _ => by ring

theorem gam_mul_right (F G H : MvPolynomial (PVar n) K) :
    gam F (G * H) = G * gam F H + H * gam F G := by
  simp only [gam, pderiv_mul, Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun E _ => by ring

theorem gam_add_left (F G H : MvPolynomial (PVar n) K) : gam (F + G) H = gam F H + gam G H := by
  simp only [gam, map_add, add_mul, Finset.sum_add_distrib]

theorem gam_add_right (F G H : MvPolynomial (PVar n) K) : gam F (G + H) = gam F G + gam F H := by
  simp only [gam, map_add, mul_add, Finset.sum_add_distrib]

theorem gam_C_left (c : K) (H : MvPolynomial (PVar n) K) : gam (C c) H = 0 := by
  simp [gam]

theorem gam_C_right (c : K) (H : MvPolynomial (PVar n) K) : gam H (C c) = 0 := by
  simp [gam]

theorem lap_C (c : K) : lap (C c : MvPolynomial (PVar n) K) = 0 := by
  simp [lap_apply]

/-! ### Matrix derivatives -/

/-- Entrywise partial derivative of a matrix. -/
noncomputable def mderiv (v : PVar n) (M : Matrix (Fin n) (Fin n) (MvPolynomial (PVar n) K)) :
    Matrix (Fin n) (Fin n) (MvPolynomial (PVar n) K) :=
  M.map (pderiv v)

theorem mderiv_mul (v : PVar n) (M N : Matrix (Fin n) (Fin n) (MvPolynomial (PVar n) K)) :
    mderiv v (M * N) = mderiv v M * N + M * mderiv v N := by
  refine Matrix.ext fun i j => ?_
  simp only [mderiv, Matrix.map_apply, Matrix.mul_apply, Matrix.add_apply, map_sum, pderiv_mul,
    Finset.sum_add_distrib]

theorem mderiv_add (v : PVar n) (M N : Matrix (Fin n) (Fin n) (MvPolynomial (PVar n) K)) :
    mderiv v (M + N) = mderiv v M + mderiv v N := by
  refine Matrix.ext fun i j => ?_
  simp [mderiv]

theorem mderiv_pow (v : PVar n) (M : Matrix (Fin n) (Fin n) (MvPolynomial (PVar n) K)) (k : ℕ) :
    mderiv v (M ^ k) = ∑ s ∈ range k, M ^ s * mderiv v M * M ^ (k - 1 - s) := by
  induction k with
  | zero =>
    refine Matrix.ext fun i j => ?_
    simp only [pow_zero, Finset.range_zero, Finset.sum_empty, mderiv, Matrix.map_apply,
      Matrix.one_apply, Matrix.zero_apply]
    split_ifs <;> simp
  | succ k ih =>
    have e1 : mderiv v (M ^ (k + 1)) =
        (∑ s ∈ range k, M ^ s * mderiv v M * M ^ (k - 1 - s)) * M + M ^ k * mderiv v M := by
      rw [pow_succ, mderiv_mul, ih]
    have e2 : (∑ s ∈ range k, M ^ s * mderiv v M * M ^ (k - 1 - s)) * M =
        ∑ s ∈ range k, M ^ s * mderiv v M * M ^ (k + 1 - 1 - s) := by
      rw [Finset.sum_mul]
      refine Finset.sum_congr rfl fun s hs => ?_
      have hs' := Finset.mem_range.1 hs
      rw [Matrix.mul_assoc, ← pow_succ, show k - 1 - s + 1 = k + 1 - 1 - s by omega]
    rw [e1, e2, Finset.sum_range_succ, show k + 1 - 1 - k = 0 by omega, pow_zero, Matrix.mul_one]

theorem pderiv_trace (v : PVar n) (M : Matrix (Fin n) (Fin n) (MvPolynomial (PVar n) K)) :
    pderiv v (Matrix.trace M) = Matrix.trace (mderiv v M) := by
  simp [Matrix.trace, mderiv, map_sum]

theorem pderiv_trace_pow (v : PVar n) (M : Matrix (Fin n) (Fin n) (MvPolynomial (PVar n) K)) (k : ℕ) :
    pderiv v (Matrix.trace (M ^ (k + 1))) = (k + 1) • Matrix.trace (mderiv v M * M ^ k) := by
  rw [pderiv_trace, mderiv_pow, Matrix.trace_sum]
  rw [Finset.sum_congr rfl (g := fun _ => Matrix.trace (mderiv v M * M ^ k))]
  · rw [Finset.sum_const, Finset.card_range]
  · intro s hs
    have hs' := Finset.mem_range.1 hs
    rw [Matrix.mul_assoc, Matrix.trace_mul_comm, Matrix.mul_assoc, ← pow_add,
      show k + 1 - 1 - s + s = k by omega]

/-- `A_E = e_{ij} - e_{ji}` for `E = (i, j)`. -/
noncomputable def AE (E : Pair n) : Matrix (Fin n) (Fin n) (MvPolynomial (PVar n) K) :=
  Matrix.single E.1.1 E.1.2 1 - Matrix.single E.1.2 E.1.1 1

theorem mderiv_altMat (v : PVar n) (f : Pair n → MvPolynomial (PVar n) K) :
    mderiv v (altMat f) = altMat (fun E => pderiv v (f E)) := by
  ext i j
  simp only [mderiv, Matrix.map_apply, altMat_apply]
  split_ifs <;> simp

theorem altMat_indicator (E : Pair n) :
    altMat (fun E' : Pair n => if E' = E then (1 : MvPolynomial (PVar n) K) else 0) = AE E := by
  obtain ⟨⟨i, j⟩, hij⟩ := E
  refine Matrix.ext fun a b => ?_
  simp only [altMat_apply, AE, Matrix.sub_apply, Matrix.single_apply]
  rcases lt_trichotomy a b with h | rfl | h
  · rw [dite_eq_left h]
    have hba : ¬ (j = a ∧ i = b) := fun h' => by
      obtain ⟨rfl, rfl⟩ := h'; exact absurd (h.trans hij) (lt_irrefl _)
    by_cases hab : i = a ∧ j = b
    · obtain ⟨rfl, rfl⟩ := hab; simp [hba]
    · rw [ite_eq_right (fun h' => hab ⟨congrArg (fun p : Pair n => p.1.1) h' |>.symm,
        congrArg (fun p : Pair n => p.1.2) h' |>.symm⟩), ite_eq_right hab, ite_eq_right hba]
      simp
  · simp only [lt_irrefl, dite_false]
    have h1 : ¬ (i = a ∧ j = a) := fun h' => by obtain ⟨rfl, rfl⟩ := h'; exact lt_irrefl _ hij
    rw [ite_eq_right h1, ite_eq_right (fun h' => h1 ⟨h'.2, h'.1⟩), sub_zero]
  · rw [dite_eq_right (not_lt.2 h.le), dite_eq_left h]
    have hab : ¬ (i = a ∧ j = b) := fun h' => by
      obtain ⟨rfl, rfl⟩ := h'; exact absurd (h.trans hij) (lt_irrefl _)
    by_cases hba : j = a ∧ i = b
    · obtain ⟨rfl, rfl⟩ := hba; simp [hab]
    · rw [ite_eq_right (fun h' => hba ⟨congrArg (fun p : Pair n => p.1.2) h' |>.symm,
        congrArg (fun p : Pair n => p.1.1) h' |>.symm⟩), ite_eq_right hab, ite_eq_right hba]
      simp

theorem mderiv_inl_Ymat (E : Pair n) :
    mderiv (Sum.inl E) (Ymat : Matrix (Fin n) (Fin n) (MvPolynomial (PVar n) K)) = AE E := by
  rw [Ymat, mderiv_altMat, ← altMat_indicator]
  congr 1
  funext E'
  rw [pderiv_X]
  by_cases h : E' = E
  · subst h; simp
  · simp [h]

theorem mderiv_inr_Ymat (E : Pair n) :
    mderiv (Sum.inr E) (Ymat : Matrix (Fin n) (Fin n) (MvPolynomial (PVar n) K)) = 0 := by
  rw [Ymat, mderiv_altMat]
  refine Matrix.ext fun i j => ?_
  simp [altMat_apply, pderiv_X]

theorem mderiv_inl_Y'mat (E : Pair n) :
    mderiv (Sum.inl E) (Y'mat : Matrix (Fin n) (Fin n) (MvPolynomial (PVar n) K)) = 0 := by
  rw [Y'mat, mderiv_altMat]
  refine Matrix.ext fun i j => ?_
  simp [altMat_apply, pderiv_X]

theorem mderiv_inr_Y'mat (E : Pair n) :
    mderiv (Sum.inr E) (Y'mat : Matrix (Fin n) (Fin n) (MvPolynomial (PVar n) K)) = AE E := by
  rw [Y'mat, mderiv_altMat, ← altMat_indicator]
  congr 1
  funext E'
  rw [pderiv_X]
  by_cases h : E' = E
  · subst h; simp
  · simp [h]

theorem mderiv_AE (v : PVar n) (E : Pair n) :
    mderiv v (AE E : Matrix (Fin n) (Fin n) (MvPolynomial (PVar n) K)) = 0 := by
  refine Matrix.ext fun i j => ?_
  simp only [mderiv, AE, Matrix.map_apply, Matrix.sub_apply, Matrix.single_apply, Matrix.zero_apply]
  split_ifs <;> simp

/-! ### Trace identities -/

/-- Sum over pairs of a symmetrised function. -/
theorem sum_pair_sym {R : Type*} [AddCommGroup R] (g : Fin n → Fin n → R) :
    ∑ E : Pair n, (g E.1.1 E.1.2 + g E.1.2 E.1.1) = ∑ a, ∑ b, g a b - ∑ a, g a a := by
  rw [eq_sub_iff_add_eq, ← Fintype.sum_prod_type']
  have hsplit : ∀ p : Fin n × Fin n, g p.1 p.2 = (if p.1 < p.2 then g p.1 p.2 else 0) +
      (if p.2 < p.1 then g p.1 p.2 else 0) + (if p.1 = p.2 then g p.1 p.2 else 0) := by
    intro p
    rcases lt_trichotomy p.1 p.2 with h | h | h
    · simp [h, not_lt.2 h.le, h.ne]
    · simp [h]
    · simp [h, not_lt.2 h.le, h.ne']
  have e : ∑ p : Fin n × Fin n, g p.1 p.2 =
      ∑ p ∈ univ.filter (fun p : Fin n × Fin n => p.1 < p.2), g p.1 p.2 +
      ∑ p ∈ univ.filter (fun p : Fin n × Fin n => p.2 < p.1), g p.1 p.2 +
      ∑ p ∈ univ.filter (fun p : Fin n × Fin n => p.1 = p.2), g p.1 p.2 := by
    rw [Finset.sum_filter, Finset.sum_filter, Finset.sum_filter, ← Finset.sum_add_distrib,
      ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun p _ => hsplit p
  have h1 : ∑ p ∈ univ.filter (fun p : Fin n × Fin n => p.1 < p.2), g p.1 p.2 =
      ∑ E : Pair n, g E.1.1 E.1.2 :=
    Finset.sum_subtype _ (fun p => by simp) (fun p : Fin n × Fin n => g p.1 p.2)
  have h2 : ∑ p ∈ univ.filter (fun p : Fin n × Fin n => p.2 < p.1), g p.1 p.2 =
      ∑ E : Pair n, g E.1.2 E.1.1 := by
    rw [← Finset.sum_subtype (univ.filter (fun p : Fin n × Fin n => p.1 < p.2)) (fun p => by simp)
      (fun p : Fin n × Fin n => g p.2 p.1)]
    refine Finset.sum_nbij' Prod.swap Prod.swap (fun p hp => by simpa using hp)
      (fun p hp => by simpa using hp) (fun p _ => rfl) (fun p _ => rfl) (fun p _ => rfl)
  have h3 : ∑ p ∈ univ.filter (fun p : Fin n × Fin n => p.1 = p.2), g p.1 p.2 = ∑ a, g a a := by
    refine Finset.sum_nbij' Prod.fst (fun a => (a, a)) (fun p _ => by simp) (fun a _ => by simp)
      (fun p hp => ?_) (fun a _ => rfl) (fun p hp => ?_)
    · simp only [Finset.mem_filter] at hp
      exact Prod.ext rfl hp.2
    · simp only [Finset.mem_filter] at hp
      rw [hp.2]
  rw [e, h1, h2, h3, Finset.sum_add_distrib]

theorem trace_AE_mul (E : Pair n) (X : Matrix (Fin n) (Fin n) (MvPolynomial (PVar n) K)) :
    Matrix.trace (AE E * X) = X E.1.2 E.1.1 - X E.1.1 E.1.2 := by
  rw [AE, Matrix.sub_mul, Matrix.trace_sub, Matrix.trace_single_mul, Matrix.trace_single_mul]
  simp

theorem trace_AE_mul_AE_mul (E : Pair n) (X Z : Matrix (Fin n) (Fin n) (MvPolynomial (PVar n) K)) :
    Matrix.trace (AE E * X * AE E * Z) = X E.1.2 E.1.1 * Z E.1.2 E.1.1 - X E.1.2 E.1.2 * Z E.1.1 E.1.1 -
      X E.1.1 E.1.1 * Z E.1.2 E.1.2 + X E.1.1 E.1.2 * Z E.1.1 E.1.2 := by
  rw [AE]
  simp only [Matrix.sub_mul, Matrix.mul_sub, Matrix.single_mul_mul_single, Matrix.trace_sub,
    Matrix.trace_single_mul, smul_eq_mul, one_mul, mul_one]
  ring

/-- `Σ_E tr(A_E X) tr(A_E Z) = tr(X Zᵀ) - tr(X Z)`. -/
theorem sum_trace_AE_mul_trace_AE_mul (X Z : Matrix (Fin n) (Fin n) (MvPolynomial (PVar n) K)) :
    ∑ E : Pair n, Matrix.trace (AE E * X) * Matrix.trace (AE E * Z) =
      Matrix.trace (X * Zᵀ) - Matrix.trace (X * Z) := by
  have h := sum_pair_sym (fun a b => X b a * Z b a - X b a * Z a b)
  simp only [trace_AE_mul]
  rw [show (∑ E : Pair n, (X E.1.2 E.1.1 - X E.1.1 E.1.2) * (Z E.1.2 E.1.1 - Z E.1.1 E.1.2)) =
      ∑ E : Pair n, ((X E.1.2 E.1.1 * Z E.1.2 E.1.1 - X E.1.2 E.1.1 * Z E.1.1 E.1.2) +
        (X E.1.1 E.1.2 * Z E.1.1 E.1.2 - X E.1.1 E.1.2 * Z E.1.2 E.1.1)) from
    Finset.sum_congr rfl fun E _ => by ring, h]
  simp only [sub_self, Finset.sum_const_zero, sub_zero, Matrix.trace, Matrix.diag, Matrix.mul_apply,
    Matrix.transpose_apply, Finset.sum_sub_distrib]
  rw [Finset.sum_comm (f := fun a b => X b a * Z b a), Finset.sum_comm (f := fun a b => X b a * Z a b)]

/-- `Σ_E tr(A_E X A_E Z) = tr(X Zᵀ) - tr X tr Z`. -/
theorem sum_trace_AE_mul_AE_mul (X Z : Matrix (Fin n) (Fin n) (MvPolynomial (PVar n) K)) :
    ∑ E : Pair n, Matrix.trace (AE E * X * AE E * Z) =
      Matrix.trace (X * Zᵀ) - Matrix.trace X * Matrix.trace Z := by
  have h := sum_pair_sym (fun a b => X b a * Z b a - X b b * Z a a)
  simp only [trace_AE_mul_AE_mul]
  rw [show (∑ E : Pair n, (X E.1.2 E.1.1 * Z E.1.2 E.1.1 - X E.1.2 E.1.2 * Z E.1.1 E.1.1 -
      X E.1.1 E.1.1 * Z E.1.2 E.1.2 + X E.1.1 E.1.2 * Z E.1.1 E.1.2)) =
      ∑ E : Pair n, ((X E.1.2 E.1.1 * Z E.1.2 E.1.1 - X E.1.2 E.1.2 * Z E.1.1 E.1.1) +
        (X E.1.1 E.1.2 * Z E.1.1 E.1.2 - X E.1.1 E.1.1 * Z E.1.2 E.1.2)) from
    Finset.sum_congr rfl fun E _ => by ring, h]
  simp only [sub_self, Finset.sum_const_zero, sub_zero, Matrix.trace, Matrix.diag, Matrix.mul_apply,
    Matrix.transpose_apply, Finset.sum_sub_distrib, Finset.sum_mul_sum]
  rw [Finset.sum_comm (f := fun a b => X b a * Z b a)]
  congr 1
  rw [Finset.sum_comm]

/-! ### `Lap` and `Γ` on the power traces -/

theorem mul_pow_mul_comm {R : Type*} [Semiring R] (A B : R) (m : ℕ) : A * (B * A) ^ m = (A * B) ^ m * A := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [pow_succ, ← mul_assoc, ih, pow_succ]
    simp only [mul_assoc]

theorem Ymat_transpose : (Ymat : Matrix (Fin n) (Fin n) (MvPolynomial (PVar n) K))ᵀ = -Ymat :=
  altMat_transpose _

theorem Y'mat_transpose : (Y'mat : Matrix (Fin n) (Fin n) (MvPolynomial (PVar n) K))ᵀ = -Y'mat :=
  altMat_transpose _

/-- `tr(Y' (Y Y')^m Y) = p_{m+1}`. -/
theorem trace_Y'_pow_Y (m : ℕ) :
    Matrix.trace (Y'mat * (Ymat * Y'mat) ^ m * Ymat : Matrix (Fin n) (Fin n) (MvPolynomial (PVar n) K)) =
      pPow (m + 1) := by
  rw [Matrix.mul_assoc, Matrix.trace_mul_comm, Matrix.mul_assoc, pPow, pow_succ]

/-- `(Y' (Y Y')^m Y)ᵀ = (Y Y')^{m+1}`. -/
theorem transpose_Y'_pow_Y (m : ℕ) :
    (Y'mat * (Ymat * Y'mat) ^ m * Ymat : Matrix (Fin n) (Fin n) (MvPolynomial (PVar n) K))ᵀ =
      (Ymat * Y'mat) ^ (m + 1) := by
  rw [Matrix.transpose_mul, Matrix.transpose_mul, Matrix.transpose_pow, Matrix.transpose_mul,
    Ymat_transpose, Y'mat_transpose]
  simp only [Matrix.neg_mul, Matrix.mul_neg, neg_neg]
  rw [← Matrix.mul_assoc, mul_pow_mul_comm, pow_succ, Matrix.mul_assoc]

theorem trace_Y'Y_pow (m : ℕ) :
    Matrix.trace ((Y'mat * Ymat : Matrix (Fin n) (Fin n) (MvPolynomial (PVar n) K)) ^ m) = pPow m := by
  rcases m with _ | m
  · simp [pPow]
  · rw [pow_succ', Matrix.mul_assoc, mul_pow_mul_comm, ← Matrix.mul_assoc, trace_Y'_pow_Y]

theorem pderiv_inl_pPow (E : Pair n) (k : ℕ) :
    pderiv (Sum.inl E) (pPow (k + 1) : MvPolynomial (PVar n) K) =
      (k + 1) • Matrix.trace (AE E * Y'mat * (Ymat * Y'mat) ^ k) := by
  rw [pPow, pderiv_trace_pow, mderiv_mul, mderiv_inl_Ymat, mderiv_inl_Y'mat, Matrix.mul_zero, add_zero]

theorem pderiv_inr_pPow (E : Pair n) (k : ℕ) :
    pderiv (Sum.inr E) (pPow (k + 1) : MvPolynomial (PVar n) K) =
      (k + 1) • Matrix.trace (AE E * (Ymat * Y'mat) ^ k * Ymat) := by
  rw [pPow, pderiv_trace_pow, mderiv_mul, mderiv_inr_Ymat, mderiv_inr_Y'mat, Matrix.zero_mul, zero_add,
    Matrix.mul_assoc, Matrix.trace_mul_comm, Matrix.mul_assoc]

theorem mul_pow_mul_pow {R : Type*} [Semiring R] (A B : R) (a b : ℕ) :
    A * (B * A) ^ a * (B * (A * B) ^ b) = (A * B) ^ (a + b + 1) := by
  rw [mul_pow_mul_comm, mul_assoc, ← mul_assoc A B, ← pow_succ', ← pow_add,
    show a + (b + 1) = a + b + 1 by omega]

theorem mderiv_inl_AE_pow_Y (E : Pair n) (k : ℕ) :
    mderiv (Sum.inl E) (AE E * (Ymat * Y'mat) ^ k * Ymat :
      Matrix (Fin n) (Fin n) (MvPolynomial (PVar n) K)) =
      ∑ s ∈ range k, AE E * (Ymat * Y'mat) ^ s * AE E * (Y'mat * (Ymat * Y'mat) ^ (k - 1 - s) * Ymat) +
        AE E * (Ymat * Y'mat) ^ k * AE E * 1 := by
  rw [mderiv_mul, mderiv_mul, mderiv_AE, mderiv_inl_Ymat, mderiv_pow, mderiv_mul, mderiv_inl_Ymat,
    mderiv_inl_Y'mat]
  simp only [Matrix.zero_mul, zero_add, Matrix.mul_zero, add_zero, Matrix.mul_one, Matrix.mul_sum,
    Matrix.sum_mul, Matrix.mul_assoc]

/-- **Equation (4.2)**: `Lap p_{k+1} = (k + 1) ((k + 1 - n) p_k - Σ_{s<k} p_s p_{k-s})`. -/
theorem lap_pPow (k : ℕ) :
    lap (pPow (k + 1) : MvPolynomial (PVar n) K) = (k + 1) • (C ((k : K) + 1 - n) * pPow k -
      ∑ s ∈ range k, pPow s * pPow (k - s)) := by
  have hterm : ∀ E : Pair n, pderiv (Sum.inl E) (pderiv (Sum.inr E)
      (pPow (k + 1) : MvPolynomial (PVar n) K)) =
      (k + 1) • (∑ s ∈ range k, Matrix.trace (AE E * (Ymat * Y'mat) ^ s * AE E *
        (Y'mat * (Ymat * Y'mat) ^ (k - 1 - s) * Ymat)) +
        Matrix.trace (AE E * (Ymat * Y'mat) ^ k * AE E * 1)) := by
    intro E
    rw [pderiv_inr_pPow, map_nsmul, pderiv_trace, mderiv_inl_AE_pow_Y, Matrix.trace_add,
      Matrix.trace_sum]
  rw [lap_apply, Finset.sum_congr rfl fun E _ => hterm E, ← Finset.smul_sum, Finset.sum_add_distrib,
    Finset.sum_comm, sum_trace_AE_mul_AE_mul]
  simp only [sum_trace_AE_mul_AE_mul, Matrix.transpose_one, Matrix.mul_one, Matrix.trace_one,
    Fintype.card_fin]
  have h1 : ∀ s ∈ range k,
      Matrix.trace ((Ymat * Y'mat) ^ s * (Y'mat * (Ymat * Y'mat) ^ (k - 1 - s) * Ymat)ᵀ) -
        Matrix.trace ((Ymat * Y'mat) ^ s) *
          Matrix.trace (Y'mat * (Ymat * Y'mat) ^ (k - 1 - s) * Ymat) =
      (pPow k - pPow s * pPow (k - s) : MvPolynomial (PVar n) K) := by
    intro s hs
    have hs' := Finset.mem_range.1 hs
    rw [transpose_Y'_pow_Y, trace_Y'_pow_Y, ← pow_add, show s + (k - 1 - s + 1) = k by omega,
      show k - 1 - s + 1 = k - s by omega]
    rfl
  have h2 : (∑ s ∈ range k, (pPow k - pPow s * pPow (k - s) : MvPolynomial (PVar n) K)) +
      (pPow k - pPow k * (n : MvPolynomial (PVar n) K)) =
      C ((k : K) + 1 - n) * pPow k - ∑ s ∈ range k, pPow s * pPow (k - s) := by
    rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_range]
    simp only [map_sub, map_add, map_natCast, map_one, nsmul_eq_mul]
    ring
  rw [Finset.sum_congr rfl h1]
  exact congrArg _ h2

/-- `Γ(p_{a+1}, p_{b+1}) = -2 (a + 1)(b + 1) p_{a+b+1}`. -/
theorem gam_pPow (a b : ℕ) :
    gam (pPow (a + 1) : MvPolynomial (PVar n) K) (pPow (b + 1)) =
      -((2 * (a + 1) * (b + 1)) • pPow (a + b + 1)) := by
  simp only [gam, pderiv_inl_pPow, pderiv_inr_pPow]
  have e : ∀ E : Pair n, ((a + 1) • Matrix.trace (AE E * Y'mat * (Ymat * Y'mat) ^ a)) *
      ((b + 1) • Matrix.trace (AE E * (Ymat * Y'mat) ^ b * Ymat)) =
      ((a + 1) * (b + 1)) • (Matrix.trace (AE E * (Y'mat * (Ymat * Y'mat) ^ a)) *
        Matrix.trace (AE E * ((Ymat * Y'mat) ^ b * Ymat)) : MvPolynomial (PVar n) K) := by
    intro E
    simp only [Matrix.mul_assoc, smul_mul_smul_comm]
  rw [Finset.sum_congr rfl fun E _ => e E, ← Finset.smul_sum, sum_trace_AE_mul_trace_AE_mul]
  have hMt : (Ymat * Y'mat : Matrix (Fin n) (Fin n) (MvPolynomial (PVar n) K))ᵀ = Y'mat * Ymat := by
    rw [Matrix.transpose_mul, Ymat_transpose, Y'mat_transpose, neg_mul_neg]
  have h1 : Matrix.trace (Y'mat * (Ymat * Y'mat) ^ a * ((Ymat * Y'mat) ^ b * Ymat)ᵀ :
      Matrix (Fin n) (Fin n) (MvPolynomial (PVar n) K)) = -pPow (a + b + 1) := by
    rw [Matrix.transpose_mul, Matrix.transpose_pow, hMt, Ymat_transpose]
    simp only [Matrix.neg_mul, Matrix.mul_neg, Matrix.trace_neg]
    rw [mul_pow_mul_pow, trace_Y'Y_pow]
  have h2 : Matrix.trace (Y'mat * (Ymat * Y'mat) ^ a * ((Ymat * Y'mat) ^ b * Ymat) :
      Matrix (Fin n) (Fin n) (MvPolynomial (PVar n) K)) = pPow (a + b + 1) := by
    rw [← Matrix.mul_assoc, Matrix.mul_assoc Y'mat, ← pow_add, trace_Y'_pow_Y]
  rw [h1, h2]
  simp only [nsmul_eq_mul]
  push_cast
  ring

end Lap

end AlonTarsiPPlus
