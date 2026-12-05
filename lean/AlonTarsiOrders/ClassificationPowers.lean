/-
Copyright (c) 2026 Nils Juenemann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Nils Juenemann
-/
import Mathlib

/-!
# Transfer matrices of the Leibniz route and their powers (Theorem 5.5, Section 5.4)

The ring `LA = ℚ[t, s] / (t², s²)` (`DualNumber (DualNumber ℚ)`; `t` the inner, `s` the outer `ε`) carries one
nilpotent variable per layer: `s` for a start or a mark of `σ`, `t` for one of `τ`. `mkA a b c d` is
`a + b t + c s + d s t`.

The transfer matrices of the cycles of `θ`:
* `MU α β`: a cycle of `π`, letters `σ` (arc of `σ`), `τ` (arc of `τ`), `B` (common arc, both choices of the
  layer summed); `MUs`, `MUt`, `MUB` keep only the columns of the letters whose vertex lies in `A_σ`, in `A_τ`,
  in both (these enter through the signs `(-1)^c` of complete cycles).
* `Mr α`: a cycle of `ρ` (common arcs between fixed points of `π`), letters `I` (in `A'`) and `O`; `MrI` keeps the
  column `I`.

`pow_MU` etc. give closed forms of the powers (`α + 2 β ≠ 0`; `Mr` from the second power on), and
`trace_combination_eq` the resulting weight of a cycle of length `l = k + 2`:
`-tr MU^l + 2 tr MUs^l + 2 tr MUt^l - 4 tr MUB^l + tr Mr^l = cycW α β l`, where
`cycW α β l = 3(-α)^l - (2β)^l + (s + t) l β G_l + s t wST α β l`, `G_l = ((2β)^l - (-α)^l)/(α + 2β)`.
The closed forms were found by fitting and are checked here by induction.
-/

namespace AlonTarsiOrders

namespace ClassificationPowers

/-- The ring `ℚ[t, s] / (t², s²)`. -/
abbrev LA := DualNumber (DualNumber ℚ)

open TrivSqZeroExt

/-- `mkA a b c d = a + b t + c s + d s t`. -/
def mkA (a b c d : ℚ) : LA := inl (inl a + inr b) + inr (inl c + inr d)

@[simp] theorem mkA_fst_fst (a b c d : ℚ) : (mkA a b c d).fst.fst = a := by simp [mkA]
@[simp] theorem mkA_fst_snd (a b c d : ℚ) : (mkA a b c d).fst.snd = b := by simp [mkA]
@[simp] theorem mkA_snd_fst (a b c d : ℚ) : (mkA a b c d).snd.fst = c := by simp [mkA]
@[simp] theorem mkA_snd_snd (a b c d : ℚ) : (mkA a b c d).snd.snd = d := by simp [mkA]

theorem LA_ext {x y : LA} (h1 : x.fst.fst = y.fst.fst) (h2 : x.fst.snd = y.fst.snd)
    (h3 : x.snd.fst = y.snd.fst) (h4 : x.snd.snd = y.snd.snd) : x = y :=
  TrivSqZeroExt.ext (TrivSqZeroExt.ext h1 h2) (TrivSqZeroExt.ext h3 h4)

theorem eq_mkA (x : LA) : x = mkA x.fst.fst x.fst.snd x.snd.fst x.snd.snd := LA_ext (by simp) (by simp) (by simp)
  (by simp)

theorem mkA_inj {a b c d a' b' c' d' : ℚ} :
    mkA a b c d = mkA a' b' c' d' ↔ a = a' ∧ b = b' ∧ c = c' ∧ d = d' := by
  constructor
  · intro h
    refine ⟨?_, ?_, ?_, ?_⟩
    · simpa using congrArg (fun x : LA => x.fst.fst) h
    · simpa using congrArg (fun x : LA => x.fst.snd) h
    · simpa using congrArg (fun x : LA => x.snd.fst) h
    · simpa using congrArg (fun x : LA => x.snd.snd) h
  · rintro ⟨rfl, rfl, rfl, rfl⟩; rfl

@[simp] theorem mkA_mul (a b c d a' b' c' d' : ℚ) :
    mkA a b c d * mkA a' b' c' d' =
      mkA (a * a') (a * b' + b * a') (a * c' + c * a') (a * d' + d * a' + b * c' + c * b') :=
  LA_ext (by simp) (by simp <;> ring) (by simp <;> ring) (by simp <;> ring)

@[simp] theorem mkA_add (a b c d a' b' c' d' : ℚ) :
    mkA a b c d + mkA a' b' c' d' = mkA (a + a') (b + b') (c + c') (d + d') :=
  LA_ext (by simp) (by simp) (by simp) (by simp)

@[simp] theorem mkA_sub (a b c d a' b' c' d' : ℚ) :
    mkA a b c d - mkA a' b' c' d' = mkA (a - a') (b - b') (c - c') (d - d') :=
  LA_ext (by simp) (by simp) (by simp) (by simp)

@[simp] theorem mkA_neg (a b c d : ℚ) : -mkA a b c d = mkA (-a) (-b) (-c) (-d) :=
  LA_ext (by simp) (by simp) (by simp) (by simp)

@[simp] theorem mkA_smul (q a b c d : ℚ) : q • mkA a b c d = mkA (q * a) (q * b) (q * c) (q * d) :=
  LA_ext (by simp) (by simp) (by simp) (by simp)

theorem mkA_zero : (0 : LA) = mkA 0 0 0 0 := LA_ext (by simp) (by simp) (by simp) (by simp)

theorem mkA_one : (1 : LA) = mkA 1 0 0 0 := LA_ext (by simp) (by simp) (by simp) (by simp)

/-- The transfer matrix of a cycle of `π` (letters `σ, τ, B`; rows: letter of the tail of an arc). -/
def MU (α β : ℚ) : Matrix (Fin 3) (Fin 3) LA :=
  !![mkA (-α) β 0 0, mkA 0 β 0 0, mkA 0 (-2*β) 0 0;
    mkA 0 0 β 0, mkA (-α) 0 β 0, mkA 0 0 (-2*β) 0;
    mkA (-β) 0 0 0, mkA (-β) 0 0 0, mkA (2*β) 0 0 0]

/-- `MU` with the column `τ` removed. -/
def MUs (α β : ℚ) : Matrix (Fin 3) (Fin 3) LA :=
  !![mkA (-α) β 0 0, mkA 0 0 0 0, mkA 0 (-2*β) 0 0;
    mkA 0 0 β 0, mkA 0 0 0 0, mkA 0 0 (-2*β) 0;
    mkA (-β) 0 0 0, mkA 0 0 0 0, mkA (2*β) 0 0 0]

/-- `MU` with the column `σ` removed. -/
def MUt (α β : ℚ) : Matrix (Fin 3) (Fin 3) LA :=
  !![mkA 0 0 0 0, mkA 0 β 0 0, mkA 0 (-2*β) 0 0;
    mkA 0 0 0 0, mkA (-α) 0 β 0, mkA 0 0 (-2*β) 0;
    mkA 0 0 0 0, mkA (-β) 0 0 0, mkA (2*β) 0 0 0]

/-- `MU` with the columns `σ, τ` removed. -/
def MUB (α β : ℚ) : Matrix (Fin 3) (Fin 3) LA :=
  !![mkA 0 0 0 0, mkA 0 0 0 0, mkA 0 (-2*β) 0 0;
    mkA 0 0 0 0, mkA 0 0 0 0, mkA 0 0 (-2*β) 0;
    mkA 0 0 0 0, mkA 0 0 0 0, mkA (2*β) 0 0 0]

/-- The transfer matrix of a cycle of `ρ` (letters `I`, `O`). -/
def Mr (α : ℚ) : Matrix (Fin 2) (Fin 2) LA :=
  !![mkA (-α) 0 0 0, mkA α 0 0 0;
    mkA 0 0 0 (-α), mkA 0 0 0 0]

/-- `Mr` with the column `O` removed. -/
def MrI (α : ℚ) : Matrix (Fin 2) (Fin 2) LA :=
  !![mkA (-α) 0 0 0, mkA 0 0 0 0;
    mkA 0 0 0 (-α), mkA 0 0 0 0]

/-- A coefficient of a closed form. -/
def cf0 (α β : ℚ) (k : ℕ) : ℚ := (-α)^(k+1)

/-- A coefficient of a closed form. -/
def cf1 (α β : ℚ) (k : ℕ) : ℚ := (-(-α)^(k+1)*α*β*((k:ℚ)+1) - 2*(-α)^(k+1)*β^2*((k:ℚ)+1) - 2*(-α)^(k+1)*β^2 + 2*(2*β)^(k+1)*β^2)/((α + 2*β)^2)

/-- A coefficient of a closed form. -/
def cf2 (α β : ℚ) (k : ℕ) : ℚ := ((-α)^(k+1)*α^2*β^2*((k:ℚ)+1)^2 - (-α)^(k+1)*α^2*β^2*((k:ℚ)+1) + 4*(-α)^(k+1)*α*β^3*((k:ℚ)+1)^2 + 4*(-α)^(k+1)*α*β^3*((k:ℚ)+1) - 8*(-α)^(k+1)*α*β^3 + 4*(-α)^(k+1)*β^4*((k:ℚ)+1)^2 + 12*(-α)^(k+1)*β^4*((k:ℚ)+1) + 8*(-α)^(k+1)*β^4 + 4*(2*β)^(k+1)*α*β^3*((k:ℚ)+1) + 8*(2*β)^(k+1)*α*β^3 + 8*(2*β)^(k+1)*β^4*((k:ℚ)+1) - 8*(2*β)^(k+1)*β^4)/(2*(α + 2*β)^4)

/-- A coefficient of a closed form. -/
def cf3 (α β : ℚ) (k : ℕ) : ℚ := (2*(-α)^(k+1)*β - 2*(2*β)^(k+1)*β)/(α + 2*β)

/-- A coefficient of a closed form. -/
def cf4 (α β : ℚ) (k : ℕ) : ℚ := (-2*(-α)^(k+1)*α*β^2*((k:ℚ)+1) + 2*(-α)^(k+1)*α*β^2 - 4*(-α)^(k+1)*β^3*((k:ℚ)+1) - 4*(-α)^(k+1)*β^3 - 2*(2*β)^(k+1)*α*β^2*((k:ℚ)+1) - 2*(2*β)^(k+1)*α*β^2 - 4*(2*β)^(k+1)*β^3*((k:ℚ)+1) + 4*(2*β)^(k+1)*β^3)/((α + 2*β)^3)

/-- A coefficient of a closed form. -/
def cf5 (α β : ℚ) (k : ℕ) : ℚ := ((-α)^(k+1)*β - (2*β)^(k+1)*β)/(α + 2*β)

/-- A coefficient of a closed form. -/
def cf6 (α β : ℚ) (k : ℕ) : ℚ := (-(-α)^(k+1)*α*β^2*((k:ℚ)+1) + (-α)^(k+1)*α*β^2 - 2*(-α)^(k+1)*β^3*((k:ℚ)+1) - 2*(-α)^(k+1)*β^3 - (2*β)^(k+1)*α*β^2*((k:ℚ)+1) - (2*β)^(k+1)*α*β^2 - 2*(2*β)^(k+1)*β^3*((k:ℚ)+1) + 2*(2*β)^(k+1)*β^3)/((α + 2*β)^3)

/-- A coefficient of a closed form. -/
def cf7 (α β : ℚ) (k : ℕ) : ℚ := ((-α)^(k+1)*α^2*β^3*((k:ℚ)+1)^2 - 3*(-α)^(k+1)*α^2*β^3*((k:ℚ)+1) + 2*(-α)^(k+1)*α^2*β^3 + 4*(-α)^(k+1)*α*β^4*((k:ℚ)+1)^2 - 16*(-α)^(k+1)*α*β^4 + 4*(-α)^(k+1)*β^5*((k:ℚ)+1)^2 + 12*(-α)^(k+1)*β^5*((k:ℚ)+1) + 8*(-α)^(k+1)*β^5 - (2*β)^(k+1)*α^2*β^3*((k:ℚ)+1)^2 - 3*(2*β)^(k+1)*α^2*β^3*((k:ℚ)+1) - 2*(2*β)^(k+1)*α^2*β^3 - 4*(2*β)^(k+1)*α*β^4*((k:ℚ)+1)^2 + 16*(2*β)^(k+1)*α*β^4 - 4*(2*β)^(k+1)*β^5*((k:ℚ)+1)^2 + 12*(2*β)^(k+1)*β^5*((k:ℚ)+1) - 8*(2*β)^(k+1)*β^5)/((α + 2*β)^5)

/-- A coefficient of a closed form. -/
def cf8 (α β : ℚ) (k : ℕ) : ℚ := (2*β)^(k+1)

/-- A coefficient of a closed form. -/
def cf9 (α β : ℚ) (k : ℕ) : ℚ := (2*(-α)^(k+1)*β^2 + (2*β)^(k+1)*α*β*((k:ℚ)+1) + 2*(2*β)^(k+1)*β^2*((k:ℚ)+1) - 2*(2*β)^(k+1)*β^2)/((α + 2*β)^2)

/-- A coefficient of a closed form. -/
def cf10 (α β : ℚ) (k : ℕ) : ℚ := (-4*(-α)^(k+1)*α*β^3*((k:ℚ)+1) + 8*(-α)^(k+1)*α*β^3 - 8*(-α)^(k+1)*β^4*((k:ℚ)+1) - 8*(-α)^(k+1)*β^4 + (2*β)^(k+1)*α^2*β^2*((k:ℚ)+1)^2 + (2*β)^(k+1)*α^2*β^2*((k:ℚ)+1) + 4*(2*β)^(k+1)*α*β^3*((k:ℚ)+1)^2 - 4*(2*β)^(k+1)*α*β^3*((k:ℚ)+1) - 8*(2*β)^(k+1)*α*β^3 + 4*(2*β)^(k+1)*β^4*((k:ℚ)+1)^2 - 12*(2*β)^(k+1)*β^4*((k:ℚ)+1) + 8*(2*β)^(k+1)*β^4)/((α + 2*β)^4)

/-- A coefficient of a closed form. -/
def cf11 (α β : ℚ) (k : ℕ) : ℚ := (-(-α)^(k+1)*β + (2*β)^(k+1)*β)/(α + 2*β)

/-- A coefficient of a closed form. -/
def cf12 (α β : ℚ) (k : ℕ) : ℚ := ((-α)^(k+1)*α*β^2*((k:ℚ)+1) - (-α)^(k+1)*α*β^2 + 2*(-α)^(k+1)*β^3*((k:ℚ)+1) + 2*(-α)^(k+1)*β^3 + (2*β)^(k+1)*α*β^2*((k:ℚ)+1) + (2*β)^(k+1)*α*β^2 + 2*(2*β)^(k+1)*β^3*((k:ℚ)+1) - 2*(2*β)^(k+1)*β^3)/((α + 2*β)^3)

/-- A coefficient of a closed form. -/
def cf13 (α β : ℚ) (k : ℕ) : ℚ := -(2*β)^(k+1)

/-- A coefficient of a closed form. -/
def cf14 (α β : ℚ) (k : ℕ) : ℚ := (-2*(-α)^(k+1)*β^2 - (2*β)^(k+1)*α*β*((k:ℚ)+1) - 2*(2*β)^(k+1)*β^2*((k:ℚ)+1) + 2*(2*β)^(k+1)*β^2)/((α + 2*β)^2)

/-- A coefficient of a closed form. -/
def cf15 (α β : ℚ) (k : ℕ) : ℚ := -(-α)^(k+1)*((k:ℚ)+1) + (-α)^(k+1)

/-- A coefficient of a closed form. -/
def cf16 (α β : ℚ) (k : ℕ) : ℚ := -(-α)^(k+1)

/-- Closed form of the `(k+1)`-th power of `MU`. -/
def cMU (α β : ℚ) (k : ℕ) : Matrix (Fin 3) (Fin 3) LA :=
  !![mkA (cf0 α β k) (cf1 α β k) 0 (cf2 α β k), mkA 0 (cf1 α β k) 0 (cf2 α β k), mkA 0 (cf3 α β k) 0 (cf4 α β k);
    mkA 0 0 (cf1 α β k) (cf2 α β k), mkA (cf0 α β k) 0 (cf1 α β k) (cf2 α β k), mkA 0 0 (cf3 α β k) (cf4 α β k);
    mkA (cf5 α β k) (cf6 α β k) (cf6 α β k) (cf7 α β k), mkA (cf5 α β k) (cf6 α β k) (cf6 α β k) (cf7 α β k), mkA (cf8 α β k) (cf9 α β k) (cf9 α β k) (cf10 α β k)]

/-- Closed form of the `(k+1)`-th power of `MUs`. -/
def cMUs (α β : ℚ) (k : ℕ) : Matrix (Fin 3) (Fin 3) LA :=
  !![mkA (cf0 α β k) (cf1 α β k) 0 0, mkA 0 0 0 0, mkA 0 (cf3 α β k) 0 0;
    mkA 0 0 (cf11 α β k) (cf12 α β k), mkA 0 0 0 0, mkA 0 0 (cf13 α β k) (cf14 α β k);
    mkA (cf5 α β k) (cf6 α β k) 0 0, mkA 0 0 0 0, mkA (cf8 α β k) (cf9 α β k) 0 0]

/-- Closed form of the `(k+1)`-th power of `MUt`. -/
def cMUt (α β : ℚ) (k : ℕ) : Matrix (Fin 3) (Fin 3) LA :=
  !![mkA 0 0 0 0, mkA 0 (cf11 α β k) 0 (cf12 α β k), mkA 0 (cf13 α β k) 0 (cf14 α β k);
    mkA 0 0 0 0, mkA (cf0 α β k) 0 (cf1 α β k) 0, mkA 0 0 (cf3 α β k) 0;
    mkA 0 0 0 0, mkA (cf5 α β k) 0 (cf6 α β k) 0, mkA (cf8 α β k) 0 (cf9 α β k) 0]

/-- Closed form of the `(k+1)`-th power of `MUB`. -/
def cMUB (α β : ℚ) (k : ℕ) : Matrix (Fin 3) (Fin 3) LA :=
  !![mkA 0 0 0 0, mkA 0 0 0 0, mkA 0 (cf13 α β k) 0 0;
    mkA 0 0 0 0, mkA 0 0 0 0, mkA 0 0 (cf13 α β k) 0;
    mkA 0 0 0 0, mkA 0 0 0 0, mkA (cf8 α β k) 0 0 0]

/-- Closed form of the `(k+1)`-th power of `MrI`. -/
def cMrI (α β : ℚ) (k : ℕ) : Matrix (Fin 2) (Fin 2) LA :=
  !![mkA (cf0 α β k) 0 0 0, mkA 0 0 0 0;
    mkA 0 0 0 (cf0 α β k), mkA 0 0 0 0]

/-- Unfolding the closed-form coefficients. -/
macro "cf_unfold" : tactic => `(tactic| simp only [cf0, cf1, cf2, cf3, cf4, cf5, cf6, cf7, cf8, cf9, cf10, cf11,
  cf12, cf13, cf14, cf15, cf16])

set_option hygiene false in
/-- Proof of a closed form of a power, entry by entry. -/
macro "pow_closed" M:ident C:ident : tactic => `(tactic| (
  have hd' : β * 2 + α ≠ 0 := by rwa [add_comm, mul_comm] at hd
  have hd'' : α + β * 2 ≠ 0 := by rwa [mul_comm] at hd
  induction k with
  | zero =>
    rw [zero_add, pow_one]
    refine Matrix.ext fun i j => ?_
    fin_cases i <;> fin_cases j <;> simp [$M:ident, $C:ident] <;> rw [mkA_inj] <;> refine ⟨?_, ?_, ?_, ?_⟩ <;>
      cf_unfold <;> push_cast <;>
      first | ring1 | (rw [eq_div_iff hd]; ring1) | (rw [eq_div_iff (pow_ne_zero _ hd)]; ring1) |
        (field_simp; ring1)
  | succ k ih =>
    rw [pow_succ, ih]
    refine Matrix.ext fun i j => ?_
    fin_cases i <;> fin_cases j <;>
      simp [$M:ident, $C:ident, Matrix.mul_apply, Fin.sum_univ_three, Fin.sum_univ_two] <;> rw [mkA_inj] <;>
      refine ⟨?_, ?_, ?_, ?_⟩ <;> cf_unfold <;> push_cast <;> first | ring1 | (field_simp; ring1)))

theorem pow_MU {α β : ℚ} (hd : α + 2 * β ≠ 0) (k : ℕ) : MU α β ^ (k + 1) = cMU α β k := by
  pow_closed MU cMU

theorem pow_MUs {α β : ℚ} (hd : α + 2 * β ≠ 0) (k : ℕ) : MUs α β ^ (k + 1) = cMUs α β k := by
  pow_closed MUs cMUs

theorem pow_MUt {α β : ℚ} (hd : α + 2 * β ≠ 0) (k : ℕ) : MUt α β ^ (k + 1) = cMUt α β k := by
  pow_closed MUt cMUt

theorem pow_MUB {α β : ℚ} (hd : α + 2 * β ≠ 0) (k : ℕ) : MUB α β ^ (k + 1) = cMUB α β k := by
  pow_closed MUB cMUB

/-- Closed form of the `(k+2)`-th power of `Mr`. -/
def cMr2 (α : ℚ) (k : ℕ) : Matrix (Fin 2) (Fin 2) LA :=
  !![mkA ((-α) ^ (k + 2)) 0 0 (-((k : ℚ) + 1) * (-α) ^ (k + 2)), mkA (-(-α) ^ (k + 2)) 0 0 ((k : ℚ) * (-α) ^ (k + 2));
    mkA 0 0 0 ((-α) ^ (k + 2)), mkA 0 0 0 (-(-α) ^ (k + 2))]

theorem pow_Mr (α : ℚ) (k : ℕ) : Mr α ^ (k + 2) = cMr2 α k := by
  induction k with
  | zero =>
    rw [zero_add, pow_two]
    refine Matrix.ext fun i j => ?_
    fin_cases i <;> fin_cases j <;> simp [Mr, cMr2, Matrix.mul_apply, Fin.sum_univ_two] <;> rw [mkA_inj] <;>
      refine ⟨?_, ?_, ?_, ?_⟩ <;> ring
  | succ k ih =>
    rw [pow_succ, ih]
    refine Matrix.ext fun i j => ?_
    fin_cases i <;> fin_cases j <;> simp [Mr, cMr2, Matrix.mul_apply, Fin.sum_univ_two] <;> rw [mkA_inj] <;>
      refine ⟨?_, ?_, ?_, ?_⟩ <;> push_cast <;> ring

theorem pow_MrI {α β : ℚ} (hd : α + 2 * β ≠ 0) (k : ℕ) : MrI α ^ (k + 1) = cMrI α β k := by
  pow_closed MrI cMrI

/-- The `s t` coefficient of the weight of a cycle of length `l`. -/
def wST (α β : ℚ) (l : ℕ) : ℚ :=
  (-(-α)^l*α^3*l - 6*(-α)^l*α^2*β*l - (-α)^l*α*β^2*l^2 - 11*(-α)^l*α*β^2*l - 2*(-α)^l*β^3*l^2
    - 10*(-α)^l*β^3*l - (2*β)^l*α*β^2*l^2 - (2*β)^l*α*β^2*l - 2*(2*β)^l*β^3*l^2 + 2*(2*β)^l*β^3*l)
    / (α + 2*β)^3

/-- The weight of a cycle of `θ` of length `l ≥ 1` without fixed points of `θ`:
`3(-α)^l - (2β)^l + (s + t) l β ((2β)^l - (-α)^l)/(α + 2β) + s t wST`. -/
def cycW (α β : ℚ) (l : ℕ) : LA :=
  mkA (3 * (-α) ^ l - (2 * β) ^ l) (β * l * ((2 * β) ^ l - (-α) ^ l) / (α + 2 * β))
    (β * l * ((2 * β) ^ l - (-α) ^ l) / (α + 2 * β)) (wST α β l)

/-- **The weight of a cycle**, as a combination of traces of powers of the transfer matrices. -/
theorem trace_combination_eq {α β : ℚ} (hd : α + 2 * β ≠ 0) (k : ℕ) :
    -(MU α β ^ (k + 2)).trace + (2 : ℚ) • (MUs α β ^ (k + 2)).trace + (2 : ℚ) • (MUt α β ^ (k + 2)).trace -
      (4 : ℚ) • (MUB α β ^ (k + 2)).trace + (Mr α ^ (k + 2)).trace = cycW α β (k + 2) := by
  have hd' : β * 2 + α ≠ 0 := by rwa [add_comm, mul_comm] at hd
  have hd'' : α + β * 2 ≠ 0 := by rwa [mul_comm] at hd
  rw [show k + 2 = (k + 1) + 1 from rfl, pow_MU hd, pow_MUs hd, pow_MUt hd, pow_MUB hd,
    show k + 1 + 1 = k + 2 from rfl, pow_Mr]
  simp [Matrix.trace_fin_three, Matrix.trace_fin_two, cMU, cMUs, cMUt, cMUB, cMr2, cycW]
  rw [mkA_inj]
  refine ⟨?_, ?_, ?_, ?_⟩ <;> simp only [wST, cf0, cf1, cf2, cf3, cf4, cf5, cf6, cf7, cf8, cf9, cf10, cf11,
    cf12, cf13, cf14, cf15, cf16] <;> push_cast <;> first | ring1 | (field_simp; ring1)

end ClassificationPowers

end AlonTarsiOrders
