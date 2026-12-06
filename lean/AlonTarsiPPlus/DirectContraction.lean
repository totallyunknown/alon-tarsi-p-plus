/-
Copyright (c) 2026 Nils Juenemann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Nils Juenemann
-/
import Mathlib
import AlonTarsiPPlus.Compensation

/-!
# Factorial weights modulo `p^3` and the direct contraction (not in the paper)

Both belong to the `p`-adic compensation of `AlonTarsiPPlus.Compensation`, an earlier form of the criterion for
`p + m` that the paper does not use (Theorem 3.13 evaluates the functional `W_p` directly; the factorials in its
coefficients are treated by Lemma A.8, `AlonTarsiPPlus.RadialWeights`).

* `factorialWeight_mul_unitParts`: for `N < 2p`, `j + d ≤ N` and `j + l + v ≤ N`,
  `W_N(j, d, l, v) · u_j u_{j+d} u_l u_v = p^e u_N^2` with `e = 2⌊N/p⌋ - ⌊j/p⌋ - ⌊(j+d)/p⌋ - ⌊l/p⌋ - ⌊v/p⌋`
  (`n! = p^{⌊n/p⌋} u_n`, `unitPart`); so `W_N` modulo `p^3` is computed with only units inverted.
* `MomentShape.direct_contraction` (abstract form): for a basis element `μ` with
  `m < M(μ) ≤ p + m` and `d(μ) ≤ s(μ) + 2(r - 2)`, `S_m(μ) = 0` and
  `L_{m,p}(μ) = Σ_{j + l + v ≤ N - M, j + d < p} ε_μ(j) c^l (m!)^v W_g(α, s + j, l) Γ_μ(j, l, N - M - j - l - v)
  (m!)^2 / (j! (j+d)! l! v!)` in `ZMod p`, `N = p + m`.
-/

namespace AlonTarsiPPlus

open Finset
open scoped Nat

/-! ### Factorial weights modulo `p^3` -/

section UnitPart

variable {p : ℕ} [hp : Fact p.Prime]

/-- Factorial weights modulo `p^3` (not in the paper). For `N < 2p`, `j + d ≤ N` and `j + l + v ≤ N`,
`W_N(j, d, l, v) · u_j u_{j+d} u_l u_v = p^e u_N^2` with `e = 2⌊N/p⌋ - ⌊j/p⌋ - ⌊(j+d)/p⌋ - ⌊l/p⌋ - ⌊v/p⌋`. -/
theorem factorialWeight_mul_unitParts {N j d l v : ℕ} (hN : N < 2 * p) (h1 : j + d ≤ N) (h2 : j + l + v ≤ N) :
    factorialWeight N j d l v * (unitPart p j * unitPart p (j + d) * unitPart p l * unitPart p v) =
      p ^ (2 * (N / p) - (j / p + (j + d) / p + l / p + v / p)) * unitPart p N ^ 2 := by
  set a := j / p + (j + d) / p + l / p + v / p with ha_def
  have hW := factorialWeight_mul h1 h2
  rw [factorial_eq_pow_mul_unitPart (show j < 2 * p by omega),
    factorial_eq_pow_mul_unitPart (show j + d < 2 * p by omega),
    factorial_eq_pow_mul_unitPart (show l < 2 * p by omega),
    factorial_eq_pow_mul_unitPart (show v < 2 * p by omega), factorial_eq_pow_mul_unitPart hN] at hW
  have key : p ^ a * (factorialWeight N j d l v *
      (unitPart p j * unitPart p (j + d) * unitPart p l * unitPart p v)) =
      p ^ (2 * (N / p)) * unitPart p N ^ 2 := by
    have e1 : p ^ a * (factorialWeight N j d l v *
        (unitPart p j * unitPart p (j + d) * unitPart p l * unitPart p v)) =
        factorialWeight N j d l v * (p ^ (j / p) * unitPart p j * (p ^ ((j + d) / p) * unitPart p (j + d)) *
          (p ^ (l / p) * unitPart p l) * (p ^ (v / p) * unitPart p v)) := by
      rw [ha_def, pow_add, pow_add, pow_add]
      ring
    have e2 : (p ^ (N / p) * unitPart p N) ^ 2 = p ^ (2 * (N / p)) * unitPart p N ^ 2 := by
      rw [mul_pow, ← pow_mul, mul_comm (N / p) 2]
    rw [e1, hW, e2]
  have hcop : Nat.Coprime (p ^ a) (unitPart p N ^ 2) :=
    Nat.Coprime.pow _ _ ((Nat.Prime.coprime_iff_not_dvd hp.out).2 (not_dvd_unitPart hN))
  have hle : a ≤ 2 * (N / p) := by
    have hd : p ^ a ∣ p ^ (2 * (N / p)) * unitPart p N ^ 2 := ⟨_, key.symm⟩
    exact (Nat.pow_dvd_pow_iff_le_right hp.out.one_lt).1 (hcop.dvd_of_dvd_mul_right hd)
  apply Nat.eq_of_mul_eq_mul_left (pow_pos hp.out.pos a)
  rw [key, ← mul_assoc, ← pow_add, Nat.add_sub_cancel' hle]

end UnitPart

/-! ### The direct contraction -/

namespace MomentShape

variable {m : ℕ} {ι : Type*} (S : MomentShape m ι)

theorem momentLin_single (R : Type*) [CommRing R] (N : ℕ) (μ : ι) :
    S.momentLin R N (Finsupp.single μ 1) = (S.moment N μ : R) := by
  rw [momentLin_apply, Finsupp.sum_single_index (by simp), one_mul]

/-- The direct contraction (abstract form; not in the paper). Let `p > m` be prime, `N = p + m`, and `μ` a basis element with
`m < M(μ) ≤ N` and `d(μ) ≤ s(μ) + 2(r - 2)`. Then `S_m(μ) = 0` and, in `ZMod p`,
`L_{m,p}(μ) = Σ_{j + l + v ≤ N - M, j + d < p} ε_μ(j) c^l (m!)^v W_g(α, s + j, l) Γ_μ(j, l, N - M - j - l - v)
(m!)^2 / (j! (j + d)! l! v!)`: no compensation is needed and the contraction is done over `𝔽_p`. -/
theorem direct_contraction {p : ℕ} [hp : Fact p.Prime] (hmp : m < p) (μ : ι) (hM : m < S.M μ)
    (hMN : S.M μ ≤ p + m) (hds : S.d μ ≤ S.s μ + 2 * (S.r - 2)) :
    S.moment m μ = 0 ∧
    S.compensated (Finsupp.single μ (1 : ℤ_[p])) =
      ∑ x ∈ (tripleSet (p + m - S.M μ)).filter (fun x => x.1 + S.d μ < p),
        ((S.sign μ x.1 * S.c ^ x.2.1 * (m ! : ℤ) ^ x.2.2 * S.weight μ (S.s μ + x.1) x.2.1 *
            S.Γ μ x.1 x.2.1 (p + m - S.M μ - x.1 - x.2.1 - x.2.2) : ℤ) : ZMod p) *
          ((m ! : ZMod p) ^ 2 /
            ((x.1 ! : ZMod p) * ((x.1 + S.d μ)! : ZMod p) * (x.2.1 ! : ZMod p) * (x.2.2 ! : ZMod p))) := by
  have hr := S.two_le_r
  have hm := S.m_eq
  have hdM := S.d_le_M μ
  have hp0 : (p : ℤ) ≠ 0 := Nat.cast_ne_zero.2 hp.out.ne_zero
  have hm0 : S.moment m μ = 0 := by
    unfold moment
    simp [show ¬ S.M μ ≤ m by omega]
  refine ⟨hm0, ?_⟩
  -- the prefactor of the term `(j, l, v)` apart from the factorial weight
  set T : ℕ × ℕ × ℕ → ℤ := fun x => S.sign μ x.1 * S.c ^ x.2.1 * (m ! : ℤ) ^ x.2.2 *
    S.weight μ (S.s μ + x.1) x.2.1 * S.Γ μ x.1 x.2.1 (p + m - S.M μ - x.1 - x.2.1 - x.2.2) with hT
  have hterm : ∀ x : ℕ × ℕ × ℕ, S.term (p + m) μ x.1 x.2.1 x.2.2 =
      T x * factorialWeight (p + m) x.1 (S.d μ) x.2.1 x.2.2 := fun x => by
    simp only [term, hT]
    ring
  -- every index is `< p`
  have hsmall : ∀ x ∈ tripleSet (p + m - S.M μ), x.1 < p ∧ x.2.1 < p ∧ x.2.2 < p ∧
      x.1 + S.d μ ≤ p + m ∧ x.1 + x.2.1 + x.2.2 ≤ p + m := fun x hx => by
    rw [mem_tripleSet] at hx
    omega
  -- the terms with `j + d ≥ p` are divisible by `p ^ 3`
  have hbad : (p : ℤ) ^ 3 ∣ ∑ x ∈ (tripleSet (p + m - S.M μ)).filter (fun x => ¬ x.1 + S.d μ < p),
      S.term (p + m) μ x.1 x.2.1 x.2.2 := by
    refine dvd_sum fun x hx => ?_
    rw [mem_filter] at hx
    obtain ⟨hj, hl, hv, h1, h2⟩ := hsmall x hx.1
    have hval := padicValNat_factorialWeight (p := p) (m := m) (N := p + m) (j := x.1) (d := S.d μ) (l := x.2.1)
      (v := x.2.2) hmp rfl h1 h2
    have hW : (p : ℤ) ∣ (factorialWeight (p + m) x.1 (S.d μ) x.2.1 x.2.2 : ℤ) := by
      have := (pow_dvd_factorialWeight_iff (p := p) (k := 1) h1 h2).2 (by split_ifs at hval <;> omega)
      exact_mod_cast (pow_one p ▸ this)
    have hfac : ∀ n, p ≤ n → (p : ℤ) ∣ (n ! : ℤ) := fun n hn =>
      Int.natCast_dvd_natCast.2 (hp.out.dvd_factorial.2 hn)
    have hwt : (p : ℤ) ^ 2 ∣ S.weight μ (S.s μ + x.1) x.2.1 := by
      have h01 : ((S.s μ + x.1 + 2 * (S.r - 2))! : ℤ) * ((S.s μ + x.1 + 2 * (S.r - 1))! : ℤ) ∣
          S.weight μ (S.s μ + x.1) x.2.1 := by
        refine dvd_trans ?_ (S.factorial_dvd_weight μ (S.s μ + x.1) x.2.1)
        have hsub : ({S.r - 2, S.r - 1} : Finset ℕ) ⊆ range S.r := by
          intro i hi
          simp only [mem_insert, mem_singleton] at hi
          rw [mem_range]
          omega
        have := prod_dvd_prod_of_subset _ _ (fun i => (S.s μ + x.1 + 2 * i)!) hsub
        rw [prod_pair (by omega)] at this
        simpa using (Int.natCast_dvd_natCast.2 this)
      exact (sq (p : ℤ) ▸ mul_dvd_mul (hfac _ (by omega)) (hfac _ (by omega))).trans h01
    rw [hterm, hT]
    have : (p : ℤ) ^ 3 = p ^ 2 * p := by ring
    rw [this]
    simp only
    have e : S.sign μ x.1 * S.c ^ x.2.1 * (m ! : ℤ) ^ x.2.2 * S.weight μ (S.s μ + x.1) x.2.1 *
        S.Γ μ x.1 x.2.1 (p + m - S.M μ - x.1 - x.2.1 - x.2.2) * (factorialWeight (p + m) x.1 (S.d μ) x.2.1 x.2.2 : ℤ) =
        (S.weight μ (S.s μ + x.1) x.2.1 * (factorialWeight (p + m) x.1 (S.d μ) x.2.1 x.2.2 : ℤ)) *
          (S.sign μ x.1 * S.c ^ x.2.1 * (m ! : ℤ) ^ x.2.2 * S.Γ μ x.1 x.2.1 (p + m - S.M μ - x.1 - x.2.1 - x.2.2)) := by
      ring
    rw [e]
    exact dvd_mul_of_dvd_left (mul_dvd_mul hwt hW) _
  -- the terms with `j + d < p`: `W_N = p^2 w` with `w ≡ (m!)^2 / (j! (j+d)! l! v!)`
  obtain ⟨F, hF, hFm⟩ := factorial_add_prime_eq hp.out m
  have hgood : ∀ x ∈ (tripleSet (p + m - S.M μ)).filter (fun x => x.1 + S.d μ < p),
      ∃ w : ℤ, (factorialWeight (p + m) x.1 (S.d μ) x.2.1 x.2.2 : ℤ) = p ^ 2 * w ∧
        (w : ZMod p) = (m ! : ZMod p) ^ 2 /
          ((x.1 ! : ZMod p) * ((x.1 + S.d μ)! : ZMod p) * (x.2.1 ! : ZMod p) * (x.2.2 ! : ZMod p)) := by
    intro x hx
    rw [mem_filter] at hx
    obtain ⟨hj, hl, hv, h1, h2⟩ := hsmall x hx.1
    have hval := padicValNat_factorialWeight (p := p) (m := m) (N := p + m) (j := x.1) (d := S.d μ) (l := x.2.1)
      (v := x.2.2) hmp rfl h1 h2
    have hW2 := (pow_dvd_factorialWeight_iff (p := p) (k := 2) h1 h2).2 (by split_ifs at hval <;> omega)
    obtain ⟨w, hw⟩ := hW2
    refine ⟨w, by rw [hw]; push_cast; ring, ?_⟩
    have hmul := congrArg (Nat.cast : ℕ → ℤ) (factorialWeight_mul h1 h2)
    push_cast at hmul
    rw [hw, hF] at hmul
    push_cast at hmul
    -- `w · den = F^2`
    have hden : (w : ℤ) * ((x.1 ! : ℤ) * (x.1 + S.d μ)! * x.2.1 ! * x.2.2 !) = F ^ 2 := by
      apply mul_left_cancel₀ (pow_ne_zero 2 hp0)
      linear_combination hmul
    have hz := congrArg (Int.cast : ℤ → ZMod p) hden
    push_cast at hz
    have hFz : (F : ZMod p) = -(m ! : ZMod p) := by
      have := (ZMod.intCast_eq_intCast_iff _ _ p).2 hFm
      push_cast at this
      exact this
    have hunit : ∀ n, n < p → ((n ! : ℕ) : ZMod p) ≠ 0 := fun n hn => by
      rw [Ne, ZMod.natCast_eq_zero_iff, hp.out.dvd_factorial]
      omega
    rw [eq_div_iff (mul_ne_zero (mul_ne_zero (mul_ne_zero (hunit _ hj) (hunit _ hx.2)) (hunit _ hl))
      (hunit _ hv))]
    push_cast
    rw [hz, hFz]
    ring
  choose! w hw hwz using hgood
  -- assemble: `S_N(μ) = p^2 Y + p^3 E`
  obtain ⟨E, hE⟩ := hbad
  set Y : ℤ := ∑ x ∈ (tripleSet (p + m - S.M μ)).filter (fun x => x.1 + S.d μ < p), T x * w x with hY
  have hmom : S.moment (p + m) μ = p ^ 2 * (Y + p * E) := by
    unfold moment
    simp only [hMN, ↓reduceIte]
    have hg : ∑ x ∈ (tripleSet (p + m - S.M μ)).filter (fun x => x.1 + S.d μ < p), S.term (p + m) μ x.1 x.2.1 x.2.2 =
        (p : ℤ) ^ 2 * Y := by
      rw [hY, mul_sum]
      exact sum_congr rfl fun x hx => by rw [hterm, hw x hx]; ring
    rw [← sum_filter_add_sum_filter_not _ (fun x : ℕ × ℕ × ℕ => x.1 + S.d μ < p), hE, hg]
    ring
  have hnum : S.numerator (Finsupp.single μ (1 : ℤ_[p])) = (p : ℤ_[p]) ^ 2 * ((Y + p * E : ℤ) : ℤ_[p]) := by
    rw [numerator, momentLin_single, momentLin_single, hm0, hmom]
    push_cast
    ring
  rw [compensated, S.compensatedLift_eq hmp hnum, map_intCast]
  push_cast
  rw [ZMod.natCast_self, zero_mul, add_zero, hY]
  push_cast
  refine sum_congr rfl fun x hx => ?_
  rw [hwz x hx, hT]
  push_cast
  ring

end MomentShape

end AlonTarsiPPlus
