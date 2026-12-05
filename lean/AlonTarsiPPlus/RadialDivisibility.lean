/-
Copyright (c) 2026 Nils Juenemann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Nils Juenemann
-/
import Mathlib

/-!
# Radial moments and their divisibility (Section 4, radial divisibility)

Let `r ≥ 1`, `λ = (λ_1, ..., λ_r)`, `Δ_r = ∏_{i<j} (λ_i - λ_j)` (`vandermonde r`) and `Δ_r^4 = Σ_ν v_ν λ^ν`. The moment
functional of Section 4 is `R_r(λ^a) = Z_r^{-1} Σ_ν v_ν ∏_i (a_i + ν_i)!` with `Z_r = Σ_ν v_ν ∏_i ν_i!`, extended
linearly. Here `𝓜_r = Z_r R_r` is `radialMoment r : ℤ[λ] → ℤ`, `Z_r = normalisingConstant r = 𝓜_r(1)` and
`R_r = radialFunctional r` (with values in `ℚ`). `e_r = λ_1 ⋯ λ_r` is `eTop r` (`eTop_eq_esymm`).

* `subset_sum_ge` (proof of radial divisibility (a)): for every exponent `ν` of `Δ_r^4` and every set `S` of indices,
  `Σ_{i ∈ S} ν_i ≥ 2 |S| (|S| - 1)`, because each of the `binom(|S|, 2)` factors `(λ_i - λ_j)^4` with `i, j ∈ S`
  contributes `4` to the degree in the variables of `S`.
* `prod_factorial_dvd_of_subset_sum`: then `∏_{q<r} (k + 2q)!` divides `∏_i (k + ν_i)!` (sorting argument:
  `ν_(q) ≥ 2(q - 1)` for the `q`-th smallest exponent).
* `factorial_dvd_radialMoment` (radial divisibility (a)): `∏_{i=0}^{r-1} (k + 2i)!` divides `𝓜_r(e_r^k f)` for every
  `f ∈ ℤ[λ]`; `prime_pow_dvd_radialMoment`: in particular `p^#{i < r : k + 2i ≥ p}` divides it.
* `prime_dvd_radialMoment` (radial divisibility (b)): if `g ∈ ℤ[λ]` has no constant term and `l ≥ p` (`p` prime), then `p`
  divides `𝓜_r(h g^l)` for every `h`, in particular `𝓜_r(λ^α e_r^k g^l)` (Frobenius: `g^p ≡ g(λ^p) (mod p)`).
-/

namespace AlonTarsiPPlus

open Finset MvPolynomial
open scoped Nat

section Radial

variable (r : ℕ)

/-- The Vandermonde product `Δ_r = ∏_{i<j} (λ_i - λ_j)`. -/
noncomputable def vandermonde : MvPolynomial (Fin r) ℤ := ∏ i : Fin r, ∏ j ∈ Ioi i, (X i - X j)

/-- `e_r = λ_1 ⋯ λ_r`. -/
noncomputable def eTop : MvPolynomial (Fin r) ℤ := ∏ i : Fin r, X i

/-- `e_r` is the `r`-th elementary symmetric polynomial. -/
theorem eTop_eq_esymm : eTop r = esymm (Fin r) ℤ r := by
  rw [eTop, esymm, show powersetCard r (univ : Finset (Fin r)) = {univ} by
    simpa using powersetCard_self (univ : Finset (Fin r)), sum_singleton]

/-- `Σ_ν v_ν ∏_i (a_i + ν_i)!` for `Δ_r^4 = Σ_ν v_ν λ^ν`: the value `Z_r R_r(λ^a)`. -/
noncomputable def monomialMoment (a : Fin r →₀ ℕ) : ℤ :=
  ∑ ν ∈ (vandermonde r ^ 4).support, (vandermonde r ^ 4).coeff ν * ∏ i, ((a i + ν i)! : ℤ)

/-- The moment functional `𝓜_r = Z_r R_r` on `ℤ[λ_1, ..., λ_r]`. -/
noncomputable def radialMoment (f : MvPolynomial (Fin r) ℤ) : ℤ :=
  ∑ a ∈ f.support, f.coeff a * monomialMoment r a

/-- The normalising constant `Z_r = Σ_ν v_ν ∏_i ν_i! = 𝓜_r(1)`. -/
noncomputable def normalisingConstant : ℤ := radialMoment r 1

/-- The moment functional `R_r(f) = 𝓜_r(f) / Z_r`. -/
noncomputable def radialFunctional (f : MvPolynomial (Fin r) ℤ) : ℚ := radialMoment r f / normalisingConstant r

theorem normalisingConstant_eq : normalisingConstant r = monomialMoment r 0 := by
  rw [normalisingConstant, radialMoment, show (1 : MvPolynomial (Fin r) ℤ) = monomial 0 1 from rfl]
  simp

/-! ### Lower bounds for partial degrees -/

variable {r}

/-- Every monomial `λ^ν` of `f` has degree at least `c` in the variables of `S`. -/
def SDegGe (S : Finset (Fin r)) (c : ℕ) (f : MvPolynomial (Fin r) ℤ) : Prop :=
  ∀ ν ∈ f.support, c ≤ ∑ i ∈ S, ν i

theorem sDegGe_one (S : Finset (Fin r)) : SDegGe S 0 1 := fun _ _ => Nat.zero_le _

theorem SDegGe.mul {S : Finset (Fin r)} {c c' : ℕ} {f g : MvPolynomial (Fin r) ℤ} (hf : SDegGe S c f)
    (hg : SDegGe S c' g) : SDegGe S (c + c') (f * g) := by
  classical
  intro ν hν
  obtain ⟨a, ha, b, hb, rfl⟩ := Finset.mem_add.1 (support_mul f g hν)
  simp only [Finsupp.add_apply, sum_add_distrib]
  exact Nat.add_le_add (hf a ha) (hg b hb)

theorem SDegGe.prod {S : Finset (Fin r)} {κ : Type*} (T : Finset κ) (c : κ → ℕ) (f : κ → MvPolynomial (Fin r) ℤ)
    (h : ∀ t ∈ T, SDegGe S (c t) (f t)) : SDegGe S (∑ t ∈ T, c t) (∏ t ∈ T, f t) := by
  classical
  induction T using Finset.induction_on with
  | empty => simpa using sDegGe_one S
  | insert a T ha ih =>
    rw [sum_insert ha, prod_insert ha]
    exact (h a (mem_insert_self a T)).mul (ih fun t ht => h t (mem_insert_of_mem ht))

theorem SDegGe.pow {S : Finset (Fin r)} {c : ℕ} {f : MvPolynomial (Fin r) ℤ} (hf : SDegGe S c f) (n : ℕ) :
    SDegGe S (n * c) (f ^ n) := by
  induction n with
  | zero => simpa using sDegGe_one S
  | succ n ih => rw [pow_succ, add_mul, one_mul]; exact ih.mul hf

theorem sDegGe_X_sub_X (S : Finset (Fin r)) (i j : Fin r) :
    SDegGe S (if i ∈ S ∧ j ∈ S then 1 else 0) (X i - X j : MvPolynomial (Fin r) ℤ) := by
  classical
  intro ν hν
  have h := MvPolynomial.support_sub (Fin r) (X i) (X j) hν
  rw [support_X, support_X, mem_union, mem_singleton, mem_singleton] at h
  rcases h with rfl | rfl <;>
  · simp only [Finsupp.single_apply]
    rw [sum_ite_eq]
    split_ifs <;> simp_all

/-- `2 Σ_{i ∈ S} #{j ∈ S : i < j} = |S| (|S| - 1)`. -/
theorem two_mul_sum_card_filter_lt {α : Type*} [LinearOrder α] (S : Finset α) :
    2 * ∑ i ∈ S, #(S.filter (i < ·)) = #S * (#S - 1) := by
  induction S using Finset.induction_on_max with
  | empty => simp
  | insert a T hlt ih =>
    have haT : a ∉ T := fun h => lt_irrefl a (hlt a h)
    rw [sum_insert haT, card_insert_of_notMem haT]
    have h1 : (insert a T).filter (a < ·) = ∅ := by
      rw [filter_insert]
      simp only [lt_irrefl, ↓reduceIte]
      rw [filter_eq_empty_iff]
      exact fun x hx => not_lt.2 (hlt x hx).le
    have h2 : ∀ i ∈ T, #((insert a T).filter (i < ·)) = #(T.filter (i < ·)) + 1 := by
      intro i hi
      rw [filter_insert]
      simp only [hlt i hi, ↓reduceIte]
      rw [card_insert_of_notMem (fun h => haT (mem_filter.1 h).1)]
    rw [h1, card_empty, zero_add, sum_congr rfl h2, sum_add_distrib, sum_const, smul_eq_mul, mul_one,
      mul_add, ih]
    rcases Nat.eq_zero_or_pos #T with h | h
    · rw [h]
    · obtain ⟨t, ht⟩ := Nat.exists_eq_add_of_lt h
      rw [ht]
      simp only [Nat.add_sub_cancel, zero_add]
      ring

/-- The number of pairs `i < j` inside `S`, written as in the product defining `Δ_r`. -/
theorem sum_pairs_eq (S : Finset (Fin r)) :
    2 * ∑ i : Fin r, ∑ j ∈ Ioi i, (if i ∈ S ∧ j ∈ S then 1 else 0) = #S * (#S - 1) := by
  rw [← two_mul_sum_card_filter_lt S]
  congr 1
  rw [← sum_filter_add_sum_filter_not univ (· ∈ S)]
  have h0 : ∑ i ∈ univ.filter (· ∉ S), ∑ j ∈ Ioi i, (if i ∈ S ∧ j ∈ S then 1 else 0) = 0 :=
    sum_eq_zero fun i hi => sum_eq_zero fun j _ => by simp [(mem_filter.1 hi).2]
  rw [h0, add_zero, filter_mem_eq_inter, univ_inter]
  refine sum_congr rfl fun i hi => ?_
  rw [← card_filter, card_eq_of_equiv]
  exact Equiv.subtypeEquivRight (fun j => by simp [mem_Ioi, hi, and_comm])

/-- For every exponent `ν` of `Δ_r^4` and every `S`, `Σ_{i ∈ S} ν_i ≥ 2 |S| (|S| - 1)`. -/
theorem subset_sum_ge {ν : Fin r →₀ ℕ} (hν : ν ∈ (vandermonde r ^ 4).support) (S : Finset (Fin r)) :
    2 * (#S * (#S - 1)) ≤ ∑ i ∈ S, ν i := by
  have hΔ : SDegGe S (∑ i : Fin r, ∑ j ∈ Ioi i, (if i ∈ S ∧ j ∈ S then 1 else 0)) (vandermonde r) :=
    SDegGe.prod _ _ _ fun i _ => SDegGe.prod _ _ _ fun j _ => sDegGe_X_sub_X S i j
  have h := hΔ.pow 4 ν hν
  have hc := sum_pairs_eq S
  calc 2 * (#S * (#S - 1)) = 4 * ∑ i : Fin r, ∑ j ∈ Ioi i, (if i ∈ S ∧ j ∈ S then 1 else 0) := by
        rw [← hc]; ring
    _ ≤ _ := h

/-- **The sorting argument.** If `Σ_{i ∈ S} ν_i ≥ 2 |S| (|S| - 1)` for all `S`, then for every `T`,
`∏_{q < |T|} (k + 2q)!` divides `∏_{i ∈ T} (k + ν_i)!`. -/
theorem prod_factorial_dvd_of_subset_sum (ν : Fin r → ℕ) (k : ℕ)
    (hν : ∀ S : Finset (Fin r), 2 * (#S * (#S - 1)) ≤ ∑ i ∈ S, ν i) :
    ∀ n (T : Finset (Fin r)), #T = n → ∏ q ∈ range n, (k + 2 * q)! ∣ ∏ i ∈ T, (k + ν i)! := by
  intro n
  induction n with
  | zero => intro T hT; rw [card_eq_zero.1 hT]; simp
  | succ n ih =>
    intro T hT
    have hne : T.Nonempty := card_pos.1 (by omega)
    obtain ⟨i0, hi0, hmax⟩ := exists_max_image T ν hne
    -- the largest exponent is at least the average, hence at least `2n`
    have hsum : ∑ i ∈ T, ν i ≤ #T * ν i0 := by
      simpa using sum_le_card_nsmul T ν (ν i0) hmax
    have h := (hν T).trans hsum
    rw [hT, Nat.add_sub_cancel] at h
    have hbig : 2 * n ≤ ν i0 := by
      have : (n + 1) * (2 * n) ≤ (n + 1) * ν i0 := by nlinarith
      exact Nat.le_of_mul_le_mul_left this (Nat.succ_pos n)
    rw [prod_range_succ, ← mul_prod_erase T _ hi0, mul_comm (∏ q ∈ range n, (k + 2 * q)!)]
    exact mul_dvd_mul (Nat.factorial_dvd_factorial (by omega))
      (ih _ (by rw [card_erase_of_mem hi0, hT, Nat.add_sub_cancel]))

/-- `e_r^k` is the monomial `λ_1^k ⋯ λ_r^k`. -/
theorem eTop_pow (k : ℕ) : eTop r ^ k = monomial (k • ∑ i : Fin r, Finsupp.single i 1) 1 := by
  rw [eTop, show (∏ i : Fin r, (X i : MvPolynomial (Fin r) ℤ)) = monomial (∑ i : Fin r, Finsupp.single i 1) 1 from
    (monomial_sum_one univ fun i => Finsupp.single i 1).symm, monomial_pow, one_pow]

/-- Every monomial of `e_r^k f` has all exponents `≥ k`. -/
theorem le_of_mem_support_eTop_pow_mul {k : ℕ} {f : MvPolynomial (Fin r) ℤ} {a : Fin r →₀ ℕ}
    (ha : a ∈ (eTop r ^ k * f).support) (i : Fin r) : k ≤ a i := by
  rw [eTop_pow, mem_support_iff, coeff_monomial_mul'] at ha
  split_ifs at ha with h
  · have := h i
    simpa [Finsupp.smul_apply, Finsupp.finsetSum_apply, Finsupp.single_apply] using this
  · exact absurd rfl ha

/-- Radial divisibility (a) (not stated in the paper). For every `k ≥ 0` and every `f ∈ ℤ[λ]`, `∏_{i=0}^{r-1} (k + 2i)!` divides `𝓜_r(e_r^k f)`. -/
theorem factorial_dvd_radialMoment (k : ℕ) (f : MvPolynomial (Fin r) ℤ) :
    ((∏ i ∈ range r, (k + 2 * i)! : ℕ) : ℤ) ∣ radialMoment r (eTop r ^ k * f) := by
  refine dvd_sum fun a ha => dvd_mul_of_dvd_right (dvd_sum fun ν hν => dvd_mul_of_dvd_right ?_ _) _
  have h1 := prod_factorial_dvd_of_subset_sum ν k (subset_sum_ge hν) r univ (by simp)
  have h2 : ∏ i : Fin r, (k + ν i)! ∣ ∏ i : Fin r, (a i + ν i)! :=
    prod_dvd_prod_of_dvd _ _ fun i _ =>
      Nat.factorial_dvd_factorial (Nat.add_le_add_right (le_of_mem_support_eTop_pow_mul ha i) _)
  have := Int.natCast_dvd_natCast.2 (h1.trans h2)
  exact_mod_cast this

/-- Radial divisibility (a), valuation form: `p ^ #{i < r : k + 2i ≥ p}` divides `𝓜_r(e_r^k f)`. -/
theorem prime_pow_dvd_radialMoment (p k : ℕ) (hp : p.Prime) (f : MvPolynomial (Fin r) ℤ) :
    (p : ℤ) ^ #((range r).filter fun i => p ≤ k + 2 * i) ∣ radialMoment r (eTop r ^ k * f) := by
  refine dvd_trans ?_ (factorial_dvd_radialMoment k f)
  rw [← prod_const]
  push_cast
  refine dvd_trans (prod_dvd_prod_of_dvd _ _ fun i hi => ?_) (prod_dvd_prod_of_subset _ _ _ (filter_subset _ _))
  exact Int.natCast_dvd_natCast.2 (hp.dvd_factorial.2 (mem_filter.1 hi).2)

/-- `p` divides `Z_r R_r(λ^a)` if some exponent of `a` is at least `p`. -/
theorem prime_dvd_monomialMoment {p : ℕ} (hp : p.Prime) {a : Fin r →₀ ℕ} {i : Fin r} (hi : p ≤ a i) :
    (p : ℤ) ∣ monomialMoment r a :=
  dvd_sum fun ν _ => dvd_mul_of_dvd_right (dvd_trans (Int.natCast_dvd_natCast.2
    (hp.dvd_factorial.2 (by omega : p ≤ a i + ν i))) (dvd_prod_of_mem (fun j => ((a j + ν j)! : ℤ)) (mem_univ i))) _

/-- Radial divisibility (b) (not stated in the paper). Let `p` be prime and `g ∈ ℤ[λ]` without constant term. If `l ≥ p`, then `p` divides
`𝓜_r(h g^l)` for every `h ∈ ℤ[λ]`. -/
theorem prime_dvd_radialMoment {p : ℕ} [hp : Fact p.Prime] (h g : MvPolynomial (Fin r) ℤ) (hg : g.coeff 0 = 0)
    {l : ℕ} (hl : p ≤ l) : (p : ℤ) ∣ radialMoment r (h * g ^ l) := by
  classical
  set G := h * g ^ (l - p) * expand p g with hG
  -- the coefficients of `h g^l` and `G` agree modulo `p` (Frobenius)
  have hmap : map (Int.castRingHom (ZMod p)) (h * g ^ l) = map (Int.castRingHom (ZMod p)) G := by
    rw [hG, map_mul, map_mul, map_mul, map_expand, expand_zmod, map_pow, map_pow, mul_assoc, ← pow_add,
      Nat.sub_add_cancel hl]
  have hcoeff : ∀ a, (((h * g ^ l).coeff a : ℤ) : ZMod p) = ((G.coeff a : ℤ) : ZMod p) := by
    intro a
    have := congrArg (fun q => q.coeff a) hmap
    rwa [coeff_map, coeff_map] at this
  -- every monomial of `G` has an exponent `≥ p`
  have hsupp : ∀ a ∈ G.support, ∃ i, p ≤ a i := by
    intro a ha
    obtain ⟨b, -, c, hc, rfl⟩ := Finset.mem_add.1 (support_mul _ _ ha)
    obtain ⟨e, he, rfl⟩ := Finset.mem_image.1 (support_expand_subset g hc)
    have he0 : e ≠ 0 := by
      rintro rfl
      exact (mem_support_iff.1 he) hg
    obtain ⟨i, hi⟩ := Finsupp.ne_iff.1 he0
    refine ⟨i, ?_⟩
    simp only [Finsupp.add_apply, Finsupp.smul_apply, smul_eq_mul, Finsupp.coe_zero, Pi.zero_apply] at hi ⊢
    have : 1 ≤ e i := Nat.one_le_iff_ne_zero.2 hi
    nlinarith
  refine dvd_sum fun a _ => ?_
  by_cases ha : ∃ i, p ≤ a i
  · obtain ⟨i, hi⟩ := ha
    exact dvd_mul_of_dvd_right (prime_dvd_monomialMoment hp.out hi) _
  · have hG0 : G.coeff a = 0 := by
      by_contra h0
      exact ha (hsupp a (mem_support_iff.2 h0))
    have := hcoeff a
    rw [hG0, Int.cast_zero, ZMod.intCast_zmod_eq_zero_iff_dvd] at this
    exact dvd_mul_of_dvd_left this _

/-- Radial divisibility (b), for the monomial weights: `p ∣ 𝓜_r(λ^α e_r^k g^l)` for `l ≥ p`. -/
theorem prime_dvd_radialMoment_monomial {p : ℕ} [Fact p.Prime] (α : Fin r →₀ ℕ) (k : ℕ)
    (g : MvPolynomial (Fin r) ℤ) (hg : g.coeff 0 = 0) {l : ℕ} (hl : p ≤ l) :
    (p : ℤ) ∣ radialMoment r (monomial α 1 * eTop r ^ k * g ^ l) :=
  prime_dvd_radialMoment _ g hg hl

end Radial

end AlonTarsiPPlus
