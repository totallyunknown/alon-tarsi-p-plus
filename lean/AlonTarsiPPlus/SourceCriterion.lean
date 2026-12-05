/-
Copyright (c) 2026 Nils Juenemann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Nils Juenemann
-/
import AlonTarsiPPlus.ScalarCriterion
import AlonTarsiPPlus.Scaling

/-!
# Evaluation from the source (Part I, Section 6), and two remarks on orders

Throughout, `𝓜_r = Z_r R_r` is `radialMoment r : ℤ[λ_1, ..., λ_r] → ℤ` and `e_r = λ_1 ⋯ λ_r` is `eTop r`.

* `factorial_dvd_radialMoment_pow` (**Part I, Lemma 6.1**, divisibility form): for `r ≥ 2` and `g ∈ ℤ[λ]` without
  constant term, `j! (j + d)! l!` divides `𝓜_r(λ^α e_r^{d+j} g^l)`;
* `momentSeriesCoeff`, `momentSeriesCoeff_integral` (**Part I, Lemma 6.1**): the coefficients of
  `H_μ(z) = σ^{max(b-a,0)} Σ_{j,l} σ^j 𝓜_r(λ^α e_r^{d+j} g^l) / (j! (j+d)! l!) z^{M+j+l}` are integers;
* `gPoly`, `gPoly_coeff_zero`: the polynomial `g_m = Σ_{q=1}^{r-2} (-1)^q (m - 2q)! e_q` of Part I, (5.1), has no
  constant term;
* `criterion_from_moments` (**Part I, Theorem 6.3**, the arithmetic): if the moment series `H_F` of some `F` satisfies
  `[z^k] H_F = Z φ_{m,k}` for `k ≤ p + m` (Part I, Lemma 6.2, for `F = C_m^{≤ p+m}` and `Z = Z_r`) and `p ∤ Z`, then
  `D_{p+m}/p^3 ≡ ((m-1)!)^2 / Z · W_{m,p}(F) (mod p)`;
* `exists_prime_add_of_even` (**Part I, Remark 2.7**): every even `n ≥ 4` with `n - 1` not prime is `p + m` with
  `p` prime, `m` odd and `3 ≤ m < p` (Bertrand's postulate);
* `composite_of_offsets` (**Part I, Section 8**, larger offsets): for odd `M` and `t ≥ 1`, `n = t (M + 4)! + M + 3`
  is even and `n - m` is not prime for `m = -1, 1, 3, ..., M`.
-/

namespace AlonTarsiPPlus

open Finset MvPolynomial AlonTarsiOrders
open scoped Nat

/-! ### Part I, Lemma 6.1 -/

section Moment

variable {r : ℕ}

/-- The factorial bound of the proof of Part I, Lemma 6.1: if every exponent `x_i` is at least
`d + j + Σ_η k_η η_i` for nonzero exponent vectors `η ∈ S`, then `(j + d)! j! ∏_η k_η!` divides `∏_i x_i!`
(at least two indices). -/
lemma factorial_dvd_prod_factorial_of_fiber (S : Finset (Fin (r + 2) →₀ ℕ)) (hS : ∀ η ∈ S, η ≠ 0)
    (k : (Fin (r + 2) →₀ ℕ) → ℕ) (j d : ℕ) (x : Fin (r + 2) → ℕ)
    (hx : ∀ i, d + j + ∑ η ∈ S, k η * η i ≤ x i) :
    (j + d)! * j ! * ∏ η ∈ S, (k η)! ∣ ∏ i, (x i)! := by
  classical
  have hpos : ∀ η ∈ S, ∃ i, η i ≠ 0 := fun η hη => by
    by_contra h
    push_neg at h
    exact hS η hη (Finsupp.ext h)
  let pick : (Fin (r + 2) →₀ ℕ) → Fin (r + 2) := fun η => if h : ∃ i, η i ≠ 0 then h.choose else 0
  have hpick : ∀ η ∈ S, η (pick η) ≠ 0 := fun η hη => by
    simp only [pick, dif_pos (hpos η hη)]
    exact (hpos η hη).choose_spec
  let base : Fin (r + 2) → ℕ := fun i => if i = 0 then j + d else if i = 1 then j else 0
  have hbase : ∏ i, (base i)! = (j + d)! * j ! := by
    rw [Fin.prod_univ_succ, Fin.prod_univ_succ]
    have h1 : ∀ i : Fin r, base i.succ.succ = 0 := fun i => by
      simp only [base, ite_eq_right (Fin.succ_ne_zero _)]
      rw [ite_eq_right]
      intro h
      have := congrArg Fin.val h
      simp at this
    simp only [h1, Nat.factorial_zero, prod_const_one, mul_one]
    simp [base]
  have hfib : ∏ η ∈ S, (k η)! = ∏ i, ∏ η ∈ S.filter (fun η => pick η = i), (k η)! :=
    (prod_fiberwise S pick _).symm
  rw [← hbase, hfib, ← prod_mul_distrib]
  refine prod_dvd_prod_of_dvd _ _ fun i _ => ?_
  refine (mul_dvd_mul_left _ (Nat.prod_factorial_dvd_factorial_sum _ _)).trans
    ((Nat.factorial_mul_factorial_dvd_factorial_add _ _).trans (Nat.factorial_dvd_factorial ?_))
  have h1 : ∑ η ∈ S.filter (fun η => pick η = i), k η ≤ ∑ η ∈ S, k η * η i := by
    calc ∑ η ∈ S.filter (fun η => pick η = i), k η ≤ ∑ η ∈ S.filter (fun η => pick η = i), k η * η i :=
          sum_le_sum fun η hη => by
            obtain ⟨hηS, hpi⟩ := mem_filter.1 hη
            have := hpick η hηS
            rw [hpi] at this
            exact Nat.le_mul_of_pos_right _ (Nat.pos_of_ne_zero this)
      _ ≤ ∑ η ∈ S, k η * η i := sum_le_sum_of_subset (filter_subset _ _)
  have h2 : base i ≤ d + j := by simp only [base]; split_ifs <;> omega
  have := hx i
  omega

lemma prod_monomial_eq {ι : Type*} (s : Finset ι) (f : ι → Fin r →₀ ℕ) (c : ι → ℤ) :
    ∏ i ∈ s, monomial (f i) (c i) = monomial (∑ i ∈ s, f i) (∏ i ∈ s, c i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih => rw [prod_insert ha, prod_insert ha, sum_insert ha, ih, monomial_mul]

/-- **Part I, Lemma 6.1**, divisibility form. Let `r ≥ 2` and let `g ∈ ℤ[λ_1, ..., λ_r]` have no constant term.
Then `j! (j + d)! l!` divides `𝓜_r(λ^α e_r^{d+j} g^l)` for all `α`, `d`, `j`, `l`. -/
theorem factorial_dvd_radialMoment_pow (hr : 2 ≤ r) (g : MvPolynomial (Fin r) ℤ) (hg : g.coeff 0 = 0)
    (α : Fin r →₀ ℕ) (d j l : ℕ) :
    ((j ! * (j + d)! * l ! : ℕ) : ℤ) ∣ radialMoment r (monomial α 1 * eTop r ^ (d + j) * g ^ l) := by
  classical
  obtain ⟨r, rfl⟩ := Nat.exists_eq_add_of_le' hr
  set S := g.support
  have hS : ∀ η ∈ S, η ≠ 0 := fun η hη h => by
    rw [h] at hη
    exact (mem_support_iff.1 hη) hg
  have hgs : g = ∑ η ∈ S, monomial η (g.coeff η) := g.as_sum
  rw [hgs, sum_pow_eq_sum_piAntidiag, mul_sum, radialMoment_sum]
  refine dvd_sum fun k hk => ?_
  have hkl : ∑ η ∈ S, k η = l := (mem_piAntidiag.1 hk).1
  have hterm : monomial α 1 * eTop (r + 2) ^ (d + j) *
      ((Nat.multinomial S k : MvPolynomial (Fin (r + 2)) ℤ) * ∏ η ∈ S, monomial η (g.coeff η) ^ k η) =
      monomial (α + (d + j) • ∑ i : Fin (r + 2), Finsupp.single i 1 + ∑ η ∈ S, k η • η)
        ((Nat.multinomial S k : ℤ) * ∏ η ∈ S, g.coeff η ^ k η) := by
    simp only [monomial_pow, prod_monomial_eq, eTop_pow]
    rw [← C_eq_coe_nat, C_mul_monomial, monomial_mul, monomial_mul, one_mul, one_mul]
  rw [hterm, radialMoment_monomial]
  have hmult := Nat.multinomial_spec S k
  rw [hkl] at hmult
  have hdvd : (((j + d)! * j ! * ∏ η ∈ S, (k η)! : ℕ) : ℤ) ∣
      monomialMoment (r + 2) (α + (d + j) • ∑ i : Fin (r + 2), Finsupp.single i 1 + ∑ η ∈ S, k η • η) := by
    unfold monomialMoment
    refine dvd_sum fun ν _ => Dvd.dvd.mul_left ?_ _
    rw [← Nat.cast_prod, Int.natCast_dvd_natCast]
    refine factorial_dvd_prod_factorial_of_fiber S hS k j d _ fun i => ?_
    simp only [Finsupp.add_apply, Finsupp.smul_apply, Finsupp.coe_finset_sum, Finset.sum_apply,
      Finsupp.single_apply, smul_eq_mul]
    simp
    omega
  obtain ⟨e, he⟩ := hdvd
  rw [he, ← hmult]
  push_cast
  exact ⟨(∏ η ∈ S, g.coeff η ^ k η) * e, by ring⟩

end Moment

/-- The polynomial `g_m = Σ_{q=1}^{r-2} (-1)^q (m - 2q)! e_q(λ)` of Part I, (5.1), with `m = 2r - 1`. -/
noncomputable def gPoly (r : ℕ) : MvPolynomial (Fin r) ℤ :=
  ∑ q ∈ Icc 1 (r - 2), C ((-1) ^ q * ((2 * r - 1 - 2 * q)! : ℤ)) * esymm (Fin r) ℤ q

/-- `g_m` has no constant term. -/
theorem gPoly_coeff_zero (r : ℕ) : (gPoly r).coeff 0 = 0 := by
  change constantCoeff (gPoly r) = 0
  rw [gPoly, map_sum]
  refine sum_eq_zero fun q hq => ?_
  rw [map_mul, esymm, map_sum, sum_eq_zero, mul_zero]
  intro t ht
  rw [map_prod]
  obtain ⟨i, hi⟩ := card_pos.1 (by rw [(mem_powersetCard.1 ht).2]; exact (mem_Icc.1 hq).1)
  exact prod_eq_zero hi (constantCoeff_X ℤ i)

/-- The coefficient of `z^k` in the moment series
`H_μ(z) = σ^{max(b-a,0)} Σ_{j,l ≥ 0} σ^j 𝓜_r(λ^α e_r^{d+j} g^l) / (j! (j+d)! l!) z^{M+j+l}`
of the monomial `μ = t^a u^b T^{|a-b|} λ^α` (Part I, Section 6), with `d = |a - b|`, `M = max(a, b)`. -/
noncomputable def momentSeriesCoeff (r : ℕ) (g : MvPolynomial (Fin r) ℤ) (σ : ℤ) (a b : ℕ) (α : Fin r →₀ ℕ)
    (k : ℕ) : ℚ :=
  (σ : ℚ) ^ (b - a) * ∑ j ∈ range (k + 1), ∑ l ∈ range (k + 1),
    if max a b + j + l = k then
      (σ : ℚ) ^ j * (radialMoment r (monomial α 1 * eTop r ^ ((a - b) + (b - a) + j) * g ^ l) : ℚ) /
        ((j ! * (j + ((a - b) + (b - a)))! * l ! : ℕ) : ℚ)
    else 0

/-- **Part I, Lemma 6.1.** For `r ≥ 2` and `g ∈ ℤ[λ]` without constant term (such as `g_m`, `gPoly_coeff_zero`),
every coefficient of the moment series `H_μ` of a monomial `μ = t^a u^b T^{|a-b|} λ^α` is an integer:
`H_μ ∈ ℤ[[z]]`. -/
theorem momentSeriesCoeff_integral {r : ℕ} (hr : 2 ≤ r) (g : MvPolynomial (Fin r) ℤ) (hg : g.coeff 0 = 0)
    (σ : ℤ) (a b : ℕ) (α : Fin r →₀ ℕ) (k : ℕ) : ∃ n : ℤ, momentSeriesCoeff r g σ a b α k = n := by
  refine ⟨σ ^ (b - a) * ∑ j ∈ range (k + 1), ∑ l ∈ range (k + 1), if max a b + j + l = k then
      σ ^ j * (radialMoment r (monomial α 1 * eTop r ^ ((a - b) + (b - a) + j) * g ^ l) /
        ((j ! * (j + ((a - b) + (b - a)))! * l ! : ℕ) : ℤ))
    else 0, ?_⟩
  unfold momentSeriesCoeff
  rw [Int.cast_mul, Int.cast_pow, Int.cast_sum]
  congr 1
  refine sum_congr rfl fun j _ => ?_
  rw [Int.cast_sum]
  refine sum_congr rfl fun l _ => ?_
  split_ifs
  · obtain ⟨e, he⟩ := factorial_dvd_radialMoment_pow hr g hg α ((a - b) + (b - a)) j l
    have hne : ((j ! * (j + ((a - b) + (b - a)))! * l ! : ℕ) : ℤ) ≠ 0 := by positivity
    rw [he, Int.mul_ediv_cancel_left _ hne]
    have hne' : ((j ! * (j + ((a - b) + (b - a)))! * l ! : ℕ) : ℚ) ≠ 0 := by positivity
    push_cast
    field_simp
  · simp

/-! ### Part I, Theorem 6.3: the arithmetic -/

/-- The functional `W_{m,p}(F) = Σ_{j<p} (-1)^j j! c^{p-1-j} [z^{m+1+j}] H_F - (c^m/m) [z^0] H_F` (`c = m!`) of
Part I, Theorem 6.3, applied to the coefficient sequence `h k = [z^k] H_F`. -/
def wFunctional (p m : ℕ) (h : ℕ → ℤ) : ℤ :=
  ∑ j ∈ range p, (-1) ^ j * (j ! : ℤ) * (m ! : ℤ) ^ (p - 1 - j) * h (m + 1 + j) - ((m ! ^ m / m : ℕ) : ℤ) * h 0

/-- **Part I, Theorem 6.3**, the arithmetic. Let `m ≥ 3` be odd and `p > m` prime. If the moment series of some `F`
has the coefficients `[z^k] H_F = Z φ_{m,k}` for `k ≤ p + m` with `p ∤ Z` (Part I, Lemma 6.2, gives this for
`F = C_m^{≤ p+m}` and `Z = Z_r`), then `D_{p+m}/p^3 ≡ ((m-1)!)^2 / Z · W_{m,p}(F) (mod p)`. -/
theorem criterion_from_moments {p m : ℕ} [hp : Fact p.Prime] (hodd : Odd m) (hm : 3 ≤ m) (hmp : m < p)
    (O : BlockOrder (m - 1 + 2)) (Z : ℤ) (hZ : (Z : ZMod p) ≠ 0) (h : ℕ → ℤ)
    (hh : ∀ k ≤ p + m, h k = Z * phiCoeff O k) :
    ((DeterminantFormula.signedLatinCount (p + m) / (p : ℤ) ^ 3 : ℤ) : ZMod p) =
      ((m - 1)! : ZMod p) ^ 2 / Z * (wFunctional p m h : ZMod p) := by
  obtain ⟨-, hD⟩ := scalar_criterion hodd hm hmp O
  rw [hD]
  have hk : Even (m - 1) := Nat.Odd.sub_odd hodd odd_one
  have h0 : phiCoeff O 0 = 1 := by
    have := phiCoeff_small O hk (by omega) 0 (Nat.zero_le _)
    simpa using this
  have hm0 : (m : ZMod p) ≠ 0 := by
    rw [Ne, ZMod.natCast_eq_zero_iff]; exact fun h => absurd (Nat.le_of_dvd (by omega) h) (by omega)
  have hc0 : (m ! : ZMod p) ≠ 0 := by
    rw [Ne, ZMod.natCast_eq_zero_iff, hp.out.dvd_factorial]; omega
  have hferm : (m ! : ZMod p) ^ (p - 1) = 1 := ZMod.pow_card_sub_one_eq_one hc0
  have hinv : ∀ j ∈ range p, (m ! : ZMod p) ^ (p - 1 - j) = ((m ! : ZMod p)⁻¹) ^ j := by
    intro j hj
    have hj' := mem_range.1 hj
    rw [inv_pow]
    apply eq_inv_of_mul_eq_one_left
    rw [← pow_add, show p - 1 - j + j = p - 1 by omega, hferm]
  have hdiv : m ∣ m ! ^ m := (Nat.dvd_factorial (by omega) le_rfl).trans (dvd_pow_self _ (by omega))
  have hcm : ((m ! ^ m / m : ℕ) : ZMod p) = (m ! : ZMod p) ^ m / m := by
    rw [Nat.cast_div hdiv hm0]; push_cast; rfl
  unfold wFunctional
  rw [Int.cast_sub, Int.cast_mul (((m ! ^ m / m : ℕ) : ℤ)), Int.cast_natCast, hcm]
  push_cast
  rw [hh 0 (Nat.zero_le _), h0]
  have hsum : ∑ x ∈ range p, (-1) ^ x * (x ! : ZMod p) * (m ! : ZMod p) ^ (p - 1 - x) *
      ((h (m + 1 + x) : ℤ) : ZMod p) =
      (Z : ZMod p) * ∑ j ∈ range p, (-1) ^ j * (j ! : ZMod p) * ((m ! : ZMod p)⁻¹) ^ j *
        ((phiCoeff O (m + 1 + j) : ℤ) : ZMod p) := by
    rw [mul_sum]
    refine sum_congr rfl fun j hj => ?_
    rw [hh (m + 1 + j) (by have := mem_range.1 hj; omega), hinv j hj]
    push_cast
    ring
  rw [hsum]
  generalize (∑ j ∈ range p, (-1) ^ j * (j ! : ZMod p) * ((m ! : ZMod p)⁻¹) ^ j *
    ((phiCoeff O (m + 1 + j) : ℤ) : ZMod p)) = S
  have hZ' : ((Z : ℤ) : ZMod p) ≠ 0 := hZ
  field_simp
  ring

/-! ### Part I, Remark 2.7, and the larger offsets of Section 8 -/

/-- **Part I, Remark 2.7.** Every even `n ≥ 4` such that `n - 1` is not prime has the form `n = p + m` with `p`
prime, `m` odd and `3 ≤ m < p` (by Bertrand's postulate). -/
theorem exists_prime_add_of_even {n : ℕ} (hn : Even n) (h4 : 4 ≤ n) (hc : ¬ (n - 1).Prime) :
    ∃ p m, p.Prime ∧ Odd m ∧ 3 ≤ m ∧ m < p ∧ n = p + m := by
  obtain ⟨k, rfl⟩ := hn
  obtain ⟨p, hp, hkp, hp2⟩ := Nat.exists_prime_lt_and_le_two_mul k (by omega)
  have hpne : p ≠ k + k := by
    intro h
    rcases hp.eq_one_or_self_of_dvd 2 (h ▸ ⟨k, by ring⟩) with h2 | h2 <;> omega
  have hpodd : Odd p := hp.odd_of_ne_two (by omega)
  have hlt : p < k + k := by omega
  have hmodd : Odd (k + k - p) := Nat.Even.sub_odd hlt.le ⟨k, rfl⟩ hpodd
  have hm1 : k + k - p ≠ 1 := by
    intro h
    exact hc (by rw [show k + k - 1 = p by omega]; exact hp)
  obtain ⟨i, hi⟩ := hmodd
  refine ⟨p, k + k - p, hp, ⟨i, hi⟩, ?_, by omega, by omega⟩
  omega

/-- **Part I, Section 8** (larger offsets). For odd `M` and `t ≥ 1`, `n = t (M + 4)! + M + 3` is even, and
`n - m` is not prime for every `m ∈ {-1, 1, 3, ..., M}` (written `m = 2j - 1`, `2j ≤ M + 1`): `M + 3 - m` lies
between `3` and `M + 4`, divides both summands and is smaller than `n - m`. -/
theorem composite_of_offsets {M t : ℕ} (hM : Odd M) (ht : 1 ≤ t) :
    Even (t * (M + 4)! + M + 3) ∧
      ∀ j, 2 * j ≤ M + 1 → ¬ (t * (M + 4)! + M + 3 + 1 - 2 * j).Prime := by
  constructor
  · have h2 : 2 ∣ (M + 4)! := Nat.dvd_factorial (by norm_num) (by omega)
    obtain ⟨i, hi⟩ := hM
    rw [Nat.even_add, Nat.even_add]
    simp only [Nat.even_mul.2 (Or.inr (even_iff_two_dvd.2 h2)), true_iff]
    rw [hi]
    simp [Nat.even_add_one, parity_simps]
  · intro j hj hprime
    set s := M + 4 - 2 * j with hs
    have hs3 : 3 ≤ s := by obtain ⟨i, hi⟩ := hM; omega
    have hsle : s ≤ M + 4 := by omega
    have hdvd : s ∣ t * (M + 4)! + M + 3 + 1 - 2 * j := by
      rw [show t * (M + 4)! + M + 3 + 1 - 2 * j = t * (M + 4)! + s by omega]
      exact dvd_add (dvd_mul_of_dvd_right (Nat.dvd_factorial (by omega) hsle) _) dvd_rfl
    have hpos : 1 ≤ t * (M + 4)! := Nat.one_le_iff_ne_zero.2 (mul_ne_zero (by omega) (Nat.factorial_ne_zero _))
    rcases hprime.eq_one_or_self_of_dvd s hdvd with h | h <;> omega

end AlonTarsiPPlus
