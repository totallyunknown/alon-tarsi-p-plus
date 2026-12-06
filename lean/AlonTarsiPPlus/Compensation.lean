/-
Copyright (c) 2026 Nils Juenemann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Nils Juenemann
-/
import AlonTarsiOrders.MainTheorems
import AlonTarsiPPlus.FactorialWeight

/-!
# The `p`-adic compensation (not in the paper)

An earlier form of the criterion for `p + m`, which the paper does not use: Theorem 3.13 (and Part I, Theorem 6.3)
evaluate the criterion directly with the functional `W_p` (`AlonTarsiPPlus.CriterionSeven`). The statements here are
correct and kernel-checked, but no statement of the paper refers to them.

**`(S_m)`** is the structure `MomentShape m ι`, a moment sum with abstract radial weights. Here `m = 2r - 1 ≥ 3`,
`ι` indexes a `ℤ`-basis of monomials `μ` of a free module `V`, each carrying integers `d(μ)`, `M(μ) ≥ d(μ)` and an
offset `s(μ)` of the radial weight with `d(μ) ≤ s(μ) + 2(r - 1)`, and for every `N ≥ 0` the map `S_N` on `V` is given
on the basis by `S_N(μ) = 0` if `M > N` and otherwise
`S_N(μ) = Σ_{j + l + v ≤ N - M} ε_μ(j) c^l (m!)^v W_g(α, s + j, l) W_N(j, d, l, v) Γ_μ(j, l, N - M - j - l - v)`
(`MomentShape.moment`), with the factorial weights `W_N` of `AlonTarsiPPlus.FactorialWeight`. The offset `s(μ) = d(μ)`, with no
bound on `d(μ)`, is that of the moment series `H_μ` of Section 3.6 (`MomentShape.ofRadialShift`; the link is not
formalised). The radial weights `W_g(α(μ), k, l)` enter as integers `weight μ k l` with the two
radial divisibility properties (a), (b):

* (a) `∏_{i<r} (k + 2i)!` divides `weight μ k l`;
* (b) for every prime `p ≤ l`, `p` divides `weight μ k l`.

`AlonTarsiPPlus.RadialDivisibility` proves radial divisibility for the radial moments `W_g(α, k, l) = Z_r R_r(λ^α e_r^k g^l)`,
and `AlonTarsiPPlus.RadialCompensation` constructs the instances with these weights. The sign `ε_μ(j) = ±1` and the
integers `Γ_μ(j, l, q)` are arbitrary integers here (only integrality is used).

For a commutative ring `R`, `S_N` is extended `R`-linearly to finitely supported combinations `P : ι →₀ R`
(`MomentShape.momentLin`), i.e. to `V ⊗ R`.

* `MomentShape.moment_add_prime_modEq` and `MomentShape.boundary_compensation` (the congruence): for a prime `p > m`
  and `N = p + m`, `S_N(P) ≡ -m! p S_m(P) (mod p ^ 2)`, for basis elements in `ℤ` and for every `P ∈ V ⊗ R`, `R` any
  commutative ring.
* `MomentShape.compensated` and `MomentShape.compensated_add_smul` (well-definedness): with coefficients in the
  `p`-adic integers `ℤ_[p]` (which contain `ℤ_(p)`), `L_{m,p}(P) = (S_{p+m}(P) + m! p S_m(P)) / p^2 mod p` is well
  defined and depends only on `P` modulo `p`.
* `MomentShape.second_digit` and `MomentShape.second_digit_of_all`: if `S_N(P_m) = Z N! A_{m-1}(N, 1)` for `N = m`
  and `N = p + m`, with `p ∤ Z`, then `A_{m-1}(p + m, 1) / p ≡ -L_{m,p}(P_m) / (m! Z)` and
  `D_{p+m} / p ^ 3 ≡ -L_{m,p}(P_m) / (m^2 Z) (mod p)`, and `L_{m,p}(P_m) ≢ 0` gives `v_p(D_{p+m}) = 3` and the
  Alon-Tarsi conjecture for `p + m`.
* `MomentShape.second_digit_seven`: the case `m = 7`, with the constants `7! = 5040` and `7^2 = 49`.
-/

namespace AlonTarsiPPlus

open Finset AlonTarsiOrders DeterminantFormula
open scoped Nat

/-- The index set `{(j, l, v) : j + l + v ≤ K}` of the sum in `(S_m)`. -/
def tripleSet (K : ℕ) : Finset (ℕ × ℕ × ℕ) :=
  (range (K + 1) ×ˢ range (K + 1) ×ˢ range (K + 1)).filter fun x => x.1 + x.2.1 + x.2.2 ≤ K

theorem mem_tripleSet {K : ℕ} {x : ℕ × ℕ × ℕ} : x ∈ tripleSet K ↔ x.1 + x.2.1 + x.2.2 ≤ K := by
  simp only [tripleSet, mem_filter, mem_product, mem_range]
  omega

/-- **`(S_m)`** (not in the paper): a moment sum with the radial weights abstracted to integers satisfying radial
divisibility; the offsets satisfy `d(μ) ≤ s(μ) + 2(r - 1)`. -/
structure MomentShape (m : ℕ) (ι : Type*) where
  /-- The number of radii, `m = 2r - 1`. -/
  r : ℕ
  two_le_r : 2 ≤ r
  m_eq : m = 2 * r - 1
  /-- The constant `c`. -/
  c : ℤ
  /-- The shift `d(μ)`. -/
  d : ι → ℕ
  /-- The offset `s(μ)` of the radial weight (for instance `d(μ)`). -/
  s : ι → ℕ
  d_le_s : ∀ μ, d μ ≤ s μ + 2 * (r - 1)
  /-- The order `M(μ) ≥ d(μ)`. -/
  M : ι → ℕ
  d_le_M : ∀ μ, d μ ≤ M μ
  /-- The sign `ε_μ(j)`. -/
  sign : ι → ℕ → ℤ
  /-- The radial weight `W_g(α(μ), k, l)`. -/
  weight : ι → ℕ → ℕ → ℤ
  /-- radial divisibility (a): `∏_{i<r} (k + 2i)!` divides `W_g(α, k, l)`. -/
  factorial_dvd_weight : ∀ μ k l, ((∏ i ∈ range r, (k + 2 * i)! : ℕ) : ℤ) ∣ weight μ k l
  /-- radial divisibility (b): a prime `p ≤ l` divides `W_g(α, k, l)`. -/
  prime_dvd_weight : ∀ μ k l (p : ℕ), p.Prime → p ≤ l → (p : ℤ) ∣ weight μ k l
  /-- The integers `Γ_μ(j, l, q)`. -/
  Γ : ι → ℕ → ℕ → ℕ → ℤ

namespace MomentShape

variable {m : ℕ} {ι : Type*} (S : MomentShape m ι)

/-- The term `(j, l, v)` of `S_N(μ)`. -/
def term (N : ℕ) (μ : ι) (j l v : ℕ) : ℤ :=
  S.sign μ j * S.c ^ l * (m ! : ℤ) ^ v * S.weight μ (S.s μ + j) l * factorialWeight N j (S.d μ) l v *
    S.Γ μ j l (N - S.M μ - j - l - v)

/-- `S_N(μ)` for a basis element `μ`: `0` if `M(μ) > N`, otherwise the sum of the terms over `j + l + v ≤ N - M`. -/
def moment (N : ℕ) (μ : ι) : ℤ :=
  if S.M μ ≤ N then ∑ x ∈ tripleSet (N - S.M μ), S.term N μ x.1 x.2.1 x.2.2 else 0

/-- `S_N` extended `R`-linearly to `V ⊗ R = (ι →₀ R)`. -/
noncomputable def momentLin (R : Type*) [CommRing R] (N : ℕ) : (ι →₀ R) →ₗ[R] R :=
  Finsupp.linearCombination R fun μ => (S.moment N μ : R)

theorem momentLin_apply (R : Type*) [CommRing R] (N : ℕ) (P : ι →₀ R) :
    S.momentLin R N P = P.sum fun μ a => a * (S.moment N μ : R) := by
  simp [momentLin, Finsupp.linearCombination_apply, smul_eq_mul]

/-- The terms with `v < p` are divisible by `p ^ 2` (the valuation table of the compensation). -/
theorem term_sq_dvd {p : ℕ} [hp : Fact p.Prime] (hmp : m < p) (μ : ι) {j l v : ℕ}
    (hM : S.M μ ≤ p + m) (hx : j + l + v ≤ p + m - S.M μ) (hv : v < p) :
    (p : ℤ) ^ 2 ∣ S.term (p + m) μ j l v := by
  have hd := S.d_le_s μ
  have hdM := S.d_le_M μ
  have hr := S.two_le_r
  have hm := S.m_eq
  have h1 : j + S.d μ ≤ p + m := by omega
  have h2 : j + l + v ≤ p + m := by omega
  have hval := padicValNat_factorialWeight (p := p) (m := m) (N := p + m) (j := j) (d := S.d μ) (l := l) (v := v)
    hmp rfl h1 h2
  -- `p ^ k ∣ W_N` from the valuation
  have hW : ∀ k, k ≤ padicValNat p (factorialWeight (p + m) j (S.d μ) l v) →
      (p : ℤ) ^ k ∣ (factorialWeight (p + m) j (S.d μ) l v : ℤ) := fun k hk => by
    exact_mod_cast (pow_dvd_factorialWeight_iff h1 h2).2 hk
  -- `p` divides a factorial `n!` with `n ≥ p`
  have hfac : ∀ n, p ≤ n → (p : ℤ) ∣ (n ! : ℤ) := fun n hn =>
    Int.natCast_dvd_natCast.2 (hp.out.dvd_factorial.2 hn)
  -- the weight is divisible by the factor `(k + 2i)!` of radial divisibility (a)
  have hwt : ∀ i < S.r, ((S.s μ + j + 2 * i)! : ℤ) ∣ S.weight μ (S.s μ + j) l := by
    intro i hi
    refine dvd_trans ?_ (S.factorial_dvd_weight μ (S.s μ + j) l)
    exact_mod_cast dvd_prod_of_mem (fun i => (S.s μ + j + 2 * i)!) (mem_range.2 hi)
  have key : (p : ℤ) ^ 2 ∣ S.weight μ (S.s μ + j) l * factorialWeight (p + m) j (S.d μ) l v := by
    by_cases hj : p ≤ j
    · -- `j ≥ p`: `(s + j)!` and `(s + j + 2)!` both contain `p`
      refine dvd_mul_of_dvd_left ?_ _
      have h01 : ((S.s μ + j)! : ℤ) * ((S.s μ + j + 2)! : ℤ) ∣ S.weight μ (S.s μ + j) l := by
        refine dvd_trans ?_ (S.factorial_dvd_weight μ (S.s μ + j) l)
        have hsub : ({0, 1} : Finset ℕ) ⊆ range S.r := by
          intro i hi
          simp only [mem_insert, mem_singleton] at hi
          rw [mem_range]
          omega
        have := prod_dvd_prod_of_subset _ _ (fun i => (S.s μ + j + 2 * i)!) hsub
        rw [prod_pair (by norm_num)] at this
        simpa using (Int.natCast_dvd_natCast.2 this)
      exact (sq (p : ℤ) ▸ mul_dvd_mul (hfac _ (by omega)) (hfac _ (by omega))).trans h01
    by_cases hjd : p ≤ j + S.d μ
    · -- `j < p ≤ j + d`: `v_p(W_N) = 1` and `(s + j + 2(r - 1))!` contains `p`
      rw [sq]
      refine mul_dvd_mul ((hfac _ (by omega)).trans (hwt (S.r - 1) (by omega))) (by simpa using hW 1 (by
        split_ifs at hval <;> omega))
    by_cases hl : p ≤ l
    · -- `l ≥ p`: `v_p(W_N) = 1` and radial divisibility (b)
      rw [sq]
      exact mul_dvd_mul (S.prime_dvd_weight μ _ l p hp.out hl) (by simpa using hW 1 (by
        split_ifs at hval <;> omega))
    · -- `j + d < p`, `l < p`, `v < p`: `v_p(W_N) = 2`
      exact dvd_mul_of_dvd_right (hW 2 (by split_ifs at hval <;> omega)) _
  unfold term
  rw [show S.sign μ j * S.c ^ l * (m ! : ℤ) ^ v * S.weight μ (S.s μ + j) l *
      factorialWeight (p + m) j (S.d μ) l v * S.Γ μ j l (p + m - S.M μ - j - l - v) =
      (S.sign μ j * S.c ^ l * (m ! : ℤ) ^ v * S.Γ μ j l (p + m - S.M μ - j - l - v)) *
        (S.weight μ (S.s μ + j) l * factorialWeight (p + m) j (S.d μ) l v) by ring]
  exact dvd_mul_of_dvd_right key _

/-- The shift `(j, l, w) ↦ (j, l, p + w)` of the index triples. -/
def shiftV (p : ℕ) : ℕ × ℕ × ℕ ↪ ℕ × ℕ × ℕ where
  toFun x := (x.1, x.2.1, p + x.2.2)
  inj' := by
    rintro ⟨a, b, c⟩ ⟨a', b', c'⟩ h
    simp only [Prod.mk.injEq] at h ⊢
    omega

theorem shiftV_apply (p : ℕ) (x : ℕ × ℕ × ℕ) : shiftV p x = (x.1, x.2.1, p + x.2.2) := rfl

/-- The terms with `v = p + w` of `S_{p+m}(μ)`, against the term `(j, l, w)` of `S_m(μ)`. -/
theorem term_add_prime_modEq {p : ℕ} [hp : Fact p.Prime] (hmp : m < p) (μ : ι) {j l w : ℕ}
    (hx : j + l + w ≤ m - S.M μ) (hM : S.M μ ≤ m) :
    (p : ℤ) ^ 2 ∣ S.term (p + m) μ j l (p + w) + m ! * p * S.term m μ j l w := by
  have hdM := S.d_le_M μ
  have hW := factorialWeight_add_prime_modEq (p := p) (m := m) (j := j) (d := S.d μ) (l := l) (w := w) hp.out hmp
    (by omega) (by omega)
  obtain ⟨a, ha⟩ := (Int.modEq_iff_dvd.1 hW.symm)
  -- Fermat: `(m!)^p ≡ m! (mod p)`
  have hF : ((m ! : ℤ) ^ p : ℤ) ≡ m ! [ZMOD p] :=
    (ZMod.intCast_eq_intCast_iff _ _ p).1 (by push_cast; exact ZMod.pow_card _)
  obtain ⟨b, hb⟩ := (Int.modEq_iff_dvd.1 hF.symm)
  have hq : p + m - S.M μ - j - l - (p + w) = m - S.M μ - j - l - w := by omega
  unfold term
  rw [hq, pow_add]
  set T := S.sign μ j * S.c ^ l * S.weight μ (S.s μ + j) l * S.Γ μ j l (m - S.M μ - j - l - w)
  set X : ℤ := ((factorialWeight (p + m) j (S.d μ) l (p + w) : ℕ) : ℤ)
  set Y : ℤ := ((factorialWeight m j (S.d μ) l w : ℕ) : ℤ)
  refine ⟨T * (m ! : ℤ) ^ w * ((m ! : ℤ) * a - b * Y + (p : ℤ) * a * b), ?_⟩
  linear_combination (T * (m ! : ℤ) ^ w * ((m ! : ℤ) + p * b)) * ha + (T * (m ! : ℤ) ^ w * X) * hb

/-- The compensation (not in the paper; the congruence, basis elements). For a prime `p > m` and `N = p + m`,
`S_N(μ) ≡ -m! p S_m(μ) (mod p ^ 2)`. -/
theorem moment_add_prime_modEq {p : ℕ} [hp : Fact p.Prime] (hmp : m < p) (μ : ι) :
    (p : ℤ) ^ 2 ∣ S.moment (p + m) μ + m ! * p * S.moment m μ := by
  unfold moment
  by_cases hMN : S.M μ ≤ p + m
  swap
  · have hMm' : ¬ S.M μ ≤ m := by omega
    simp only [hMN, hMm', ↓reduceIte, mul_zero, add_zero]
    exact dvd_zero _
  simp only [hMN, ↓reduceIte]
  rw [← sum_filter_add_sum_filter_not _ (fun x : ℕ × ℕ × ℕ => p ≤ x.2.2)]
  have hsmall : (p : ℤ) ^ 2 ∣ ∑ x ∈ (tripleSet (p + m - S.M μ)).filter (fun x => ¬ p ≤ x.2.2),
      S.term (p + m) μ x.1 x.2.1 x.2.2 := by
    refine dvd_sum fun x hx => ?_
    rw [mem_filter, mem_tripleSet] at hx
    exact S.term_sq_dvd hmp μ hMN hx.1 (by omega)
  by_cases hMm : S.M μ ≤ m
  · simp only [hMm, ↓reduceIte]
    -- the terms with `v ≥ p` are those of `S_m(μ)`, shifted by `p` in `v`
    have hset : (tripleSet (p + m - S.M μ)).filter (fun x => p ≤ x.2.2) =
        (tripleSet (m - S.M μ)).map (shiftV p) := by
      ext ⟨j, l, v⟩
      simp only [mem_filter, mem_map]
      constructor
      · rintro ⟨h1, h2⟩
        refine ⟨(j, l, v - p), ?_, ?_⟩
        · rw [mem_tripleSet] at h1 ⊢
          dsimp only at h1 h2 ⊢
          omega
        · rw [shiftV_apply, Prod.mk.injEq, Prod.mk.injEq]
          dsimp only at h2 ⊢
          omega
      · rintro ⟨⟨j', l', w⟩, h, he⟩
        rw [shiftV_apply, Prod.mk.injEq, Prod.mk.injEq] at he
        rw [mem_tripleSet] at h ⊢
        dsimp only at h he ⊢
        omega
    rw [hset, sum_map]
    have hlarge : (p : ℤ) ^ 2 ∣ ∑ x ∈ tripleSet (m - S.M μ),
        (S.term (p + m) μ x.1 x.2.1 (p + x.2.2) + m ! * p * S.term m μ x.1 x.2.1 x.2.2) :=
      dvd_sum fun x hx => S.term_add_prime_modEq hmp μ (mem_tripleSet.1 hx) hMm
    rw [sum_add_distrib, ← mul_sum] at hlarge
    have := dvd_add hlarge hsmall
    simp only [shiftV_apply]
    convert this using 1
    ring
  · -- `M > m`: `S_m(μ) = 0`, and `v ≤ p + m - M < p`
    simp only [hMm, ↓reduceIte, mul_zero, add_zero]
    have hempty : (tripleSet (p + m - S.M μ)).filter (fun x => p ≤ x.2.2) = ∅ := by
      ext ⟨j, l, v⟩
      simp only [mem_filter, mem_tripleSet, Finset.notMem_empty, iff_false, not_and, not_le]
      omega
    rw [hempty, sum_empty, zero_add]
    exact hsmall

/-- The compensation (not in the paper; the congruence). For a prime `p > m`, `N = p + m`, every commutative ring `R` and every
`P ∈ V ⊗ R`: `S_N(P) ≡ -m! p S_m(P) (mod p ^ 2)`. -/
theorem boundary_compensation {p : ℕ} [Fact p.Prime] (hmp : m < p) (R : Type*) [CommRing R] (P : ι →₀ R) :
    (p : R) ^ 2 ∣ S.momentLin R (p + m) P + m ! * p * S.momentLin R m P := by
  rw [momentLin_apply, momentLin_apply, Finsupp.sum, Finsupp.sum, mul_sum, ← sum_add_distrib]
  refine dvd_sum fun μ _ => ?_
  obtain ⟨k, hk⟩ := S.moment_add_prime_modEq hmp μ
  have hk' := congrArg (Int.cast : ℤ → R) hk
  push_cast at hk'
  exact ⟨P μ * k, by linear_combination (P μ) * hk'⟩

/-! ### The functional `L_{m,p}` -/

section Compensated

variable {p : ℕ} [hp : Fact p.Prime]

/-- The numerator `S_{p+m}(P) + m! p S_m(P)` for `P` with coefficients in `ℤ_[p]`. -/
noncomputable def numerator (P : ι →₀ ℤ_[p]) : ℤ_[p] :=
  S.momentLin ℤ_[p] (p + m) P + m ! * p * S.momentLin ℤ_[p] m P

theorem numerator_dvd (hmp : m < p) (P : ι →₀ ℤ_[p]) : (p : ℤ_[p]) ^ 2 ∣ S.numerator P :=
  S.boundary_compensation hmp ℤ_[p] P

/-- `(S_{p+m}(P) + m! p S_m(P)) / p ^ 2` in `ℤ_[p]` (it is `0` if `m ≥ p`, where it is not used). -/
noncomputable def compensatedLift (P : ι →₀ ℤ_[p]) : ℤ_[p] :=
  if h : m < p then Classical.choose (S.numerator_dvd h P) else 0

theorem compensatedLift_spec (hmp : m < p) (P : ι →₀ ℤ_[p]) :
    S.numerator P = (p : ℤ_[p]) ^ 2 * S.compensatedLift P := by
  rw [compensatedLift]
  simp only [hmp, ↓reduceDIte]
  exact Classical.choose_spec (S.numerator_dvd hmp P)

theorem compensatedLift_eq (hmp : m < p) {P : ι →₀ ℤ_[p]} {y : ℤ_[p]}
    (h : S.numerator P = (p : ℤ_[p]) ^ 2 * y) : S.compensatedLift P = y := by
  have hp0 : ((p : ℤ_[p]) ^ 2) ≠ 0 := pow_ne_zero 2 (Nat.cast_ne_zero.2 hp.out.ne_zero)
  exact mul_left_cancel₀ hp0 ((S.compensatedLift_spec hmp P).symm.trans h)

/-- The compensated functional (not in the paper): `L_{m,p}(P) = (S_{p+m}(P) + m! p S_m(P)) / p ^ 2 mod p`. -/
noncomputable def compensated (P : ι →₀ ℤ_[p]) : ZMod p := PadicInt.toZMod (S.compensatedLift P)

theorem numerator_add_smul (P Q : ι →₀ ℤ_[p]) :
    S.numerator (P + (p : ℤ_[p]) • Q) = S.numerator P + p * S.numerator Q := by
  simp only [numerator, map_add, map_smul, smul_eq_mul]
  ring

/-- The compensated functional (not in the paper; well-definedness): `L_{m,p}(P)` depends only on `P` modulo `p`. -/
theorem compensated_add_smul (hmp : m < p) (P Q : ι →₀ ℤ_[p]) :
    S.compensated (P + (p : ℤ_[p]) • Q) = S.compensated P := by
  have h : S.compensatedLift (P + (p : ℤ_[p]) • Q) = S.compensatedLift P + p * S.compensatedLift Q := by
    apply S.compensatedLift_eq hmp
    rw [numerator_add_smul, S.compensatedLift_spec hmp P, S.compensatedLift_spec hmp Q]
    ring
  rw [compensated, compensated, h, map_add, map_mul, map_natCast, ZMod.natCast_self, zero_mul, add_zero]

/-- The second digit from the compensation (not in the paper). Assume `(S_m)` (so `m = 2r - 1 ≥ 3` is odd), let `p > m` be prime, `Z` an integer with `p ∤ Z`, and let
`P ∈ V ⊗ ℤ_[p]` satisfy `S_N(P) = Z N! A_{m-1}(N, 1)` for `N = m` and `N = p + m`. Then, modulo `p`,
`A_{m-1}(p+m, 1) / p ≡ -L_{m,p}(P) / (m! Z)` and `D_{p+m} / p ^ 3 ≡ -L_{m,p}(P) / (m^2 Z)` (the quotients are exact);
and if `L_{m,p}(P) ≠ 0`, then `v_p(D_{p+m}) = 3` and the Alon-Tarsi conjecture holds for `p + m`. -/
theorem second_digit (hmp : m < p) {Z : ℤ} (hZ : ¬ (p : ℤ) ∣ Z)
    (P : ι →₀ ℤ_[p])
    (hPm : S.momentLin ℤ_[p] m P = Z * (m ! : ℤ) * (AlonTarsiOrders.fullLayerPoly (m - 1) m).eval 1)
    (hPN : S.momentLin ℤ_[p] (p + m) P =
      Z * ((p + m)! : ℤ) * (AlonTarsiOrders.fullLayerPoly (m - 1) (p + m)).eval 1) :
    (p : ℤ) ∣ (fullLayerPoly (m - 1) (p + m)).eval 1 ∧ (p : ℤ) ^ 3 ∣ signedLatinCount (p + m) ∧
      ((((fullLayerPoly (m - 1) (p + m)).eval 1 / p : ℤ)) : ZMod p) = -S.compensated P / ((m ! : ZMod p) * Z) ∧
      ((signedLatinCount (p + m) / (p : ℤ) ^ 3 : ℤ) : ZMod p) = -S.compensated P / ((m : ZMod p) ^ 2 * Z) ∧
      (S.compensated P ≠ 0 → ¬ (p : ℤ) ^ 4 ∣ signedLatinCount (p + m) ∧
        padicValInt p (signedLatinCount (p + m)) = 3 ∧ signedLatinCount (p + m) ≠ 0 ∧
        alonTarsiNumber (p + m) ≠ 0) := by
  have hm3 : 3 ≤ m := by
    have := S.two_le_r
    have := S.m_eq
    omega
  have hodd : Odd m := ⟨S.r - 1, by have := S.two_le_r; have := S.m_eq; omega⟩
  have : NeZero (p + m) := ⟨by omega⟩
  have hp0 : (p : ℤ) ≠ 0 := Nat.cast_ne_zero.2 hp.out.ne_zero
  -- `A_{m-1}(m, 1) = 0`
  have hA0 : (fullLayerPoly (m - 1) m).eval 1 = 0 := by
    have := fullLayer_eval_one_succ (k := m - 1) (by omega)
    rwa [show m - 1 + 1 = m by omega] at this
  -- `A_{m-1}(p + m, 1) = p B`, `(p + m)! = p F` with `F ≡ -m!`
  obtain ⟨B, hB⟩ := prime_dvd_fullLayer hm3 hodd hp.out hmp
  obtain ⟨F, hF, hFm⟩ := factorial_add_prime_eq hp.out m
  -- the numerator is `p ^ 2 Z F B`
  have hnum : S.numerator P = (p : ℤ_[p]) ^ 2 * ((Z * F * B : ℤ) : ℤ_[p]) := by
    rw [numerator, hPN, hPm, hA0, hF, hB]
    push_cast
    ring
  have hL : S.compensated P = (Z : ZMod p) * F * B := by
    rw [compensated, S.compensatedLift_eq hmp hnum, map_intCast, Int.cast_mul, Int.cast_mul]
  have hFm' : (F : ZMod p) = -(m ! : ZMod p) := by
    have := (ZMod.intCast_eq_intCast_iff _ _ p).2 hFm
    push_cast at this
    exact this
  have hZ0 : (Z : ZMod p) ≠ 0 := fun h => hZ ((ZMod.intCast_zmod_eq_zero_iff_dvd Z p).1 h)
  have hm0 : (m : ZMod p) ≠ 0 := by
    rw [Ne, ZMod.natCast_eq_zero_iff]
    exact fun h => absurd (Nat.le_of_dvd (by omega) h) (by omega)
  have hmf0 : (m ! : ZMod p) ≠ 0 := by
    rw [Ne, ZMod.natCast_eq_zero_iff, hp.out.dvd_factorial]
    omega
  -- `A/p ≡ -L / (m! Z)`
  have hBdiv : (fullLayerPoly (m - 1) (p + m)).eval 1 / p = B := by
    rw [hB]
    exact Int.mul_ediv_cancel_left _ hp0
  have hres : ((((fullLayerPoly (m - 1) (p + m)).eval 1 / p : ℤ)) : ZMod p) =
      -S.compensated P / ((m ! : ZMod p) * Z) := by
    rw [hBdiv, hL, hFm', eq_div_iff (mul_ne_zero hmf0 hZ0)]
    ring
  -- Corollary 7.3 of [AT26]
  obtain ⟨-, -, h3, -, h5⟩ := fullLayer_corollary_zmod (n := p + m) hodd hm3 hmp rfl
  have hmf1 : ((m - 1)! : ZMod p) ≠ 0 := by
    rw [Ne, ZMod.natCast_eq_zero_iff, hp.out.dvd_factorial]
    omega
  have hfac : ((m ! : ℕ) : ZMod p) = m * ((m - 1)! : ℕ) := by
    rw [← Nat.cast_mul, Nat.mul_factorial_pred (by omega : m ≠ 0)]
  have hres2 : ((signedLatinCount (p + m) / (p : ℤ) ^ 3 : ℤ) : ZMod p) =
      -S.compensated P / ((m : ZMod p) ^ 2 * Z) := by
    rw [h5, hres, hfac]
    field_simp
  refine ⟨⟨B, hB⟩, h3, hres, hres2, fun hL0 => ?_⟩
  obtain ⟨W, hW⟩ := h3
  have hWdiv : signedLatinCount (p + m) / (p : ℤ) ^ 3 = W := by
    rw [hW]
    exact Int.mul_ediv_cancel_left _ (pow_ne_zero 3 hp0)
  have hW0 : (W : ZMod p) ≠ 0 := by
    rw [← hWdiv, hres2]
    exact div_ne_zero (neg_ne_zero.2 hL0) (mul_ne_zero (pow_ne_zero 2 hm0) hZ0)
  obtain ⟨h3', h4, h6⟩ := exact_prime_cube_of_ne_zero hp.out hW hW0
  have hv : padicValInt p (signedLatinCount (p + m)) = 3 := by
    have hD : signedLatinCount (p + m) ≠ 0 := h6
    have a := (padicValInt_dvd_iff 3 (signedLatinCount (p + m))).1 h3'
    have b : ¬ (signedLatinCount (p + m) = 0 ∨ 4 ≤ padicValInt p (signedLatinCount (p + m))) :=
      fun h => h4 ((padicValInt_dvd_iff 4 _).2 h)
    rcases a with a | a
    · exact absurd a hD
    · simp only [not_or, not_le] at b
      omega
  exact ⟨h4, hv, h6, by rwa [← ldf_signedLatinCount_eq_alonTarsi]⟩

/-- The second digit from the compensation (not in the paper), with the hypothesis `S_N(P) = Z N! A_{m-1}(N, 1)` for all `N ≤ p + m`. -/
theorem second_digit_of_all (hmp : m < p) {Z : ℤ} (hZ : ¬ (p : ℤ) ∣ Z)
    (P : ι →₀ ℤ_[p])
    (hP : ∀ N ≤ p + m, S.momentLin ℤ_[p] N P = Z * (N ! : ℤ) * (AlonTarsiOrders.fullLayerPoly (m - 1) N).eval 1) :
    ((((fullLayerPoly (m - 1) (p + m)).eval 1 / p : ℤ)) : ZMod p) = -S.compensated P / ((m ! : ZMod p) * Z) ∧
      ((signedLatinCount (p + m) / (p : ℤ) ^ 3 : ℤ) : ZMod p) = -S.compensated P / ((m : ZMod p) ^ 2 * Z) ∧
      (S.compensated P ≠ 0 → padicValInt p (signedLatinCount (p + m)) = 3 ∧ signedLatinCount (p + m) ≠ 0 ∧
        alonTarsiNumber (p + m) ≠ 0) := by
  obtain ⟨-, -, h1, h2, h3⟩ := S.second_digit hmp hZ P (hP m (by omega)) (hP (p + m) le_rfl)
  exact ⟨h1, h2, fun h => ⟨(h3 h).2.1, (h3 h).2.2.1, (h3 h).2.2.2⟩⟩

/-- The second digit from the compensation for `m = 7` (not in the paper): given `(S_7)` and `P` with
`S_N(P) = Z N! A_6(N, 1)` for `N ≤ p + 7` and `p ∤ Z`, `A_6(p + 7, 1) / p ≡ -L_p(P) / (5040 Z)` and
`D_{p+7} / p ^ 3 ≡ -L_p(P) / (49 Z) (mod p)`. For `P = P*`, `Z = Z_4` and the moment
series of Section 3.6 the hypothesis would follow from Theorem 3.11 (a), which is not formalised. -/
theorem second_digit_seven (S : MomentShape 7 ι) (hp7 : 7 < p) {Z : ℤ} (hZ : ¬ (p : ℤ) ∣ Z) (P : ι →₀ ℤ_[p])
    (hP : ∀ N ≤ p + 7, S.momentLin ℤ_[p] N P = Z * (N ! : ℤ) * (AlonTarsiOrders.fullLayerPoly 6 N).eval 1) :
    ((((fullLayerPoly 6 (p + 7)).eval 1 / p : ℤ)) : ZMod p) = -S.compensated P / (5040 * Z) ∧
      ((signedLatinCount (p + 7) / (p : ℤ) ^ 3 : ℤ) : ZMod p) = -S.compensated P / (49 * Z) ∧
      (S.compensated P ≠ 0 → padicValInt p (signedLatinCount (p + 7)) = 3 ∧ signedLatinCount (p + 7) ≠ 0 ∧
        alonTarsiNumber (p + 7) ≠ 0) := by
  obtain ⟨h1, h2, h3⟩ := S.second_digit_of_all hp7 hZ P hP
  refine ⟨?_, ?_, h3⟩
  · rw [h1]
    norm_num [Nat.factorial]
  · rw [h2]
    norm_num

end Compensated

end MomentShape

end AlonTarsiPPlus
