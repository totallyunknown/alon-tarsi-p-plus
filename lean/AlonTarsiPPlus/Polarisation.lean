/-
Copyright (c) 2026 Nils Juenemann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Nils Juenemann
-/
import Mathlib
import AlonTarsiPPlus.TensorFFT

/-!
# Polarisation: invariants of a pair of generic matrices

Let `K` be a field of characteristic zero. On the polynomial ring in the entries `x_{ab}` of a
generic `n × n` matrix `X` and the entries `x'_{ab}` of a second one `X'` the group `GL_n(K)` acts by
`(X, X') ↦ (g X gᵀ, g⁻ᵀ X' g⁻¹)` (`genAct`). This file proves the first fundamental theorem for this
action in polynomial form: every invariant polynomial is a linear combination of the complete
contractions `contr d σ` (`gen_invariant_mem_span`),
`contr d σ = Σ_{i : Fin d × Fin 2 → Fin n} ∏_s x_{i(s,0) i(s,1)} ∏_s x'_{i(σ(s,0)) i(σ(s,1))}`,
for `d ≥ 0` and `σ` a permutation of the `2d` slots.

The proof is polarisation and restitution, done with iterated partial derivatives:

* `iderivs m v` is `∂_{v (m-1)} ⋯ ∂_{v 0}`; for a linear substitution it obeys the chain rule
  (`iderivs_comp`).
* `HomIn f G d`: every monomial of `G` has degree `d` in the variables `f a`. Euler's identity
  (`euler`) and its iterate (`euler_iter`) give the restitution: a polynomial of bidegree `(d, e)` is
  `(d! e!)⁻¹ Σ_{I, J} c_{I J} x_I x'_J` with the tensor `c_{I J} = ∂_I ∂'_J G` (`polCoeff`), and every
  polynomial is the sum of these expressions over all bidegrees (`taylor_eq`).
* The chain rule shows that the tensor of an invariant polynomial is invariant (`polCoeff_genAct`):
  it commutes with the Kronecker powers of `g`. Scalars `g = 2` kill the bidegrees `(d, e)` with
  `d ≠ e`, and for `d = e` the first fundamental theorem in tensor form (`fft_coord`) writes the
  tensor as a combination of permutations, which restitutes to the contractions.
-/

namespace AlonTarsiPPlus

open MvPolynomial Finset

section Iterated

variable {K : Type*} [Field K] {σ : Type*}

/-- Iterated partial derivatives: `iderivs m v = ∂_{v (m-1)} ∘ ⋯ ∘ ∂_{v 0}`. -/
noncomputable def iderivs : (m : ℕ) → (Fin m → σ) → MvPolynomial σ K →ₗ[K] MvPolynomial σ K
  | 0, _ => LinearMap.id
  | m + 1, v => iderivs m (Fin.tail v) ∘ₗ (pderiv (v 0)).toLinearMap

theorem iderivs_zero (v : Fin 0 → σ) (G : MvPolynomial σ K) : iderivs 0 v G = G := rfl

theorem iderivs_succ (m : ℕ) (v : Fin (m + 1) → σ) (G : MvPolynomial σ K) :
    iderivs (m + 1) v G = iderivs m (Fin.tail v) (pderiv (v 0) G) := rfl

theorem iderivs_comp_cons {ι : Type*} (f : ι → σ) (m : ℕ) (a : ι) (J : Fin m → ι)
    (G : MvPolynomial σ K) :
    iderivs (m + 1) (f ∘ Fin.cons a J) G = iderivs m (f ∘ J) (pderiv (f a) G) := by
  rw [iderivs_succ]
  congr 2

theorem sum_fin_succ_pi {ι M : Type*} [Fintype ι] [AddCommMonoid M] (m : ℕ)
    (f : (Fin (m + 1) → ι) → M) : ∑ J, f J = ∑ a, ∑ J : Fin m → ι, f (Fin.cons a J) := by
  rw [← (Fin.consEquiv fun _ => ι).sum_comp, Fintype.sum_prod_type]
  rfl

/-- The iterated chain rule for an algebra endomorphism `T` that transforms the derivatives in the
variables `f a` among themselves by the matrix `A`. -/
theorem iderivs_comp {ι : Type*} [Fintype ι] (T : MvPolynomial σ K →ₐ[K] MvPolynomial σ K)
    (f : ι → σ) (A : ι → ι → K) (hT : ∀ u G, pderiv (f u) (T G) = ∑ v, A v u • T (pderiv (f v) G)) :
    ∀ (m : ℕ) (I : Fin m → ι) (G : MvPolynomial σ K),
      iderivs m (f ∘ I) (T G) = ∑ J : Fin m → ι, (∏ s, A (J s) (I s)) • T (iderivs m (f ∘ J) G) := by
  intro m
  induction m with
  | zero =>
    intro I G
    simp [iderivs_zero]
  | succ m ih =>
    intro I G
    have h1 : iderivs (m + 1) (f ∘ I) (T G) =
        iderivs m (f ∘ Fin.tail I) (pderiv (f (I 0)) (T G)) := rfl
    rw [h1, hT, map_sum, sum_fin_succ_pi]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [map_smul, ih, Finset.smul_sum]
    refine Finset.sum_congr rfl fun J _ => ?_
    rw [iderivs_comp_cons, smul_smul, Fin.prod_univ_succ]
    simp only [Fin.cons_zero, Fin.cons_succ, Fin.tail]

/-- Every monomial of `G` has degree `d` in the variables `f a`. -/
def HomIn {ι : Type*} [Fintype ι] (f : ι → σ) (G : MvPolynomial σ K) (d : ℕ) : Prop :=
  ∀ μ ∈ G.support, ∑ a, μ (f a) = d

variable {ι : Type*} [Fintype ι]

theorem homIn_monomial (f : ι → σ) (μ : σ →₀ ℕ) (c : K) :
    HomIn f (monomial μ c) (∑ a, μ (f a)) := by
  intro ν hν
  classical
  have h : ν ∈ ({μ} : Finset (σ →₀ ℕ)) := support_monomial_subset (by simpa using hν)
  rw [Finset.mem_singleton] at h
  rw [h]

theorem euler (f : ι → σ) {G : MvPolynomial σ K} {d : ℕ} (hG : HomIn f G d) :
    ∑ a, X (f a) * pderiv (f a) G = d • G := by
  conv_lhs => rw [G.as_sum]
  conv_rhs => rw [G.as_sum]
  simp only [map_sum, Finset.mul_sum, X_mul_pderiv_monomial, Finset.smul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun μ hμ => ?_
  rw [← Finset.sum_smul, hG μ hμ]

theorem HomIn.pderiv_self [DecidableEq ι] {f : ι → σ} (hf : Function.Injective f)
    {G : MvPolynomial σ K} {d : ℕ} (hG : HomIn f G (d + 1)) (a : ι) :
    HomIn f (pderiv (f a) G) d := by
  classical
  intro ν hν
  rw [mem_support_iff, coeff_pderiv] at hν
  have h1 : ν + Finsupp.single (f a) 1 ∈ G.support := mem_support_iff.2 (left_ne_zero_of_mul hν)
  have h2 := hG _ h1
  simp only [Finsupp.add_apply, Finset.sum_add_distrib, Finsupp.single_apply, hf.eq_iff,
    Finset.sum_ite_eq, Finset.mem_univ, ite_true] at h2
  omega

theorem HomIn.pderiv_eq_zero {f : ι → σ} {G : MvPolynomial σ K} (hG : HomIn f G 0) (a : ι) :
    pderiv (f a) G = 0 := by
  classical
  refine MvPolynomial.ext _ _ fun ν => ?_
  rw [coeff_pderiv]
  have : G.coeff (ν + Finsupp.single (f a) 1) = 0 := by
    by_contra hne
    have h2 := hG _ (mem_support_iff.2 hne)
    have h3 : (ν + Finsupp.single (f a) 1 : σ →₀ ℕ) (f a) ≤
        ∑ b, (ν + Finsupp.single (f a) 1 : σ →₀ ℕ) (f b) :=
      Finset.single_le_sum (f := fun b => (ν + Finsupp.single (f a) 1 : σ →₀ ℕ) (f b))
        (fun _ _ => Nat.zero_le _) (Finset.mem_univ a)
    rw [h2] at h3
    simp at h3
  simp [this]

theorem HomIn.pderiv_other {ι' : Type*} [Fintype ι'] {f : ι → σ} {g : ι' → σ}
    (hfg : ∀ a b, f a ≠ g b) {G : MvPolynomial σ K} {e : ℕ} (hG : HomIn g G e) (a : ι) :
    HomIn g (pderiv (f a) G) e := by
  classical
  intro ν hν
  rw [mem_support_iff, coeff_pderiv] at hν
  have h1 : ν + Finsupp.single (f a) 1 ∈ G.support := mem_support_iff.2 (left_ne_zero_of_mul hν)
  have h2 := hG _ h1
  simp only [Finsupp.add_apply, Finset.sum_add_distrib, Finsupp.single_apply] at h2
  rw [← h2]
  simp [hfg]

theorem iderivs_homIn_self [DecidableEq ι] {f : ι → σ} (hf : Function.Injective f) :
    ∀ (m : ℕ) (I : Fin m → ι) (d : ℕ) (G : MvPolynomial σ K), HomIn f G d →
      (m ≤ d → HomIn f (iderivs m (f ∘ I) G) (d - m)) ∧ (d < m → iderivs m (f ∘ I) G = 0) := by
  intro m
  induction m with
  | zero =>
    intro I d G hG
    exact ⟨fun _ => by simpa [iderivs_zero] using hG, fun h => absurd h (Nat.not_lt_zero _)⟩
  | succ m ih =>
    intro I d G hG
    have h1 : iderivs (m + 1) (f ∘ I) G = iderivs m (f ∘ Fin.tail I) (pderiv (f (I 0)) G) := rfl
    rcases d with _ | d
    · rw [h1, hG.pderiv_eq_zero, map_zero]
      exact ⟨fun h => absurd h (by omega), fun _ => rfl⟩
    · obtain ⟨ha, hb⟩ := ih (Fin.tail I) d _ (hG.pderiv_self hf (I 0))
      rw [h1]
      exact ⟨fun h => by simpa using ha (by omega), fun h => hb (by omega)⟩

theorem iderivs_homIn_other {ι' : Type*} [Fintype ι'] {f : ι → σ} {g : ι' → σ}
    (hfg : ∀ a b, f a ≠ g b) :
    ∀ (m : ℕ) (I : Fin m → ι) (e : ℕ) (G : MvPolynomial σ K), HomIn g G e →
      HomIn g (iderivs m (f ∘ I) G) e := by
  intro m
  induction m with
  | zero => intro I e G hG; simpa [iderivs_zero] using hG
  | succ m ih =>
    intro I e G hG
    have h1 : iderivs (m + 1) (f ∘ I) G = iderivs m (f ∘ Fin.tail I) (pderiv (f (I 0)) G) := rfl
    rw [h1]
    exact ih _ _ _ (hG.pderiv_other hfg _)

theorem coeff_zero_eq_zero_of_homIn {f : ι → σ} {G : MvPolynomial σ K} {d : ℕ} (hG : HomIn f G d)
    (hd : d ≠ 0) : G.coeff 0 = 0 := by
  by_contra h
  have := hG 0 (mem_support_iff.2 h)
  simp at this
  exact hd this.symm

/-- The product `∏_s X (f (I s))`. -/
noncomputable def mono (f : ι → σ) {m : ℕ} (I : Fin m → ι) : MvPolynomial σ K := ∏ s, X (f (I s))

theorem mono_cons (f : ι → σ) {m : ℕ} (a : ι) (J : Fin m → ι) :
    (mono f (Fin.cons a J) : MvPolynomial σ K) = X (f a) * mono f J := by
  simp [mono, Fin.prod_univ_succ]

/-- Iterated Euler identity: `Σ_I x_I ∂_I G = d! G` for `G` homogeneous of degree `d` in the
variables `f a`. -/
theorem euler_iter [DecidableEq ι] {f : ι → σ} (hf : Function.Injective f) :
    ∀ (d : ℕ) (G : MvPolynomial σ K), HomIn f G d →
      ∑ I : Fin d → ι, mono f I * iderivs d (f ∘ I) G = (d.factorial : K) • G := by
  intro d
  induction d with
  | zero => intro G _; simp [mono, iderivs_zero]
  | succ d ih =>
    intro G hG
    rw [sum_fin_succ_pi]
    have h2 : ∀ a, ∑ J : Fin d → ι, mono f (Fin.cons a J) * iderivs (d + 1) (f ∘ Fin.cons a J) G =
        X (f a) * ((d.factorial : K) • pderiv (f a) G) := by
      intro a
      rw [← ih _ (hG.pderiv_self hf a), Finset.mul_sum]
      refine Finset.sum_congr rfl fun J _ => ?_
      rw [mono_cons, iderivs_comp_cons, mul_assoc]
    simp only [h2, mul_smul_comm, ← Finset.smul_sum, euler f hG, Nat.factorial_succ]
    rw [← Nat.cast_smul_eq_nsmul K (d + 1) G, smul_smul]
    congr 1
    push_cast
    ring

end Iterated

section LinSubst

variable {K : Type*} [Field K] {σ : Type*} [Fintype σ] [DecidableEq σ]

/-- The linear substitution `x_v ↦ Σ_w A_{v w} x_w`. -/
noncomputable def linSubst (A : σ → σ → K) : MvPolynomial σ K →ₐ[K] MvPolynomial σ K :=
  aeval fun v => ∑ w, C (A v w) * X w

theorem linSubst_X (A : σ → σ → K) (v : σ) : linSubst A (X v) = ∑ w, C (A v w) * X w := by
  simp [linSubst]

theorem pderiv_linSubst_X (A : σ → σ → K) (u v : σ) :
    pderiv u (linSubst A (X v)) = C (A v u) := by
  rw [linSubst_X, map_sum]
  simp [pderiv_X, Pi.single_apply]

/-- The chain rule for a linear substitution. -/
theorem pderiv_linSubst (A : σ → σ → K) (u : σ) (G : MvPolynomial σ K) :
    pderiv u (linSubst A G) = ∑ v, A v u • linSubst A (pderiv v G) := by
  induction G using MvPolynomial.induction_on with
  | C a => simp [linSubst]
  | add p q hp hq => simp only [map_add, hp, hq, smul_add, Finset.sum_add_distrib]
  | mul_X p w hp =>
    have hX : ∀ v, linSubst A (pderiv v (X w)) = if v = w then 1 else 0 := by
      intro v
      rw [pderiv_X]
      by_cases h : v = w
      · subst h; simp
      · simp [Ne.symm h, h]
    rw [map_mul, pderiv_mul, hp, pderiv_linSubst_X]
    simp only [pderiv_mul, map_add, map_mul, hX, smul_add, Finset.sum_add_distrib, mul_ite, mul_one,
      mul_zero, smul_ite, smul_zero, Finset.sum_ite_eq', Finset.mem_univ, ite_true, Finset.sum_mul,
      smul_mul_assoc]
    rw [mul_comm (linSubst A p), C_mul']

theorem constantCoeff_linSubst (A : σ → σ → K) (H : MvPolynomial σ K) :
    constantCoeff (linSubst A H) = constantCoeff H := by
  have : (constantCoeff : MvPolynomial σ K →+* K).comp (linSubst A).toRingHom = constantCoeff := by
    refine MvPolynomial.ringHom_ext (fun r => ?_) (fun v => ?_)
    · simp [linSubst]
    · simp [linSubst]
  exact RingHom.congr_fun this H

end LinSubst

section Generic

variable {K : Type*} [Field K] {n : ℕ}

/-- Index of a matrix entry. -/
abbrev Ent (n : ℕ) := Fin n × Fin n

/-- Variables of a generic pair `(X, X')`: `inl (a, b)` is `x_{ab}`, `inr (a, b)` is `x'_{ab}`. -/
abbrev GVar (n : ℕ) := Ent n ⊕ Ent n

/-- The Kronecker power of `g` on `d` slots of matrix entries:
`kron2 g I J = ∏_s g_{(I s).1 (J s).1} g_{(I s).2 (J s).2}`. -/
def kron2 {d : ℕ} (g : Matrix (Fin n) (Fin n) K) : Matrix (Fin d → Ent n) (Fin d → Ent n) K :=
  fun I J => ∏ s, (g (I s).1 (J s).1 * g (I s).2 (J s).2)

theorem kron2_mul {d : ℕ} (g h : Matrix (Fin n) (Fin n) K) :
    (kron2 g : Matrix (Fin d → Ent n) (Fin d → Ent n) K) * kron2 h = kron2 (g * h) := by
  ext I J
  simp only [Matrix.mul_apply, kron2, Finset.sum_mul_sum, ← Fintype.sum_prod_type']
  rw [Finset.prod_univ_sum]
  simp only [Fintype.piFinset_univ, ← Finset.prod_mul_distrib]
  refine Finset.sum_congr rfl fun L _ => Finset.prod_congr rfl fun s _ => by ring

theorem kron2_one {d : ℕ} :
    (kron2 (1 : Matrix (Fin n) (Fin n) K) : Matrix (Fin d → Ent n) (Fin d → Ent n) K) = 1 := by
  ext I J
  simp only [kron2, Matrix.one_apply]
  by_cases h : I = J
  · subst h; simp
  · rw [ite_eq_right h]
    obtain ⟨s, hs⟩ := Function.ne_iff.1 h
    refine Finset.prod_eq_zero (Finset.mem_univ s) ?_
    by_cases h1 : (I s).1 = (J s).1
    · have h2 : (I s).2 ≠ (J s).2 := fun h2 => hs (Prod.ext h1 h2)
      rw [ite_eq_right h2, mul_zero]
    · rw [ite_eq_right h1, zero_mul]

theorem kron2_scalar {d : ℕ} (c : K) (I J : Fin d → Ent n) :
    kron2 (Matrix.scalar (Fin n) c) I J = if I = J then c ^ (2 * d) else 0 := by
  simp only [kron2, Matrix.scalar_apply, Matrix.diagonal_apply]
  by_cases h : I = J
  · subst h; simp [pow_mul, sq]
  · rw [ite_eq_right h]
    obtain ⟨s, hs⟩ := Function.ne_iff.1 h
    refine Finset.prod_eq_zero (Finset.mem_univ s) ?_
    by_cases h1 : (I s).1 = (J s).1
    · have h2 : (I s).2 ≠ (J s).2 := fun h2 => hs (Prod.ext h1 h2)
      rw [ite_eq_right h2, mul_zero]
    · rw [ite_eq_right h1, zero_mul]

/-- The matrix of the substitution `(X, X') ↦ (g X gᵀ, g⁻ᵀ X' g⁻¹)`. -/
def actMat (g : GL (Fin n) K) : GVar n → GVar n → K
  | Sum.inl v, Sum.inl u => (g : Matrix (Fin n) (Fin n) K) v.1 u.1 * (g : Matrix (Fin n) (Fin n) K) v.2 u.2
  | Sum.inr v, Sum.inr u =>
      ((g⁻¹ : GL (Fin n) K) : Matrix (Fin n) (Fin n) K) u.1 v.1 *
        ((g⁻¹ : GL (Fin n) K) : Matrix (Fin n) (Fin n) K) u.2 v.2
  | _, _ => 0

/-- The action `(X, X') ↦ (g X gᵀ, g⁻ᵀ X' g⁻¹)` on polynomials in the entries of a generic pair. -/
noncomputable def genAct (g : GL (Fin n) K) : MvPolynomial (GVar n) K →ₐ[K] MvPolynomial (GVar n) K :=
  linSubst (actMat g)

theorem pderiv_inl_genAct (g : GL (Fin n) K) (u : Ent n) (G : MvPolynomial (GVar n) K) :
    pderiv (Sum.inl u) (genAct g G) = ∑ v : Ent n,
      ((g : Matrix (Fin n) (Fin n) K) v.1 u.1 * (g : Matrix (Fin n) (Fin n) K) v.2 u.2) •
        genAct g (pderiv (Sum.inl v) G) := by
  rw [genAct, pderiv_linSubst, Fintype.sum_sum_type]
  simp [actMat]

theorem pderiv_inr_genAct (g : GL (Fin n) K) (u : Ent n) (G : MvPolynomial (GVar n) K) :
    pderiv (Sum.inr u) (genAct g G) = ∑ v : Ent n,
      (((g⁻¹ : GL (Fin n) K) : Matrix (Fin n) (Fin n) K) u.1 v.1 *
        ((g⁻¹ : GL (Fin n) K) : Matrix (Fin n) (Fin n) K) u.2 v.2) •
        genAct g (pderiv (Sum.inr v) G) := by
  rw [genAct, pderiv_linSubst, Fintype.sum_sum_type]
  simp [actMat]

/-- The polarisation tensor of bidegree `(d, e)`: `c_{I J} = ∂'_J ∂_I G` at `0`. -/
noncomputable def polCoeff (d e : ℕ) (I : Fin d → Ent n) (J : Fin e → Ent n) :
    MvPolynomial (GVar n) K →ₗ[K] K :=
  lcoeff K 0 ∘ₗ iderivs e (Sum.inr ∘ J) ∘ₗ iderivs d (Sum.inl ∘ I)

theorem polCoeff_apply (d e : ℕ) (I : Fin d → Ent n) (J : Fin e → Ent n)
    (G : MvPolynomial (GVar n) K) :
    polCoeff d e I J G = (iderivs e (Sum.inr ∘ J) (iderivs d (Sum.inl ∘ I) G)).coeff 0 := rfl

/-- The polarisation tensor of an image `g.G` (chain rule). -/
theorem polCoeff_genAct (g : GL (Fin n) K) (d e : ℕ) (I : Fin d → Ent n) (J : Fin e → Ent n)
    (G : MvPolynomial (GVar n) K) :
    polCoeff d e I J (genAct g G) = ∑ I' : Fin d → Ent n, ∑ J' : Fin e → Ent n,
      kron2 (g : Matrix (Fin n) (Fin n) K) I' I *
        kron2 ((g⁻¹ : GL (Fin n) K) : Matrix (Fin n) (Fin n) K) J J' * polCoeff d e I' J' G := by
  rw [polCoeff_apply, iderivs_comp (genAct g) Sum.inl _ (pderiv_inl_genAct g) d I G]
  simp only [map_sum, map_smul, coeff_sum, coeff_smul, smul_eq_mul]
  refine Finset.sum_congr rfl fun I' _ => ?_
  rw [iderivs_comp (genAct g) Sum.inr _ (pderiv_inr_genAct g) e J]
  simp only [coeff_sum, coeff_smul, smul_eq_mul, Finset.mul_sum]
  refine Finset.sum_congr rfl fun J' _ => ?_
  rw [← constantCoeff_eq, genAct, constantCoeff_linSubst, constantCoeff_eq, polCoeff_apply]
  simp only [kron2]
  ring

/-- `x_{I 0} ⋯ x_{I (d-1)}`. -/
noncomputable abbrev monoX {d : ℕ} (I : Fin d → Ent n) : MvPolynomial (GVar n) K := mono Sum.inl I

/-- `x'_{J 0} ⋯ x'_{J (e-1)}`. -/
noncomputable abbrev monoX' {e : ℕ} (J : Fin e → Ent n) : MvPolynomial (GVar n) K := mono Sum.inr J

theorem eq_C_of_homIn_zero {G : MvPolynomial (GVar n) K} (h1 : HomIn Sum.inl G 0)
    (h2 : HomIn Sum.inr G 0) : G = C (G.coeff 0) := by
  classical
  refine MvPolynomial.ext _ _ fun μ => ?_
  rw [coeff_C]
  by_cases hμ : 0 = μ
  · rw [ite_eq_left hμ, ← hμ]
  · rw [ite_eq_right hμ]
    by_contra hne
    have a1 := h1 μ (mem_support_iff.2 hne)
    have a2 := h2 μ (mem_support_iff.2 hne)
    rw [Finset.sum_eq_zero_iff] at a1 a2
    apply hμ
    ext v
    rcases v with v | v
    · simp [a1 v (Finset.mem_univ _)]
    · simp [a2 v (Finset.mem_univ _)]

/-- Restitution: a polynomial of bidegree `(d, e)` is determined by its polarisation tensor. -/
theorem bihom_expand {G : MvPolynomial (GVar n) K} {d e : ℕ} (h1 : HomIn Sum.inl G d)
    (h2 : HomIn Sum.inr G e) :
    ((d.factorial * e.factorial : ℕ) : K) • G =
      ∑ I : Fin d → Ent n, ∑ J : Fin e → Ent n, polCoeff d e I J G • (monoX I * monoX' J) := by
  have key : ∀ I : Fin d → Ent n, (e.factorial : K) • iderivs d (Sum.inl ∘ I) G =
      ∑ J : Fin e → Ent n, polCoeff d e I J G • monoX' J := by
    intro I
    have hA : HomIn Sum.inl (iderivs d (Sum.inl ∘ I) G) 0 := by
      simpa using (iderivs_homIn_self Sum.inl_injective d I d G h1).1 le_rfl
    have hB : HomIn Sum.inr (iderivs d (Sum.inl ∘ I) G) e :=
      iderivs_homIn_other (f := Sum.inl) (g := Sum.inr) (fun _ _ => Sum.inl_ne_inr) d I e G h2
    rw [← euler_iter Sum.inr_injective e _ hB]
    refine Finset.sum_congr rfl fun J _ => ?_
    have hC1 : HomIn Sum.inr (iderivs e (Sum.inr ∘ J) (iderivs d (Sum.inl ∘ I) G)) 0 := by
      simpa using (iderivs_homIn_self Sum.inr_injective e J e _ hB).1 le_rfl
    have hC2 : HomIn Sum.inl (iderivs e (Sum.inr ∘ J) (iderivs d (Sum.inl ∘ I) G)) 0 :=
      iderivs_homIn_other (f := Sum.inr) (g := Sum.inl) (fun _ _ => Sum.inr_ne_inl) e J 0 _ hA
    rw [eq_C_of_homIn_zero hC2 hC1, mul_comm, C_mul', polCoeff_apply]
  have h3 := euler_iter (K := K) Sum.inl_injective d G h1
  calc ((d.factorial * e.factorial : ℕ) : K) • G
      = (e.factorial : K) • ((d.factorial : K) • G) := by
        rw [smul_smul]; push_cast; rw [mul_comm]
    _ = ∑ I : Fin d → Ent n, monoX I * ((e.factorial : K) • iderivs d (Sum.inl ∘ I) G) := by
        rw [← h3, Finset.smul_sum]
        simp only [mul_smul_comm]
    _ = _ := by
        simp only [key, Finset.mul_sum, mul_smul_comm]

theorem polCoeff_eq_zero {G : MvPolynomial (GVar n) K} {d0 e0 : ℕ} (h1 : HomIn Sum.inl G d0)
    (h2 : HomIn Sum.inr G e0) {d e : ℕ} (I : Fin d → Ent n) (J : Fin e → Ent n)
    (h : d ≠ d0 ∨ e ≠ e0) : polCoeff d e I J G = 0 := by
  rw [polCoeff_apply]
  rcases lt_or_ge d0 d with hd | hd
  · simp [(iderivs_homIn_self Sum.inl_injective d I d0 G h1).2 hd]
  have hA := (iderivs_homIn_self Sum.inl_injective d I d0 G h1).1 hd
  have hB := iderivs_homIn_other (f := Sum.inl) (g := Sum.inr) (fun _ _ => Sum.inl_ne_inr) d I e0 G h2
  rcases lt_or_ge e0 e with he | he
  · simp [(iderivs_homIn_self Sum.inr_injective e J e0 _ hB).2 he]
  have hC := (iderivs_homIn_self Sum.inr_injective e J e0 _ hB).1 he
  have hD := iderivs_homIn_other (f := Sum.inr) (g := Sum.inl) (fun _ _ => Sum.inr_ne_inl) e J
    (d0 - d) _ hA
  rcases h with h | h
  · exact coeff_zero_eq_zero_of_homIn hD (by omega)
  · exact coeff_zero_eq_zero_of_homIn hC (by omega)

/-- The Taylor operator up to bidegree `(N, N)`. -/
noncomputable def taylorL (N : ℕ) : MvPolynomial (GVar n) K →ₗ[K] MvPolynomial (GVar n) K :=
  ∑ d ∈ range (N + 1), ∑ e ∈ range (N + 1), ((d.factorial * e.factorial : ℕ) : K)⁻¹ •
    ∑ I : Fin d → Ent n, ∑ J : Fin e → Ent n, (polCoeff d e I J).smulRight (monoX I * monoX' J)

theorem taylorL_apply (N : ℕ) (G : MvPolynomial (GVar n) K) :
    taylorL N G = ∑ d ∈ range (N + 1), ∑ e ∈ range (N + 1), ((d.factorial * e.factorial : ℕ) : K)⁻¹ •
      ∑ I : Fin d → Ent n, ∑ J : Fin e → Ent n, polCoeff d e I J G • (monoX I * monoX' J) := by
  simp [taylorL, LinearMap.sum_apply, LinearMap.smul_apply, LinearMap.smulRight_apply]

/-- Every polynomial is the sum of the restitutions of its polarisation tensors. -/
theorem taylorL_eq [CharZero K] (G : MvPolynomial (GVar n) K) (N : ℕ)
    (hN : ∀ μ ∈ G.support, ∑ a, μ (Sum.inl a) ≤ N ∧ ∑ a, μ (Sum.inr a) ≤ N) :
    taylorL N G = G := by
  conv_lhs => rw [G.as_sum, map_sum]
  conv_rhs => rw [G.as_sum]
  refine Finset.sum_congr rfl fun μ hμ => ?_
  have h1 := homIn_monomial (K := K) Sum.inl μ (G.coeff μ)
  have h2 := homIn_monomial (K := K) Sum.inr μ (G.coeff μ)
  obtain ⟨hd, he⟩ := hN μ hμ
  rw [taylorL_apply, Finset.sum_eq_single (∑ a, μ (Sum.inl a)),
    Finset.sum_eq_single (∑ a, μ (Sum.inr a)), ← bihom_expand h1 h2, smul_smul, inv_mul_cancel₀,
    one_smul]
  · exact Nat.cast_ne_zero.2 (Nat.mul_ne_zero (Nat.factorial_ne_zero _) (Nat.factorial_ne_zero _))
  · intro e _ he'
    simp [polCoeff_eq_zero h1 h2 _ _ (Or.inr he')]
  · intro h; exact absurd (Finset.mem_range.2 (by omega)) h
  · intro d _ hd'
    refine Finset.sum_eq_zero fun e _ => ?_
    simp [polCoeff_eq_zero h1 h2 _ _ (Or.inl hd')]
  · intro h; exact absurd (Finset.mem_range.2 (by omega)) h

/-- Slots of a contraction: `(Fin d × Fin 2 → Fin n) ≃ (Fin d → Ent n)`. -/
def slotE (d n : ℕ) : (Fin d × Fin 2 → Fin n) ≃ (Fin d → Ent n) where
  toFun i s := (i (s, 0), i (s, 1))
  invFun I p := if p.2 = 0 then (I p.1).1 else (I p.1).2
  left_inv i := by
    funext p
    obtain ⟨s, b⟩ := p
    fin_cases b <;> rfl
  right_inv I := by
    funext s
    simp

theorem kronPow_eq_kron2 {d : ℕ} (g : Matrix (Fin n) (Fin n) K) :
    kronPow (Fin d × Fin 2) g = (kron2 g).submatrix (slotE d n) (slotE d n) := by
  ext i j
  simp only [kronPow_apply, Matrix.submatrix_apply, kron2, slotE, Equiv.coe_fn_mk,
    Fintype.prod_prod_type, Fin.prod_univ_two]

/-- The complete contraction of the slots `(s, b)` of `X` with the slots `σ (s, b)` of `X'`:
`Σ_i ∏_s x_{i(s,0) i(s,1)} ∏_s x'_{i(σ(s,0)) i(σ(s,1))}`. -/
noncomputable def contr (d : ℕ) (σ : Equiv.Perm (Fin d × Fin 2)) : MvPolynomial (GVar n) K :=
  ∑ i : Fin d × Fin 2 → Fin n, monoX (slotE d n i) * monoX' (slotE d n (i ∘ σ))

/-- **First fundamental theorem, polynomial form**, for the generic pair: every polynomial in the
entries of `X`, `X'` that is invariant under `(X, X') ↦ (g X gᵀ, g⁻ᵀ X' g⁻¹)` for all `g ∈ GL_n(K)` is a
linear combination of the complete contractions `contr d σ`. -/
theorem gen_invariant_mem_span [CharZero K] (G : MvPolynomial (GVar n) K)
    (hG : ∀ g : GL (Fin n) K, genAct g G = G) :
    G ∈ Submodule.span K
      (Set.range fun p : (Σ d : ℕ, Equiv.Perm (Fin d × Fin 2)) => (contr p.1 p.2 : MvPolynomial (GVar n) K)) := by
  classical
  set N := G.totalDegree
  have hN : ∀ μ ∈ G.support, ∑ a, μ (Sum.inl a) ≤ N ∧ ∑ a, μ (Sum.inr a) ≤ N := by
    intro μ hμ
    have h := le_totalDegree hμ
    rw [Finsupp.sum_fintype _ _ (fun _ => rfl), Fintype.sum_sum_type] at h
    constructor <;> omega
  rw [← taylorL_eq G N hN, taylorL_apply]
  refine Submodule.sum_mem _ fun d _ => Submodule.sum_mem _ fun e _ => Submodule.smul_mem _ _ ?_
  have hinv : ∀ (g : GL (Fin n) K) (I : Fin d → Ent n) (J : Fin e → Ent n),
      polCoeff d e I J G = ∑ I' : Fin d → Ent n, ∑ J' : Fin e → Ent n,
        kron2 (g : Matrix (Fin n) (Fin n) K) I' I *
          kron2 ((g⁻¹ : GL (Fin n) K) : Matrix (Fin n) (Fin n) K) J J' * polCoeff d e I' J' G := by
    intro g I J
    rw [← polCoeff_genAct, hG g]
  by_cases hde : d = e
  · subst hde
    -- the tensor commutes with all Kronecker powers
    let Cm : Matrix (Fin d → Ent n) (Fin d → Ent n) K := Matrix.of fun J I => polCoeff d d I J G
    have hCm : ∀ g : GL (Fin n) K, Cm = kron2 ((g⁻¹ : GL (Fin n) K) : Matrix (Fin n) (Fin n) K) * Cm *
        kron2 (g : Matrix (Fin n) (Fin n) K) := by
      intro g
      ext J I
      have e1 : (kron2 ((g⁻¹ : GL (Fin n) K) : Matrix (Fin n) (Fin n) K) * Cm *
          kron2 (g : Matrix (Fin n) (Fin n) K) : Matrix (Fin d → Ent n) (Fin d → Ent n) K) J I = ∑ I' : Fin d → Ent n, ∑ J' : Fin d → Ent n,
            kron2 ((g⁻¹ : GL (Fin n) K) : Matrix (Fin n) (Fin n) K) J J' * polCoeff d d I' J' G *
              kron2 (g : Matrix (Fin n) (Fin n) K) I' I := by
        simp only [Matrix.mul_apply, Finset.sum_mul, Cm, Matrix.of_apply]
      rw [e1]
      simp only [Cm, Matrix.of_apply]
      rw [hinv g I J]
      refine Finset.sum_congr rfl fun I' _ => Finset.sum_congr rfl fun J' _ => by ring
    have hcomm : ∀ g : GL (Fin n) K, kron2 (g : Matrix (Fin n) (Fin n) K) * Cm =
        Cm * kron2 (g : Matrix (Fin n) (Fin n) K) := by
      intro g
      conv_lhs => rw [hCm g]
      rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, kron2_mul, ← Units.val_mul, mul_inv_cancel,
        Units.val_one, kron2_one, Matrix.one_mul]
    let Cm' : Matrix (Fin d × Fin 2 → Fin n) (Fin d × Fin 2 → Fin n) K :=
      Cm.submatrix (slotE d n) (slotE d n)
    obtain ⟨a, ha⟩ := fft_coord Cm' fun g => by
      rw [kronPow_eq_kron2, Matrix.submatrix_mul_equiv, Matrix.submatrix_mul_equiv, hcomm g]
    have hcoef : ∀ I J : Fin d → Ent n, polCoeff d d I J G =
        ∑ σ, a σ * if (slotE d n).symm J = (slotE d n).symm I ∘ σ then 1 else 0 := by
      intro I J
      have := ha ((slotE d n).symm J) ((slotE d n).symm I)
      simp only [Cm', Cm, Matrix.submatrix_apply, Equiv.apply_symm_apply, Matrix.of_apply] at this
      exact this
    have hsum : ∑ I : Fin d → Ent n, ∑ J : Fin d → Ent n, polCoeff d d I J G • (monoX I * monoX' J) =
        ∑ σ, a σ • (contr d σ : MvPolynomial (GVar n) K) := by
      calc ∑ I : Fin d → Ent n, ∑ J : Fin d → Ent n, polCoeff d d I J G • (monoX I * monoX' J)
          = ∑ I : Fin d → Ent n, ∑ σ, a σ •
              (monoX I * monoX' (slotE d n ((slotE d n).symm I ∘ σ)) : MvPolynomial (GVar n) K) := by
            refine Finset.sum_congr rfl fun I _ => ?_
            simp only [hcoef, Finset.sum_smul]
            rw [Finset.sum_comm]
            refine Finset.sum_congr rfl fun σ _ => ?_
            rw [Finset.sum_eq_single (slotE d n ((slotE d n).symm I ∘ σ))]
            · simp
            · intro J _ hJ
              have : ¬ ((slotE d n).symm J = (slotE d n).symm I ∘ σ) := fun h => hJ (by rw [← h]; simp)
              simp [this]
            · simp
        _ = ∑ σ, a σ • (contr d σ : MvPolynomial (GVar n) K) := by
            rw [Finset.sum_comm]
            refine Finset.sum_congr rfl fun σ _ => ?_
            rw [contr, Finset.smul_sum, ← (slotE d n).sum_comp]
            simp
    rw [hsum]
    exact Submodule.sum_mem _ fun σ _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨⟨d, σ⟩, rfl⟩)
  · -- bidegrees `(d, e)` with `d ≠ e` vanish (scalars `g = 2`)
    let g2 : GL (Fin n) K := Units.map (Matrix.scalar (Fin n) : K →+* Matrix (Fin n) (Fin n) K).toMonoidHom
      (Units.mk0 (2 : K) two_ne_zero)
    have hg2 : (g2 : Matrix (Fin n) (Fin n) K) = Matrix.scalar (Fin n) (2 : K) := rfl
    have hg2' : ((g2⁻¹ : GL (Fin n) K) : Matrix (Fin n) (Fin n) K) = Matrix.scalar (Fin n) (2⁻¹ : K) := by
      simp [g2]
    have hzero : ∀ I J, polCoeff d e I J G = 0 := by
      intro I J
      have h := hinv g2 I J
      rw [Finset.sum_eq_single I (fun I' _ hI' => Finset.sum_eq_zero fun J' _ => by
        rw [hg2, kron2_scalar, ite_eq_right hI', zero_mul, zero_mul]) (by simp)] at h
      rw [Finset.sum_eq_single J (fun J' _ hJ' => by
        rw [hg2', kron2_scalar, ite_eq_right (Ne.symm hJ'), mul_zero, zero_mul]) (by simp)] at h
      rw [hg2, hg2', kron2_scalar, kron2_scalar, ite_eq_left rfl, ite_eq_left rfl] at h
      have h4 : ((2 : K) ^ (2 * d) * (2⁻¹ : K) ^ (2 * e) - 1) * polCoeff d e I J G = 0 := by
        linear_combination -h
      rcases mul_eq_zero.1 h4 with h5 | h5
      · exfalso
        apply hde
        have h6 : (2 : K) ^ (2 * d) = 2 ^ (2 * e) := by
          have h7 : (2 : K) ^ (2 * d) * (2⁻¹ : K) ^ (2 * e) = 1 := by linear_combination h5
          rw [inv_pow] at h7
          field_simp at h7
          exact h7
        have h8 : ((2 ^ (2 * d) : ℕ) : K) = ((2 ^ (2 * e) : ℕ) : K) := by exact_mod_cast h6
        have h9 := Nat.pow_right_injective (le_refl 2) (Nat.cast_injective h8)
        omega
      · exact h5
    simp [hzero]

end Generic

end AlonTarsiPPlus
