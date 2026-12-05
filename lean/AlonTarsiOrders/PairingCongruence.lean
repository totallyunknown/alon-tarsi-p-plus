/-
Copyright (c) 2026 Nils Juenemann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Nils Juenemann
-/
import Mathlib
import AlonTarsiOrders.Pairing

/-!
# A congruence modulo `p` for full layers (Section 7, Theorem 7.5)

Theorem 7.5 of the paper: let `m ≥ 1` be odd, `k = m - 1`, `p` a prime and `0 ≤ a < p`. Then
`A_k(p + a, 1) ≡ m! A_k(a, 1) (mod p)`; in particular `p ∣ A_k(p + m, 1)` if `3 ≤ m < p`, since then
`A_k(m, 1) = 0`. Here
`A_k(N, a)` is `fullLayerPoly k N` (from `AlonTarsiOrders.FullLayers`).

* `fullLayer_congruence`: the congruence, in the form of the paper;
* `prime_dvd_fullLayer`: `p ∣ A_k(p + m, 1)` for odd `m` with `3 ≤ m < p`;
* `fullLayer_add_prime_modEq`: the same congruence in terms of the even number `k = m - 1` (with `(k + 1)!` for `m!`);
* `fullLayer_eval_one_succ`: `A_k(k + 1, 1) = 0` for `k ≥ 1`;
* `layer_pairing_add_modEq`: `⟨P^(a+p), Q^(a+p)⟩ ≡ -p (k+1)! ⟨P^a, Q^a⟩ (mod p^2)`.

## Proof

By Theorem 7.4 (`fullLayer_pairing`), `N! A_k(N, 1) = ⟨P^N, Q^N⟩`. Write `q = k + 2` (even) and `I = Fin q`.

* **Commutation** (`partMonomial_commute`): every set partition of `I` has an even number of odd blocks, so the
  monomials `z^τ` are products of variables with an even number of Grassmann variables, and these commute with every
  variable (`wordProd_mul_oddVar`).
* **Frobenius** (`exists_layerSum_pow`): for `X = Σ_τ c(τ) z^τ` (`layerSum`; `P` and `Q` are of this form),
  `X^p = Σ_τ c(τ)^p (z^τ)^p + p r`. On the vacuum `(z^τ)^p` acts as `0` if `τ` has an odd block (an odd variable
  repeats) and as multiplication by `y^{p e_τ}` otherwise (`fock_partMonomial_pow_vac`), where `e_τ` is the
  indicator of the blocks of `τ`. Hence the coefficient of a normal monomial `y^α θ_J` in `Y X^p` is, modulo `p`,
  `Σ_τ c(τ)^p [Y]_{α - p e_τ, J}` over the `τ` with all blocks even and `p e_τ ≤ α` (`nCoeff_mul_pow`).
* **One large exponent** (`nCoeff_pow_add_modEq`): if at most one exponent of `α` is `≥ p`, only the partition
  with the single block `I` contributes (its monomial is the single variable `y_I`).
* **The pairing modulo `p^2`** (`term_modEq`, `pairing_pow_add_modEq`): the monomial `y^α θ_J` contributes
  `[X^N]_{α,J} [Y^N]_{α,J} ∏_B α_B!` to `⟨X^N, Y^N⟩`, `N = n + p`. If two exponents of `α` are `≥ p`, then
  `p^2 ∣ ∏_B α_B!`. Otherwise both coefficients are `≡ 0 (mod p)` unless `α_I ≥ p`; in that case
  `α = α' + p e_I`, `p ∣ ∏_B α_B!`, and `(p + b)! ≡ -p b! (mod p^2)` (`factorial_add_prime_modEq`) gives the
  contribution `≡ -p (c(I) d(I))^p` times that of `α'` to `⟨X^n, Y^n⟩`. For `P` and `Q`,
  `c(I) d(I) = -μ({I}) = (k + 1)!` (`coefP_mul_shuffleSign_topPart`), and `((k + 1)!)^p ≡ (k + 1)! (mod p)`.
* **Division by `p`** (`fullLayer_add_prime_modEq`): `(p + a)! ≡ -p a! (mod p^2)` and `p ∤ a!`.
* **`A_k(m, 1) = 0`** (`fullLayer_eval_one_succ`): for `N = k + 1` every matrix `I + Σ P_{σ_i}` in the sum is the
  all-ones matrix.

In the paper the coefficients modulo `p` are computed in the ring of integral combinations of normal monomials; here
they are read off from the Fock representation (`nCoeff`), which is how the pairing is defined.
-/

namespace AlonTarsiOrders

open Finset MvPolynomial
open scoped Nat

variable {q : ℕ}

/-! ## Even word products are central -/

/-- A product of variables with a first factor. -/
lemma wordProd_cons (b : Finset (Fin q)) (a : List (Finset (Fin q))) :
    wordProd (b :: a) = var b * wordProd a := by
  simp [wordProd]

/-- The product of variables along a concatenation. -/
lemma wordProd_append (a b : List (Finset (Fin q))) : wordProd (a ++ b) = wordProd a * wordProd b := by
  simp [wordProd]

/-- The even variables are central. -/
lemma commute_evenVar (B : Finset (Fin q)) (x : Super q) : Commute (evenVar B) x :=
  Algebra.commutes (X B) x

/-- Grassmann variables anticommute. -/
lemma oddVar_mul_oddVar (B C : Finset (Fin q)) : oddVar B * oddVar C = -(oddVar C * oddVar B) :=
  eq_neg_of_add_eq_zero_left (ExteriorAlgebra.ι_add_mul_swap _ _)

/-- Moving a Grassmann variable through a product of variables costs the sign `(-1)^(number of odd variables)`. -/
lemma wordProd_mul_oddVar (a : List (Finset (Fin q))) (C : Finset (Fin q)) :
    wordProd a * oddVar C = ((-1 : ℤ) ^ (oddPart a).length) • (oddVar C * wordProd a) := by
  induction a with
  | nil => simp [wordProd, oddPart]
  | cons b a ih =>
    rw [wordProd_cons, mul_assoc, ih, mul_smul_comm, var]
    by_cases hb : Odd #b
    · have h1 : oddPart (b :: a) = b :: oddPart a := by simp [oddPart, hb]
      rw [ite_eq_left hb, h1, List.length_cons, pow_succ, ← mul_assoc, oddVar_mul_oddVar, mul_neg_one, neg_smul,
        neg_mul, smul_neg, mul_assoc]
    · have h1 : oddPart (b :: a) = oddPart a := by simp [oddPart, hb]
      rw [ite_eq_right hb, h1, ← mul_assoc, (commute_evenVar b _).eq, mul_assoc]

/-- A product of variables with an even number of odd variables commutes with every variable. -/
lemma wordProd_commute_var {a : List (Finset (Fin q))} (h : Even (oddPart a).length) (C : Finset (Fin q)) :
    Commute (wordProd a) (var C) := by
  unfold var
  split_ifs
  · rw [Commute, SemiconjBy, wordProd_mul_oddVar, h.neg_one_pow, one_smul]
  · exact (commute_evenVar C _).symm

/-- A product of variables with an even number of odd variables commutes with every product of variables. -/
lemma wordProd_commute {a : List (Finset (Fin q))} (h : Even (oddPart a).length) (b : List (Finset (Fin q))) :
    Commute (wordProd a) (wordProd b) := by
  refine Commute.list_prod_right _ _ fun x hx => ?_
  obtain ⟨C, -, rfl⟩ := List.mem_map.1 hx
  exact wordProd_commute_var h C

variable (O : BlockOrder q)

/-- For even `q` every set partition of `Fin q` has an even number of odd blocks. -/
lemma even_length_oddPart (hq : Even q) (τ : SetPartition q) : Even (oddPart (partBlocks O τ)).length := by
  have hnd : (oddPart (partBlocks O τ)).Nodup := (partBlocks_nodup O τ).filter _
  rw [← List.toFinset_card_of_nodup hnd]
  have h1 : (oddPart (partBlocks O τ)).toFinset = τ.parts.filter (fun B => Odd #B) := by
    ext B; simp [oddPart, mem_partBlocks]
  rw [h1, Nat.even_iff, card_filter]
  have h2 := τ.sum_card_parts
  rw [card_univ, Fintype.card_fin] at h2
  have h3 : (∑ B ∈ τ.parts, #B) % 2 = (∑ B ∈ τ.parts, if Odd #B then 1 else 0) % 2 := by
    rw [Finset.sum_nat_mod, Finset.sum_nat_mod τ.parts 2 (fun B => if Odd #B then 1 else 0)]
    congr 1
    refine sum_congr rfl fun B _ => ?_
    split_ifs with h
    · rw [Nat.odd_iff.1 h]
    · rw [Nat.not_odd_iff.1 h]
  rw [← h3, h2, ← Nat.even_iff]
  exact hq

/-- For even `q` the monomials `z^τ` commute. -/
lemma partMonomial_commute (hq : Even q) (τ σ : SetPartition q) :
    Commute (partMonomial O τ) (partMonomial O σ) :=
  wordProd_commute (even_length_oddPart O hq τ) _

/-! ## Frobenius -/

/-- `(Σ x_i)^p = Σ x_i^p + p r` for pairwise commuting `x_i` and a prime `p`. -/
lemma exists_sum_pow_prime {A T : Type*} [Ring A] {p : ℕ} (hp : p.Prime) (s : Finset T) (x : T → A)
    (h : ∀ i ∈ s, ∀ j ∈ s, Commute (x i) (x j)) :
    ∃ r, (∑ i ∈ s, x i) ^ p = ∑ i ∈ s, x i ^ p + p * r := by
  classical
  induction s using Finset.induction_on with
  | empty => exact ⟨0, by simp [zero_pow hp.ne_zero]⟩
  | insert a s ha ih =>
    obtain ⟨r, hr⟩ := ih fun i hi j hj => h i (mem_insert_of_mem hi) j (mem_insert_of_mem hj)
    have hc : Commute (x a) (∑ i ∈ s, x i) :=
      Commute.sum_right _ _ _ fun j hj => h a (mem_insert_self a s) j (mem_insert_of_mem hj)
    obtain ⟨r', hr'⟩ := hc.exists_add_pow_prime_eq hp
    refine ⟨x a * (∑ i ∈ s, x i) * r' + r, ?_⟩
    rw [sum_insert ha, sum_insert ha, hr', hr, mul_add]
    simp only [mul_assoc]
    abel

/-- The element `Σ_τ c(τ) z^τ` of the super algebra; `P` and `Q` are of this form. -/
noncomputable def layerSum (c : SetPartition q → ℤ) : Super q := ∑ τ, c τ • partMonomial O τ

/-- **Frobenius.** For even `q` the monomials `z^τ` commute, so `(Σ c(τ) z^τ)^p ≡ Σ c(τ)^p (z^τ)^p`
modulo `p`. -/
lemma exists_layerSum_pow (hq : Even q) {p : ℕ} (hp : p.Prime) (c : SetPartition q → ℤ) :
    ∃ r, layerSum O c ^ p = ∑ τ, (c τ ^ p) • partMonomial O τ ^ p + p * r := by
  obtain ⟨r, hr⟩ := exists_sum_pow_prime hp univ (fun τ => c τ • partMonomial O τ)
    fun τ _ σ _ => ((partMonomial_commute O hq τ σ).smul_left _).smul_right _
  exact ⟨r, by rw [layerSum, hr]; simp only [smul_pow]⟩

/-- `(z^τ)^n` is the product of the variables along `n` copies of the block list of `τ`. -/
lemma partMonomial_pow (τ : SetPartition q) (n : ℕ) :
    partMonomial O τ ^ n = wordProd (List.replicate n (partBlocks O τ)).flatten := by
  induction n with
  | zero => simp [wordProd]
  | succ n ih => rw [pow_succ', ih, List.replicate_succ, List.flatten_cons, wordProd_append, partMonomial]

/-- All blocks of `τ` have even size. -/
def AllEven (τ : SetPartition q) : Prop := ∀ B ∈ τ.parts, ¬ Odd #B

/-- `AllEven` is decidable. -/
instance (τ : SetPartition q) : Decidable (AllEven τ) := by unfold AllEven; infer_instance

/-- The exponent vector `e_τ` of the even blocks of `τ`. -/
noncomputable def blockExp (τ : SetPartition q) : Finset (Fin q) →₀ ℕ := evenCnt (partBlocks O τ)

/-- `e_τ(B) = [B ∈ τ]` for even `|B|`. -/
lemma blockExp_apply (τ : SetPartition q) (B : Finset (Fin q)) :
    blockExp O τ B = if Odd #B then 0 else if B ∈ τ.parts then 1 else 0 := by
  rw [blockExp, evenCnt_apply, count_partBlocks]

/-- `(z^τ)^p e_∅ = [all blocks of τ even] y^{p e_τ} e_∅` for `p ≥ 2`: an odd variable squares to `0`. -/
lemma fock_partMonomial_pow_vac {p : ℕ} (hp : 2 ≤ p) (τ : SetPartition q) (J : Finset (Finset (Fin q))) :
    fock O (partMonomial O τ ^ p) vac J =
      if AllEven τ ∧ J = ∅ then monomial (p • blockExp O τ) 1 else 0 := by
  rw [partMonomial_pow, fock_wordProd_vac_apply]
  set a := (List.replicate p (partBlocks O τ)).flatten with ha
  have hcount : ∀ B, a.count B = p * (partBlocks O τ).count B := by
    intro B
    simp [ha, List.count_flatten, List.map_replicate, List.sum_replicate]
  have hev : evenCnt a = p • blockExp O τ := by
    ext B
    rw [evenCnt_apply, Finsupp.smul_apply, blockExp_apply, hcount, count_partBlocks]
    split_ifs <;> simp
  by_cases hτ : AllEven τ
  · have hodd : oddPart a = [] := by
      rw [oddPart, List.filter_eq_nil_iff]
      intro B hB
      obtain ⟨l, hl, hBl⟩ := List.mem_flatten.1 hB
      rw [(List.mem_replicate.1 hl).2] at hBl
      simpa using hτ B ((mem_partBlocks O).1 hBl)
    have hk : koszul O a = 1 := by simp [koszul, hodd]
    by_cases hJ : J = ∅
    · rw [ite_eq_left ⟨by simp [hodd], by simp [hodd, hJ]⟩, ite_eq_left ⟨hτ, hJ⟩, hk, hev]
    · rw [ite_eq_right (fun h => hJ (by rw [← h.2, hodd]; rfl)), ite_eq_right (fun h => hJ h.2)]
  · obtain ⟨B, hB, hBo⟩ : ∃ B ∈ τ.parts, Odd #B := by
      by_contra h'
      exact hτ fun B hB hBo => h' ⟨B, hB, hBo⟩
    have hnd : ¬ (oddPart a).Nodup := by
      intro h
      have := List.nodup_iff_count_le_one.1 h B
      rw [count_oddPart, ite_eq_left hBo, hcount, count_partBlocks, ite_eq_left hB] at this
      omega
    rw [ite_eq_right (fun h => hnd h.1), ite_eq_right (fun h => hτ h.1)]

/-- `(z^τ)^p e_∅` as a multiple of the vacuum, for `p ≥ 2`. -/
lemma fock_partMonomial_pow_vac' {p : ℕ} (hp : 2 ≤ p) (τ : SetPartition q) :
    fock O (partMonomial O τ ^ p) vac =
      if AllEven τ then (monomial (p • blockExp O τ) 1 : Coef q) • vac else 0 := by
  funext J
  rw [fock_partMonomial_pow_vac O hp]
  by_cases h1 : AllEven τ <;> by_cases h2 : J = ∅ <;> simp [h1, h2, vac]

/-! ## Coefficients of normal monomials -/

/-- Coefficients of a sum in `ℤ[y]`. -/
lemma coeff_add' (f g : Coef q) (α : Finset (Fin q) →₀ ℕ) : (f + g).coeff α = f.coeff α + g.coeff α := by simp

/-- Coefficients of `0` in `ℤ[y]`. -/
lemma coeff_zero' (α : Finset (Fin q) →₀ ℕ) : (0 : Coef q).coeff α = 0 := by simp

/-- The coefficient of the normal monomial `y^α θ_J` in `x`. -/
noncomputable def nCoeff (x : Super q) (J : Finset (Finset (Fin q))) (α : Finset (Fin q) →₀ ℕ) : ℤ :=
  (fock O x vac J).coeff α

/-- The pairing as a sum over the normal monomials `y^α θ_J` with nonzero coefficient in `x`. -/
lemma pairing_eq_nCoeff (x y : Super q) :
    pairing O x y = ∑ J, ∑ α ∈ (fock O x vac J).support, nCoeff O x J α * nCoeff O y J α * factWeight α :=
  rfl

/-- **The coefficients of `Y X^p` modulo `p`**, for `X = Σ c(τ) z^τ` and even `q`: only the terms
`c(τ)^p y^{p e_τ}` of `X^p` with all blocks of `τ` even contribute. -/
lemma nCoeff_mul_pow (hq : Even q) {p : ℕ} (hp : p.Prime) (c : SetPartition q → ℤ) (Y : Super q)
    (J : Finset (Finset (Fin q))) (α : Finset (Fin q) →₀ ℕ) :
    nCoeff O (Y * layerSum O c ^ p) J α ≡ ∑ τ, if AllEven τ ∧ p • blockExp O τ ≤ α then
      c τ ^ p * nCoeff O Y J (α - p • blockExp O τ) else 0 [ZMOD p] := by
  obtain ⟨r, hr⟩ := exists_layerSum_pow O hq hp c
  have h1 : fock O (Y * layerSum O c ^ p) vac J = ∑ τ, (c τ ^ p) • (if AllEven τ then
      (monomial (p • blockExp O τ) 1 : Coef q) * fock O Y vac J else 0) + (p : Coef q) * fock O (Y * r) vac J := by
    rw [hr, mul_add, map_add, LinearMap.add_apply, Pi.add_apply, Finset.mul_sum, map_sum, LinearMap.sum_apply,
      Finset.sum_apply]
    congr 1
    · refine sum_congr rfl fun τ _ => ?_
      rw [mul_smul_comm, map_zsmul, LinearMap.smul_apply, Pi.smul_apply, map_mul, Module.End.mul_apply,
        fock_partMonomial_pow_vac' O hp.two_le]
      split_ifs
      · rw [map_smul, Pi.smul_apply, smul_eq_mul]
      · rw [map_zero, Pi.zero_apply]
    · rw [← mul_assoc, ← (Nat.cast_commute (p : ℕ) Y).eq, mul_assoc, map_mul, Module.End.mul_apply, map_natCast,
        Module.End.natCast_apply, Pi.smul_apply, nsmul_eq_mul]
  have h2 : ((p : Coef q) * fock O (Y * r) vac J).coeff α = p * (fock O (Y * r) vac J).coeff α := by
    rw [← map_natCast (C : ℤ →+* Coef q), coeff_C_mul]
  rw [nCoeff, h1, coeff_add', coeff_sum, h2, Int.ModEq, Int.add_mul_emod_self_left]
  congr 1
  refine sum_congr rfl fun τ _ => ?_
  rw [coeff_smul, smul_eq_mul]
  by_cases hτ : AllEven τ
  · rw [ite_eq_left hτ, coeff_monomial_mul', one_mul, nCoeff]
    by_cases hα : p • blockExp O τ ≤ α
    · rw [ite_eq_left hα, ite_eq_left ⟨hτ, hα⟩]
    · rw [ite_eq_right hα, ite_eq_right (fun h => hα h.2), mul_zero]
  · rw [ite_eq_right hτ, coeff_zero', mul_zero, ite_eq_right (fun h => hτ h.1)]

/-! ## Exponents at least `p` and the partition with one block -/

/-- The blocks whose exponent in `α` is at least `p`. -/
def largeBlocks (p : ℕ) (α : Finset (Fin q) →₀ ℕ) : Finset (Finset (Fin q)) := univ.filter fun B => p ≤ α B

/-- The partition of `Fin q` with the single block `Fin q`. -/
noncomputable def topPart (q : ℕ) [NeZero q] : SetPartition q := Finpartition.indiscrete univ_nonempty.ne_empty

/-- The partition with one block has the single block `Fin q`. -/
lemma topPart_parts [NeZero q] : (topPart q).parts = {univ} := Finpartition.indiscrete_parts _

/-- A partition with at most one block is the partition with one block. -/
lemma eq_topPart [NeZero q] {τ : SetPartition q} {B : Finset (Fin q)} (h : τ.parts ⊆ {B}) : τ = topPart q := by
  have hB : B = univ := eq_univ_of_forall fun j => by
    obtain ⟨t, ht, hj⟩ := τ.exists_mem (mem_univ j)
    rwa [mem_singleton.1 (h ht)] at hj
  subst hB
  apply Finpartition.ext
  rw [topPart_parts]
  refine Subset.antisymm h ?_
  obtain ⟨t, ht, -⟩ := τ.exists_mem (mem_univ (0 : Fin q))
  rw [singleton_subset_iff]
  exact mem_singleton.1 (h ht) ▸ ht

/-- For even `q` the block of the partition with one block is even. -/
lemma allEven_topPart [NeZero q] (hq : Even q) : AllEven (topPart q) := by
  intro B hB
  rw [topPart_parts, mem_singleton] at hB
  rw [hB, card_univ, Fintype.card_fin, Nat.not_odd_iff_even]
  exact hq

/-- For even `q`, `e_I` is the exponent vector of the single variable `y_I`. -/
lemma blockExp_topPart [NeZero q] (hq : Even q) : blockExp O (topPart q) = Finsupp.single univ 1 := by
  ext B
  rw [blockExp_apply, topPart_parts, Finsupp.single_apply]
  by_cases hB : B = univ
  · subst hB
    rw [ite_eq_right (allEven_topPart hq univ (by rw [topPart_parts]; exact mem_singleton_self _)),
      ite_eq_left (mem_singleton_self _), ite_eq_left rfl]
  · rw [ite_eq_right (fun h => hB (mem_singleton.1 h)), ite_eq_right (Ne.symm hB)]
    split_ifs <;> rfl

/-- If at most one exponent of `α` is at least `p`, the only partition `τ` with all blocks even and
`p e_τ ≤ α` is the partition with one block. -/
lemma sum_allEven_eq [NeZero q] (hq : Even q) {p : ℕ} (c : SetPartition q → ℤ)
    (f : (Finset (Fin q) →₀ ℕ) → ℤ)
    {α : Finset (Fin q) →₀ ℕ} (hα : #(largeBlocks p α) ≤ 1) :
    (∑ τ, if AllEven τ ∧ p • blockExp O τ ≤ α then c τ ^ p * f (α - p • blockExp O τ) else 0) =
      if p ≤ α univ then c (topPart q) ^ p * f (α - Finsupp.single univ p) else 0 := by
  rw [sum_eq_single (topPart q)]
  · rw [blockExp_topPart O hq, Finsupp.smul_single, smul_eq_mul, mul_one]
    by_cases h : p ≤ α univ
    · rw [ite_eq_left ⟨allEven_topPart hq, Finsupp.single_le_iff.2 h⟩, ite_eq_left h]
    · rw [ite_eq_right (fun h' => h (Finsupp.single_le_iff.1 h'.2)), ite_eq_right h]
  · intro τ _ hτ
    refine ite_eq_right fun ⟨hev, hle⟩ => absurd ?_ hτ
    obtain ⟨B, hB⟩ := Finset.card_le_one_iff_subset_singleton.1 hα
    refine eq_topPart (B := B) fun C hC => hB ?_
    have h1 := hle C
    rw [Finsupp.smul_apply, blockExp_apply, ite_eq_right (hev C hC), ite_eq_left hC, smul_eq_mul, mul_one] at h1
    exact mem_filter.2 ⟨mem_univ _, h1⟩
  · intro h; exact absurd (mem_univ _) h

/-- **The coefficients of `X^(n+p)` modulo `p`** at a monomial with at most one exponent `≥ p`: only `y_I^p`
from `X^p` contributes. -/
lemma nCoeff_pow_add_modEq [NeZero q] (hq : Even q) {p : ℕ} (hp : p.Prime) (c : SetPartition q → ℤ) (n : ℕ)
    (J : Finset (Finset (Fin q))) {α : Finset (Fin q) →₀ ℕ} (hα : #(largeBlocks p α) ≤ 1) :
    nCoeff O (layerSum O c ^ (n + p)) J α ≡ if p ≤ α univ then
      c (topPart q) ^ p * nCoeff O (layerSum O c ^ n) J (α - Finsupp.single univ p) else 0 [ZMOD p] := by
  rw [pow_add]
  refine (nCoeff_mul_pow O hq hp c _ J α).trans ?_
  rw [sum_allEven_eq O hq c (fun β => nCoeff O (layerSum O c ^ n) J β) hα]

/-! ## Factorials modulo `p^2` -/

/-- `(p + b)! ≡ -p b! (mod p^2)` for every prime `p` and every `b ≥ 0` (Wilson's theorem). -/
lemma factorial_add_prime_modEq {p : ℕ} (hp : p.Prime) (b : ℕ) :
    ((p + b)! : ℤ) ≡ -p * b ! [ZMOD p ^ 2] := by
  induction b with
  | zero =>
    have := Fact.mk hp
    have hw : (((p - 1)! : ℕ) : ℤ) ≡ -1 [ZMOD p] := by
      rw [← ZMod.intCast_eq_intCast_iff]
      push_cast
      exact ZMod.wilsons_lemma p
    have := hw.mul_left' (c := (p : ℤ))
    rw [← sq] at this
    rw [add_zero, ← Nat.mul_factorial_pred hp.ne_zero, Nat.factorial_zero]
    push_cast
    simpa using this
  | succ b ih =>
    rw [Int.modEq_iff_dvd] at ih ⊢
    have h : -(p : ℤ) * ((b + 1)! : ℕ) - ((p + (b + 1))! : ℕ) =
        ((p + b + 1 : ℕ) : ℤ) * (-(p : ℤ) * (b ! : ℕ) - ((p + b)! : ℕ)) + (p : ℤ) ^ 2 * (b ! : ℕ) := by
      rw [← add_assoc, Nat.factorial_succ (p + b), Nat.factorial_succ b]
      push_cast
      ring
    rw [h]
    exact dvd_add (dvd_mul_of_dvd_right ih _) (dvd_mul_right _ _)

/-- `∏_B α_B!` as a product over all blocks. -/
lemma factWeight_eq (α : Finset (Fin q) →₀ ℕ) : factWeight α = ∏ B, ((α B)! : ℤ) :=
  Finsupp.prod_fintype _ _ (by simp)

/-- `∏ α_B!` for `α_I ≥ p` is `≡ -p ∏ α'_B!` modulo `p^2`, where `α' = α - p e_I`. -/
lemma factWeight_modEq {p : ℕ} (hp : p.Prime) {α : Finset (Fin q) →₀ ℕ} (h : p ≤ α univ) :
    factWeight α ≡ -p * factWeight (α - Finsupp.single univ p) [ZMOD p ^ 2] := by
  rw [factWeight_eq, factWeight_eq, Fintype.prod_eq_mul_prod_compl univ,
    Fintype.prod_eq_mul_prod_compl (univ : Finset (Fin q))]
  have h1 : ∀ B ∈ ({univ}ᶜ : Finset (Finset (Fin q))),
      (((α - Finsupp.single univ p : Finset (Fin q) →₀ ℕ) B)! : ℤ) = ((α B)! : ℤ) := by
    intro B hB
    rw [mem_compl, mem_singleton] at hB
    rw [Finsupp.tsub_apply, Finsupp.single_apply, ite_eq_right (Ne.symm hB), Nat.sub_zero]
  rw [prod_congr rfl h1, Finsupp.tsub_apply, Finsupp.single_eq_same]
  obtain ⟨b, hb⟩ := Nat.exists_eq_add_of_le h
  rw [hb, Nat.add_sub_cancel_left, ← mul_assoc]
  exact (factorial_add_prime_modEq hp b).mul_right _

/-- `p ∣ ∏_B α_B!` if some exponent is at least `p`. -/
lemma prime_dvd_factWeight {p : ℕ} (hp : p.Prime) {α : Finset (Fin q) →₀ ℕ} {B : Finset (Fin q)}
    (h : p ≤ α B) :
    (p : ℤ) ∣ factWeight α := by
  rw [factWeight_eq]
  exact (Int.natCast_dvd_natCast.2 (hp.dvd_factorial.2 h)).trans (dvd_prod_of_mem _ (mem_univ B))

/-- `p^2 ∣ ∏_B α_B!` if two exponents are at least `p`. -/
lemma sq_dvd_factWeight {p : ℕ} (hp : p.Prime) {α : Finset (Fin q) →₀ ℕ} {B C : Finset (Fin q)} (hBC : B ≠ C)
    (hB : p ≤ α B) (hC : p ≤ α C) : (p : ℤ) ^ 2 ∣ factWeight α := by
  rw [factWeight_eq]
  refine dvd_trans ?_ (prod_dvd_prod_of_subset {B, C} univ _ (subset_univ _))
  rw [prod_pair hBC, sq]
  exact mul_dvd_mul (Int.natCast_dvd_natCast.2 (hp.dvd_factorial.2 hB))
    (Int.natCast_dvd_natCast.2 (hp.dvd_factorial.2 hC))

/-! ## The pairing modulo `p^2` -/

/-- **One normal monomial.** For `X = Σ c(τ) z^τ`, `Y = Σ d(τ) z^τ` and `α' = α - p e_I`, the contribution of
`y^α θ_J` to `⟨X^(n+p), Y^(n+p)⟩` is `≡ [α_I ≥ p] (-p) (c(I) d(I))^p` times the contribution of
`y^α' θ_J` to
`⟨X^n, Y^n⟩`, modulo `p^2`. -/
lemma term_modEq [NeZero q] (hq : Even q) {p : ℕ} (hp : p.Prime) (c d : SetPartition q → ℤ) (n : ℕ)
    (J : Finset (Finset (Fin q))) (α : Finset (Fin q) →₀ ℕ) :
    nCoeff O (layerSum O c ^ (n + p)) J α * nCoeff O (layerSum O d ^ (n + p)) J α * factWeight α ≡
      if p ≤ α univ then -p * (c (topPart q) * d (topPart q)) ^ p *
        (nCoeff O (layerSum O c ^ n) J (α - Finsupp.single univ p) *
          nCoeff O (layerSum O d ^ n) J (α - Finsupp.single univ p) * factWeight (α - Finsupp.single univ p))
      else 0 [ZMOD p ^ 2] := by
  set α' := α - Finsupp.single univ p
  by_cases hα : #(largeBlocks p α) ≤ 1
  · have hX := nCoeff_pow_add_modEq O hq hp c n J hα
    have hY := nCoeff_pow_add_modEq O hq hp d n J hα
    by_cases h : p ≤ α univ
    · rw [ite_eq_left h] at hX hY ⊢
      have hw := factWeight_modEq hp h
      rw [Int.modEq_iff_dvd] at hX hY hw ⊢
      have hpw : (p : ℤ) ∣ factWeight α := by
        have h1 := (dvd_pow_self (p : ℤ) two_ne_zero).trans hw
        have h2 : (p : ℤ) ∣ -p * factWeight α' := dvd_mul_of_dvd_left (dvd_neg.2 dvd_rfl) _
        exact (dvd_sub_right h2).1 h1
      have e : -(p : ℤ) * (c (topPart q) * d (topPart q)) ^ p *
          (nCoeff O (layerSum O c ^ n) J α' * nCoeff O (layerSum O d ^ n) J α' * factWeight α') -
          nCoeff O (layerSum O c ^ (n + p)) J α * nCoeff O (layerSum O d ^ (n + p)) J α * factWeight α =
          ((c (topPart q) ^ p * nCoeff O (layerSum O c ^ n) J α' - nCoeff O (layerSum O c ^ (n + p)) J α) *
              (d (topPart q) ^ p * nCoeff O (layerSum O d ^ n) J α') +
            nCoeff O (layerSum O c ^ (n + p)) J α *
              (d (topPart q) ^ p * nCoeff O (layerSum O d ^ n) J α' - nCoeff O (layerSum O d ^ (n + p)) J α)) *
            factWeight α +
          c (topPart q) ^ p * nCoeff O (layerSum O c ^ n) J α' *
              (d (topPart q) ^ p * nCoeff O (layerSum O d ^ n) J α') *
            (-p * factWeight α' - factWeight α) := by ring
      rw [e]
      refine dvd_add ?_ (dvd_mul_of_dvd_right hw _)
      rw [sq]
      exact mul_dvd_mul (dvd_add (dvd_mul_of_dvd_left hX _) (dvd_mul_of_dvd_right hY _)) hpw
    · rw [ite_eq_right h] at hX hY ⊢
      rw [Int.modEq_zero_iff_dvd] at hX hY ⊢
      rw [sq]
      exact dvd_mul_of_dvd_left (mul_dvd_mul hX hY) _
  · obtain ⟨B, hB, C, hC, hBC⟩ := Finset.one_lt_card.1 (not_le.1 hα)
    rw [largeBlocks, mem_filter] at hB hC
    have hw := sq_dvd_factWeight hp hBC hB.2 hC.2
    refine Int.ModEq.trans (Int.modEq_zero_iff_dvd.2 (dvd_mul_of_dvd_right hw _)) ?_
    refine (Int.modEq_zero_iff_dvd.2 ?_).symm
    split_ifs with h
    · obtain ⟨D, hD, hDu⟩ : ∃ D, p ≤ α D ∧ D ≠ univ := by
        by_cases hBu : B = univ
        · exact ⟨C, hC.2, fun e => hBC (hBu.trans e.symm)⟩
        · exact ⟨B, hB.2, hBu⟩
      have hD' : p ≤ α' D := by
        rw [Finsupp.tsub_apply, Finsupp.single_apply, ite_eq_right (Ne.symm hDu), Nat.sub_zero]
        exact hD
      rw [sq]
      exact mul_dvd_mul (dvd_mul_of_dvd_left (dvd_neg.2 dvd_rfl) _)
        (dvd_mul_of_dvd_right (prime_dvd_factWeight hp hD') _)
    · exact dvd_zero _

/-- **The pairing modulo `p^2`.** For `X = Σ c(τ) z^τ` and `Y = Σ d(τ) z^τ` with even `q`,
`⟨X^(n+p), Y^(n+p)⟩ ≡ -p (c(I) d(I))^p ⟨X^n, Y^n⟩ (mod p^2)`, where `I` is the partition with one block. -/
theorem pairing_pow_add_modEq [NeZero q] (hq : Even q) {p : ℕ} (hp : p.Prime) (c d : SetPartition q → ℤ)
    (n : ℕ) :
    pairing O (layerSum O c ^ (n + p)) (layerSum O d ^ (n + p)) ≡
      -p * (c (topPart q) * d (topPart q)) ^ p * pairing O (layerSum O c ^ n) (layerSum O d ^ n) [ZMOD p ^ 2] := by
  rw [pairing_eq_nCoeff, pairing_eq_nCoeff, mul_sum]
  refine Int.ModEq.sum fun J _ => ?_
  let e : (Finset (Fin q) →₀ ℕ) ↪ (Finset (Fin q) →₀ ℕ) := addRightEmbedding (Finsupp.single univ p)
  have hsub := subset_union_left (s₁ := (fock O (layerSum O c ^ (n + p)) vac J).support)
    (s₂ := (fock O (layerSum O c ^ n) vac J).support.map e)
  rw [sum_subset hsub fun α _ hα => by rw [nCoeff, notMem_support_iff.1 hα, zero_mul, zero_mul]]
  have heq : (∑ α ∈ (fock O (layerSum O c ^ (n + p)) vac J).support ∪
        (fock O (layerSum O c ^ n) vac J).support.map e,
      if p ≤ α univ then -p * (c (topPart q) * d (topPart q)) ^ p *
        (nCoeff O (layerSum O c ^ n) J (α - Finsupp.single univ p) *
          nCoeff O (layerSum O d ^ n) J (α - Finsupp.single univ p) * factWeight (α - Finsupp.single univ p))
      else 0) =
      -p * (c (topPart q) * d (topPart q)) ^ p * ∑ α ∈ (fock O (layerSum O c ^ n) vac J).support,
        nCoeff O (layerSum O c ^ n) J α * nCoeff O (layerSum O d ^ n) J α * factWeight α := by
    rw [← sum_subset subset_union_right, sum_map, mul_sum]
    · refine sum_congr rfl fun β _ => ?_
      have h1 : e β = β + Finsupp.single univ p := rfl
      rw [h1, ite_eq_left (by simp), add_tsub_cancel_right]
    · intro α _ hα'
      split_ifs with h
      · have hm : α - Finsupp.single univ p ∉ (fock O (layerSum O c ^ n) vac J).support := fun hm =>
          hα' (mem_map.2 ⟨_, hm, tsub_add_cancel_of_le (Finsupp.single_le_iff.2 h)⟩)
        rw [nCoeff, notMem_support_iff.1 hm]
        ring
      · rfl
  rw [← heq]
  exact Int.ModEq.sum fun α _ => term_modEq O hq hp c d n J α

/-! ## `P` and `Q` -/

section Layers

variable {k : ℕ}

/-- `P = Σ_τ g(τ) ε(τ) z^τ`. -/
lemma layerP_eq_layerSum (O : BlockOrder (k + 2)) : layerP O = layerSum O (coefP O) := layerP_eq O

/-- `Q = Σ_τ ε(τ) z^τ`. -/
lemma layerQ_eq_layerSum (O : BlockOrder (k + 2)) : layerQ O = layerSum O (shuffleSign O) := rfl

/-- The coefficients of `y_I` in `P` and `Q` multiply to `-μ({I}) = (q - 1)! = (k + 1)!` (`k` even). -/
lemma coefP_mul_shuffleSign_topPart (hk : Even k) (O : BlockOrder (k + 2)) :
    coefP O (topPart (k + 2)) * shuffleSign O (topPart (k + 2)) = ((k + 1)! : ℤ) := by
  have h0 : {0} ∉ (topPart (k + 2)).parts := by
    rw [topPart_parts, mem_singleton]
    intro h
    have := congrArg Finset.card h
    rw [card_singleton, card_univ, Fintype.card_fin] at this
    omega
  rw [coefP, ite_eq_right h0, neg_mul, mul_assoc, shuffleSign_sq, mul_one, partMobius, topPart_parts,
    prod_singleton, card_univ, Fintype.card_fin, show k + 2 - 1 = k + 1 by omega, pow_succ, hk.neg_one_pow]
  ring

/-- **`⟨P^N, Q^N⟩` modulo `p^2`.** For even `k`, a prime `p` and `a ≥ 0`,
`⟨P^(a+p), Q^(a+p)⟩ ≡ -p (k+1)! ⟨P^a, Q^a⟩ (mod p^2)`. -/
theorem layer_pairing_add_modEq (hk : Even k) (O : BlockOrder (k + 2)) {p : ℕ} (hp : p.Prime) (a : ℕ) :
    pairing O (layerP O ^ (a + p)) (layerQ O ^ (a + p)) ≡
      -p * (k + 1)! * pairing O (layerP O ^ a) (layerQ O ^ a) [ZMOD p ^ 2] := by
  have h := pairing_pow_add_modEq O (hk.add even_two) hp (coefP O) (shuffleSign O) a
  rw [← layerP_eq_layerSum, ← layerQ_eq_layerSum, coefP_mul_shuffleSign_topPart hk] at h
  refine h.trans ?_
  have hf := Int.ModEq.pow_prime_eq_self hp ((k + 1)! : ℤ)
  rw [Int.modEq_iff_dvd] at hf ⊢
  rw [show -(p : ℤ) * (k + 1)! * pairing O (layerP O ^ a) (layerQ O ^ a) -
      -p * ((k + 1)! : ℤ) ^ p * pairing O (layerP O ^ a) (layerQ O ^ a) =
      p * (((k + 1)! : ℤ) ^ p - (k + 1)!) * pairing O (layerP O ^ a) (layerQ O ^ a) by ring, sq]
  exact (mul_dvd_mul_left (p : ℤ) (dvd_sub_comm.1 hf)).mul_right _

/-- Some total order of the subsets of `Fin q`. -/
noncomputable def someBlockOrder (q : ℕ) : BlockOrder q :=
  ⟨univ.toList, nodup_toList _, fun B => mem_toList.2 (mem_univ B)⟩

/-- **Theorem 7.5, in terms of `k = m - 1`.** For even `k`, a prime `p` and `0 ≤ a < p`,
`A_k(p + a, 1) ≡ (k + 1)! A_k(a, 1) (mod p)`. -/
theorem fullLayer_add_prime_modEq (hk : Even k) {p a : ℕ} (hp : p.Prime) (ha : a < p) :
    (fullLayerPoly k (p + a)).eval 1 ≡ (k + 1)! * (fullLayerPoly k a).eval 1 [ZMOD p] := by
  set O := someBlockOrder (k + 2)
  have h := layer_pairing_add_modEq hk O hp a
  rw [← fullLayer_pairing hk O (a + p), ← fullLayer_pairing hk O a, add_comm a p] at h
  have h3 := ((factorial_add_prime_modEq hp a).mul_right ((fullLayerPoly k (p + a)).eval 1)).symm.trans h
  rw [Int.modEq_iff_dvd] at h3
  have h4 : (p : ℤ) ∣ (a ! : ℤ) * ((fullLayerPoly k (p + a)).eval 1 - (k + 1)! * (fullLayerPoly k a).eval 1) := by
    rw [show -(p : ℤ) * (k + 1)! * ((a ! : ℤ) * (fullLayerPoly k a).eval 1) -
        -p * (a ! : ℤ) * (fullLayerPoly k (p + a)).eval 1 =
        p * ((a ! : ℤ) * ((fullLayerPoly k (p + a)).eval 1 - (k + 1)! * (fullLayerPoly k a).eval 1)) by ring,
      sq] at h3
    exact (mul_dvd_mul_iff_left (by exact_mod_cast hp.ne_zero)).1 h3
  rcases (Nat.prime_iff_prime_int.1 hp).dvd_or_dvd h4 with h5 | h5
  · exact absurd (hp.dvd_factorial.1 (Int.natCast_dvd_natCast.1 h5)) (by omega)
  · exact (Int.modEq_iff_dvd.2 h5).symm

/-- `A_k(k + 1, 1) = 0` for `k ≥ 1`: the identity and `k` arc-disjoint derangements of `Fin (k + 1)` fill the
all-ones matrix, whose determinant is `0`. -/
theorem fullLayer_eval_one_succ (hk : 1 ≤ k) : (fullLayerPoly k (k + 1)).eval 1 = 0 := by
  rw [fullLayerPoly_eval]
  refine sum_eq_zero fun σ hσ => ?_
  rw [mem_filter] at hσ
  have hrow : ∀ v w, layerMatrix (1 : ℤ) σ v w = 1 := by
    intro v w
    rw [fl_layerMatrix_one_apply hσ.2, ite_eq_left]
    exact (Finite.injective_iff_surjective.1 ((fl_cons_rowInj_iff σ).2 hσ.2 v)) w
  have h01 : (0 : Fin (k + 1)) ≠ 1 := by
    rw [Ne, Fin.ext_iff, Fin.val_zero, Fin.val_one', Nat.mod_eq_of_lt (by omega)]
    omega
  rw [Matrix.det_zero_of_row_eq h01 (funext fun w => by rw [hrow, hrow]), mul_zero]

end Layers

/-- **Theorem 7.5.** Let `m ≥ 1` be odd, `k = m - 1`, `p` a prime and `0 ≤ a < p`. Then
`A_k(p + a, 1) ≡ m! A_k(a, 1) (mod p)`. -/
theorem fullLayer_congruence {m p a : ℕ} (hodd : Odd m) (hp : p.Prime) (ha : a < p) :
    (fullLayerPoly (m - 1) (p + a)).eval 1 ≡ (m ! : ℤ) * (fullLayerPoly (m - 1) a).eval 1 [ZMOD p] := by
  obtain ⟨j, rfl⟩ := hodd
  have h := fullLayer_add_prime_modEq (k := 2 * j) (even_two_mul j) hp ha
  rwa [Nat.add_sub_cancel]

/-- **Theorem 7.5, second statement.** Let `m` be odd with `3 ≤ m < p`, `k = m - 1` and `p` a prime. Then
`p ∣ A_k(p + m, 1)`, since `A_k(m, 1) = 0`. -/
theorem prime_dvd_fullLayer {m p : ℕ} (hm : 3 ≤ m) (hodd : Odd m) (hp : p.Prime) (hmp : m < p) :
    (p : ℤ) ∣ (fullLayerPoly (m - 1) (p + m)).eval 1 := by
  have h := fullLayer_congruence hodd hp hmp
  have h0 : (fullLayerPoly (m - 1) m).eval 1 = 0 := by
    have := fullLayer_eval_one_succ (k := m - 1) (by omega)
    rwa [show m - 1 + 1 = m by omega] at this
  rw [h0, mul_zero] at h
  exact Int.modEq_zero_iff_dvd.1 h

end AlonTarsiOrders
