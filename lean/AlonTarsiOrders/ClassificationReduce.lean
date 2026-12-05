/-
Copyright (c) 2026 Nils Juenemann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Nils Juenemann
-/
import AlonTarsiOrders.ClassificationWeights

/-!
# First reduction of the Leibniz sum (Theorem 5.5, Section 5.3, Step 3)

In the Leibniz sum `∑_{E, π, B_σ, K} (-1)^{|E|} sign π ∏_v c_v Λ_W(E ∪ π|_{B_σ}) Λ_W(E ∪ π|_{S_π \ B_σ})`
(`leibnizSum`, equal to `S_n` by `pairSum_eq_leibnizSum`), an arc of `E` with an end in the support `S_π` of `π`
must be a `π`-arc: otherwise one of the two arc sets has two arcs leaving or entering a vertex, and its sum
`Λ_W` vanishes. So only `E = π|_D ∪ E_F` contributes, with `D ⊆ S_π` and `E_F` a set of arcs between vertices
fixed by `π` (`fixArcs π`). This file proves the resulting form `leibnizSum_eq_reduced`.

The two vanishing arguments are `lambdaSumW_eq_zero_of_out` and `lambdaSumW_eq_zero_of_in`. In addition, this file
proves the sign-reversing involution `lambdaSumW_eq_zero_of_two_ends`: `Λ_W(P) = 0` whenever two distinct vertices
are entered by an arc of `P` and left by none (two path ends); it gives the vanishing for `q ≥ 2` paths without a
decomposition of `P` into lists.
-/

namespace AlonTarsiOrders

open Finset Equiv

section General

variable {V : Type*} [Fintype V] [DecidableEq V] {R : Type*} [CommRing R]

/-- The arcs `(u, w)`, `u ≠ w`, between two vertices fixed by `π`. -/
def fixArcs (π : Perm V) : Finset (V × V) :=
  offDiagArcs.filter fun e => π e.1 = e.1 ∧ π e.2 = e.2

omit [Fintype V] in
theorem permArcsOn_union (π : Perm V) (A B : Finset V) :
    permArcsOn π (A ∪ B) = permArcsOn π A ∪ permArcsOn π B := by
  simp [permArcsOn, Finset.image_union]

omit [Fintype V] in
theorem mem_permArcsOn {π : Perm V} {B : Finset V} {e : V × V} :
    e ∈ permArcsOn π B ↔ e.1 ∈ B ∧ π e.1 = e.2 := by
  obtain ⟨u, w⟩ := e
  simp only [permArcsOn, Finset.mem_image, Prod.mk.injEq]
  constructor
  · rintro ⟨v, hv, rfl, rfl⟩; exact ⟨hv, rfl⟩
  · rintro ⟨hu, hw⟩; exact ⟨u, hu, rfl, hw⟩

omit [Fintype V] in
theorem card_permArcsOn (π : Perm V) (B : Finset V) : #(permArcsOn π B) = #B :=
  Finset.card_image_of_injective _ fun _ _ h => (Prod.mk.inj h).1

/-- **Two path ends.** If two distinct vertices `e₁, e₂` are entered by an arc of `P` and left by no arc of `P`,
then `Λ_W(P) = 0`: `σ ↦ σ * swap e₁ e₂` is a sign-reversing involution on the permutations containing `P` that
preserves the sets of moved vertices. -/
theorem lambdaSumW_eq_zero_of_two_ends (w₀ w₁ : V → R) (P : Finset (V × V)) {e₁ e₂ p₁ p₂ : V}
    (hne : e₁ ≠ e₂) (h₁ : (p₁, e₁) ∈ P) (h₂ : (p₂, e₂) ∈ P)
    (ho₁ : ∀ w, (e₁, w) ∉ P) (ho₂ : ∀ w, (e₂, w) ∉ P) : lambdaSumW w₀ w₁ P = 0 := by
  classical
  unfold lambdaSumW
  refine Finset.sum_involution (fun σ _ => σ * swap e₁ e₂) ?_ ?_ ?_ ?_
  · intro σ _
    by_cases hσ : ContainsArcs σ P
    · have hσ' : ContainsArcs (σ * swap e₁ e₂) P := by
        intro p hp
        have hp1 : p.1 ≠ e₁ := fun h => ho₁ p.2 (h ▸ hp)
        have hp2 : p.1 ≠ e₂ := fun h => ho₂ p.2 (h ▸ hp)
        simp [swap_apply_of_ne_of_ne hp1 hp2, hσ p hp]
      rw [ite_eq_left hσ, ite_eq_left hσ']
      -- the supports agree and the number of cycles changes parity
      have hm₁ : σ e₂ ≠ e₁ := by
        intro h
        have : σ p₁ = e₁ := hσ _ h₁
        have hp : p₁ = e₂ := σ.injective (this.trans h.symm)
        exact ho₂ e₁ (hp ▸ h₁)
      have hm₂ : σ e₁ ≠ e₂ := by
        intro h
        have : σ p₂ = e₂ := hσ _ h₂
        have hp : p₂ = e₁ := σ.injective (this.trans h.symm)
        exact ho₁ e₂ (hp ▸ h₂)
      have hs₁ : σ e₁ ≠ e₁ := by
        intro h
        have : σ p₁ = e₁ := hσ _ h₁
        have hp : p₁ = e₁ := σ.injective (this.trans h.symm)
        exact ho₁ e₁ (hp ▸ h₁)
      have hs₂ : σ e₂ ≠ e₂ := by
        intro h
        have : σ p₂ = e₂ := hσ _ h₂
        have hp : p₂ = e₂ := σ.injective (this.trans h.symm)
        exact ho₂ e₂ (hp ▸ h₂)
      have hsupp : (σ * swap e₁ e₂).support = σ.support := by
        ext v
        simp only [Perm.mem_support, Perm.coe_mul, Function.comp_apply]
        by_cases hv1 : v = e₁
        · subst hv1; simp [swap_apply_left, hs₁, hm₁]
        · by_cases hv2 : v = e₂
          · subst hv2; simp [swap_apply_right, hs₂, hm₂]
          · simp [swap_apply_of_ne_of_ne hv1 hv2]
      have hsign : (-1 : R) ^ (σ * swap e₁ e₂).cycleType.card = -(-1) ^ σ.cycleType.card := by
        have h1 := Perm.sign_of_cycleType (σ * swap e₁ e₂)
        have h2 := Perm.sign_of_cycleType σ
        rw [Perm.sign_mul, Perm.sign_swap hne, Perm.sum_cycleType, hsupp] at h1
        rw [Perm.sum_cycleType] at h2
        rw [h2] at h1
        have h4 := congrArg (fun u : ℤˣ => ((u : ℤ) : R)) h1
        simp only [Units.val_mul, Units.val_pow_eq_pow_val, Units.val_neg, Units.val_one, Int.cast_mul,
          Int.cast_pow, Int.cast_neg, Int.cast_one, pow_add] at h4
        have h5 : ((-1 : R) ^ σ.support.card) ^ 2 = 1 := by
          rw [← pow_mul]; exact Even.neg_one_pow ⟨σ.support.card, by ring⟩
        linear_combination (-(-1 : R) ^ σ.support.card) * h4 +
          (-((-1 : R) ^ σ.cycleType.card + (-1) ^ (σ * swap e₁ e₂).cycleType.card)) * h5
      rw [hsign, hsupp]
      ring
    · have hσ' : ¬ ContainsArcs (σ * swap e₁ e₂) P := by
        intro h'
        apply hσ
        intro p hp
        have hp1 : p.1 ≠ e₁ := fun h => ho₁ p.2 (h ▸ hp)
        have hp2 : p.1 ≠ e₂ := fun h => ho₂ p.2 (h ▸ hp)
        have := h' p hp
        simpa [swap_apply_of_ne_of_ne hp1 hp2] using this
      rw [ite_eq_right hσ, ite_eq_right hσ', add_zero]
  · intro σ _ _ h
    have : swap e₁ e₂ = 1 := by
      have := congrArg (σ⁻¹ * ·) h
      simpa using this
    exact hne (swap_eq_one_iff.mp this)
  · intro σ _; exact Finset.mem_univ _
  · intro σ _; simp [mul_assoc]

/-- An arc of `E` with an end in the support of `π` that is not a `π`-arc makes one of the two sums vanish. -/
theorem lambdaSumW_mul_eq_zero_of_bad (w₀ w₁ : V → R) (π : Perm V) (B : Finset V) (E : Finset (V × V))
    {e : V × V} (he : e ∈ E) (hS : e.1 ∈ π.support ∨ e.2 ∈ π.support) (hπ : π e.1 ≠ e.2) :
    lambdaSumW w₀ w₁ (E ∪ permArcsOn π B) * lambdaSumW w₀ w₁ (E ∪ permArcsOn π (π.support \ B)) = 0 := by
  obtain ⟨u, w⟩ := e
  simp only at hS hπ
  rcases hS with hu | hw
  · by_cases huB : u ∈ B
    · rw [lambdaSumW_eq_zero_of_out w₀ w₁ _ (Finset.mem_union_left _ he)
        (Finset.mem_union_right _ (mem_permArcsOn.mpr ⟨huB, rfl⟩)) (Ne.symm hπ), zero_mul]
    · rw [lambdaSumW_eq_zero_of_out w₀ w₁ _ (Finset.mem_union_left _ he)
        (Finset.mem_union_right _ (mem_permArcsOn.mpr ⟨Finset.mem_sdiff.mpr ⟨hu, huB⟩, rfl⟩))
        (Ne.symm hπ), mul_zero]
  · set p := π⁻¹ w with hp
    have hpw : π p = w := by simp [hp]
    have hpS : p ∈ π.support := by
      rw [Perm.mem_support] at hw ⊢
      intro h; apply hw; rw [← hpw, h]; exact h
    have hup : u ≠ p := fun h => hπ (h ▸ hpw)
    by_cases hpB : p ∈ B
    · rw [lambdaSumW_eq_zero_of_in w₀ w₁ _ (Finset.mem_union_left _ he)
        (Finset.mem_union_right _ (mem_permArcsOn.mpr ⟨hpB, hpw⟩)) hup, zero_mul]
    · rw [lambdaSumW_eq_zero_of_in w₀ w₁ _ (Finset.mem_union_left _ he)
        (Finset.mem_union_right _ (mem_permArcsOn.mpr ⟨Finset.mem_sdiff.mpr ⟨hpS, hpB⟩, hpw⟩)) hup,
        mul_zero]

/-- **Reduction of the common arcs.** For fixed `π` and `B ⊆ S_π`, only the sets `E = π|_D ∪ E_F` with
`D ⊆ S_π` and `E_F ⊆ fixArcs π` contribute to `∑_E (-1)^{|E|} Λ_W(E ∪ π|_B) Λ_W(E ∪ π|_{S_π \ B})`. -/
theorem sum_commonArcs_reduce (w₀ w₁ : V → R) (π : Perm V) (B : Finset V) :
    ∑ E ∈ (offDiagArcs : Finset (V × V)).powerset, (-1) ^ #E *
        (lambdaSumW w₀ w₁ (E ∪ permArcsOn π B) * lambdaSumW w₀ w₁ (E ∪ permArcsOn π (π.support \ B))) =
      ∑ D ∈ π.support.powerset, ∑ EF ∈ (fixArcs π).powerset, (-1) ^ (#D + #EF) *
        (lambdaSumW w₀ w₁ (permArcsOn π (B ∪ D) ∪ EF) *
          lambdaSumW w₀ w₁ (permArcsOn π ((π.support \ B) ∪ D) ∪ EF)) := by
  classical
  set S := π.support with hS
  let Good : Finset (V × V) → Prop := fun E => ∀ e ∈ E, (e.1 ∈ S ∨ e.2 ∈ S) → π e.1 = e.2
  rw [← Finset.sum_filter_of_ne (p := Good) (fun E _ hE => by
    by_contra hG
    simp only [Good, not_forall] at hG
    obtain ⟨e, he, hSe, hπe⟩ := hG
    exact hE (by rw [lambdaSumW_mul_eq_zero_of_bad w₀ w₁ π B E he hSe hπe, mul_zero]))]
  rw [← Finset.sum_product' (f := fun D EF => (-1) ^ (#D + #EF) *
    (lambdaSumW w₀ w₁ (permArcsOn π (B ∪ D) ∪ EF) *
      lambdaSumW w₀ w₁ (permArcsOn π ((π.support \ B) ∪ D) ∪ EF)))]
  have hfixS : ∀ e ∈ fixArcs π, e.1 ∉ S ∧ e.2 ∉ S := by
    intro e he
    simp only [fixArcs, Finset.mem_filter] at he
    exact ⟨Perm.notMem_support.mpr he.2.1, Perm.notMem_support.mpr he.2.2⟩
  symm
  refine Finset.sum_nbij' (fun p => permArcsOn π p.1 ∪ p.2)
    (fun E => ((E.filter fun e => e.1 ∈ S).image Prod.fst, E.filter fun e => e.1 ∉ S)) ?_ ?_ ?_ ?_ ?_
  · intro p hp
    simp only [Finset.mem_product, Finset.mem_powerset] at hp
    simp only [Finset.mem_filter, Finset.mem_powerset]
    refine ⟨Finset.union_subset ?_ ?_, ?_⟩
    · intro e he
      rw [mem_permArcsOn] at he
      rw [mem_offDiagArcs, ← he.2]
      exact Ne.symm (Perm.mem_support.mp (hp.1 he.1))
    · exact hp.2.trans (Finset.filter_subset _ _)
    · intro e he hSe
      rcases Finset.mem_union.mp he with he | he
      · exact (mem_permArcsOn.mp he).2
      · have := hfixS e (hp.2 he)
        tauto
  · intro E hE
    simp only [Finset.mem_filter, Finset.mem_powerset] at hE
    simp only [Finset.mem_product, Finset.mem_powerset]
    refine ⟨?_, ?_⟩
    · intro v hv
      obtain ⟨e, he, rfl⟩ := Finset.mem_image.mp hv
      exact (Finset.mem_filter.mp he).2
    · intro e he
      obtain ⟨heE, heS⟩ := Finset.mem_filter.mp he
      have hoff := mem_offDiagArcs.mp (hE.1 heE)
      have h1 : π e.1 = e.1 := Perm.notMem_support.mp heS
      have h2 : e.2 ∉ S := fun h2 => hoff (h1.symm.trans (hE.2 e heE (Or.inr h2)))
      simp only [fixArcs, Finset.mem_filter]
      exact ⟨hE.1 heE, h1, Perm.notMem_support.mp h2⟩
  · intro p hp
    simp only [Finset.mem_product, Finset.mem_powerset] at hp
    ext1
    · ext v
      simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_union, mem_permArcsOn]
      constructor
      · rintro ⟨e, ⟨he | he, heS⟩, rfl⟩
        · exact he.1
        · exact absurd heS (hfixS e (hp.2 he)).1
      · intro hv
        exact ⟨(v, π v), ⟨Or.inl ⟨hv, rfl⟩, hp.1 hv⟩, rfl⟩
    · ext e
      simp only [Finset.mem_filter, Finset.mem_union, mem_permArcsOn]
      constructor
      · rintro ⟨he | he, heS⟩
        · exact absurd (hp.1 he.1) heS
        · exact he
      · intro he
        exact ⟨Or.inr he, (hfixS e (hp.2 he)).1⟩
  · intro E hE
    simp only [Finset.mem_filter, Finset.mem_powerset] at hE
    ext e
    simp only [Finset.mem_union, mem_permArcsOn, Finset.mem_image, Finset.mem_filter]
    constructor
    · rintro (⟨⟨e', ⟨he', he'S⟩, he'1⟩, he2⟩ | ⟨he, _⟩)
      · have := hE.2 e' he' (Or.inl he'S)
        have he_eq : e = e' := by
          obtain ⟨a, b⟩ := e; obtain ⟨a', b'⟩ := e'
          simp only at he'1 he2 this ⊢
          subst he'1; rw [← he2, this]
        rw [he_eq]; exact he'
      · exact he
    · intro he
      by_cases heS : e.1 ∈ S
      · exact Or.inl ⟨⟨e, ⟨he, heS⟩, rfl⟩, hE.2 e he (Or.inl heS)⟩
      · exact Or.inr ⟨he, heS⟩
  · intro p hp
    simp only [Finset.mem_product, Finset.mem_powerset] at hp
    have hdisj : Disjoint (permArcsOn π p.1) p.2 := by
      rw [Finset.disjoint_left]
      intro e he he'
      exact (hfixS e (hp.2 he')).1 (hp.1 (mem_permArcsOn.mp he).1)
    rw [Finset.card_union_of_disjoint hdisj, card_permArcsOn, Finset.union_comm _ (permArcsOn π B),
      ← Finset.union_assoc, ← permArcsOn_union, Finset.union_comm _ (permArcsOn π (π.support \ B)),
      ← Finset.union_assoc, ← permArcsOn_union]

end General

section Leibniz

variable {n : ℕ}

/-- The Leibniz sum `∑_{E, π, B_σ, K} (-1)^{|E|} sign π ∏_v c_v Λ_W(E ∪ π|_{B_σ}) Λ_W(E ∪ π|_{S_π \ B_σ})`, equal
to `S_n` by `pairSum_eq_leibnizSum`. -/
noncomputable def leibnizSum (n : ℕ) : ℚ :=
  ∑ E ∈ (offDiagArcs : Finset (Fin n × Fin n)).powerset, ∑ π : Perm (Fin n),
    ∑ Bσ ∈ π.support.powerset, ∑ K ∈ (univ : Finset (Fin n)).powerset,
      (-1) ^ #E * ((Perm.sign π : ℤ) : ℚ) * (∏ v, if v ∈ K then leibKappa n π v else leibP n π v) *
        lambdaSumW (leibW₀ K) (leibW₁ n π K) (E ∪ permArcsOn π Bσ) *
        lambdaSumW (leibW₀ K) (leibW₁ n π K) (E ∪ permArcsOn π (π.support \ Bσ))

/-- **Reduced form of the Leibniz sum**: the common arcs are `π|_D` (`D ⊆ S_π`) and arcs `E_F` between fixed
points of `π`, so that `P_σ = π|_{B_σ ∪ D} ∪ E_F` and `P_τ = π|_{(S_π \ B_σ) ∪ D} ∪ E_F`. -/
theorem leibnizSum_eq_reduced (n : ℕ) :
    leibnizSum n = ∑ π : Perm (Fin n), ∑ Bσ ∈ π.support.powerset, ∑ K ∈ (univ : Finset (Fin n)).powerset,
      ∑ D ∈ π.support.powerset, ∑ EF ∈ (fixArcs π).powerset,
        (-1) ^ (#D + #EF) * ((Perm.sign π : ℤ) : ℚ) *
          (∏ v, if v ∈ K then leibKappa n π v else leibP n π v) *
          lambdaSumW (leibW₀ K) (leibW₁ n π K) (permArcsOn π (Bσ ∪ D) ∪ EF) *
          lambdaSumW (leibW₀ K) (leibW₁ n π K) (permArcsOn π ((π.support \ Bσ) ∪ D) ∪ EF) := by
  unfold leibnizSum
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun π _ => ?_
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun Bσ _ => ?_
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun K _ => ?_
  have h := sum_commonArcs_reduce (leibW₀ K) (leibW₁ n π K) π Bσ
  set c : ℚ := ((Perm.sign π : ℤ) : ℚ) * (∏ v, if v ∈ K then leibKappa n π v else leibP n π v)
  calc _ = c * ∑ E ∈ (offDiagArcs : Finset (Fin n × Fin n)).powerset, (-1) ^ #E *
        (lambdaSumW (leibW₀ K) (leibW₁ n π K) (E ∪ permArcsOn π Bσ) *
          lambdaSumW (leibW₀ K) (leibW₁ n π K) (E ∪ permArcsOn π (π.support \ Bσ))) := by
        rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun E _ => by ring
    _ = _ := by
        rw [h, Finset.mul_sum]
        refine Finset.sum_congr rfl fun D _ => ?_
        rw [Finset.mul_sum]
        exact Finset.sum_congr rfl fun EF _ => by ring

end Leibniz

end AlonTarsiOrders
