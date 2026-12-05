/-
Copyright (c) 2026 Nils Juenemann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Nils Juenemann
-/
import AlonTarsiOrders.ClassificationReduce

/-!
# Lemma 5.4 for restrictions of a permutation

In the Leibniz route to Theorem 5.5 (Section 5.4 of the paper), the prescribed arc sets are restrictions
`θ|_A = {(v, θ v) : v ∈ A}` of a permutation `θ` to a set `A ⊆ supp θ` (`permArcsOn θ A`). This file evaluates the
weighted sign-cancellation sum `Λ_W(θ|_A)` (`lambdaSumW`) without a decomposition into lists:

* `lambdaSumW_restrict_invariant`: a `θ`-invariant set `C ⊆ A` of complete cycles is removed at the cost of the
  factor `(-1)^{c} ∏_{v ∈ C} w₁ v` (`c` the number of cycles of `θ` on `C`), via the bijection
  `σ ↦ σ θ_C⁻¹` onto the permutations fixing `C`.
-/

namespace AlonTarsiOrders

open Finset Equiv

variable {V : Type*} [Fintype V] [DecidableEq V] {R : Type*} [CommRing R]

/-- The permutation that agrees with `θ` on the `θ`-invariant set `C` and fixes all other vertices. -/
def restrictPerm (θ : Perm V) (C : Finset V) (hC : ∀ v, θ v ∈ C ↔ v ∈ C) : Perm V :=
  Perm.ofSubtype (θ.subtypePerm hC)

omit [Fintype V] in
theorem restrictPerm_apply_of_mem {θ : Perm V} {C : Finset V} (hC : ∀ v, θ v ∈ C ↔ v ∈ C) {v : V}
    (hv : v ∈ C) : restrictPerm θ C hC v = θ v := by
  simp [restrictPerm, Perm.ofSubtype_apply_of_mem _ hv]

omit [Fintype V] in
theorem restrictPerm_apply_of_notMem {θ : Perm V} {C : Finset V} (hC : ∀ v, θ v ∈ C ↔ v ∈ C) {v : V}
    (hv : v ∉ C) : restrictPerm θ C hC v = v := by
  simp [restrictPerm, Perm.ofSubtype_apply_of_not_mem _ hv]

/-- **Removing complete cycles.** If `C ⊆ supp θ` is `θ`-invariant and the arcs of `Q` do not leave `C`, then
`Λ_W(θ|_C ∪ Q) = (-1)^{c} ∏_{v ∈ C} w₁ v · Λ_W'(Q)`, where `c` is the number of cycles of `θ` on `C` and the
weights `w'` are `w₀' = 1`, `w₁' = 0` on `C` (the vertices of `C` become forced fixed points). -/
theorem lambdaSumW_restrict_invariant (w₀ w₁ : V → R) (θ : Perm V) (C : Finset V)
    (hC : ∀ v, θ v ∈ C ↔ v ∈ C) (hCs : C ⊆ θ.support) (Q : Finset (V × V)) (hQ : ∀ e ∈ Q, e.1 ∉ C) :
    lambdaSumW w₀ w₁ (permArcsOn θ C ∪ Q) =
      (-1) ^ (restrictPerm θ C hC).cycleType.card * (∏ v ∈ C, w₁ v) *
        lambdaSumW (fun v => if v ∈ C then 1 else w₀ v) (fun v => if v ∈ C then 0 else w₁ v) Q := by
  classical
  set ρ := restrictPerm θ C hC with hρ
  unfold lambdaSumW
  rw [← Equiv.sum_comp (Equiv.mulRight ρ), Finset.mul_sum]
  refine Finset.sum_congr rfl fun σ _ => ?_
  rw [show (Equiv.mulRight ρ) σ = σ * ρ from rfl]
  by_cases hfix : ∀ v ∈ C, σ v = v
  · have hcont : ContainsArcs (σ * ρ) (permArcsOn θ C ∪ Q) ↔ ContainsArcs σ Q := by
      rw [containsArcs_union, containsArcs_permArcsOn]
      have h1 : ∀ v ∈ C, (σ * ρ) v = θ v := by
        intro v hv
        rw [Perm.mul_apply, hρ, restrictPerm_apply_of_mem hC hv, hfix _ ((hC v).mpr hv)]
      have h2 : ContainsArcs (σ * ρ) Q ↔ ContainsArcs σ Q := by
        unfold ContainsArcs
        refine forall₂_congr fun e he => ?_
        rw [Perm.mul_apply, hρ, restrictPerm_apply_of_notMem hC (hQ e he)]
      rw [h2]
      exact ⟨fun h => h.2, fun h => ⟨h1, h⟩⟩
    have hsuppρ : ∀ v, v ∈ ρ.support ↔ v ∈ C := by
      intro v
      rw [Perm.mem_support]
      by_cases hv : v ∈ C
      · rw [hρ, restrictPerm_apply_of_mem hC hv]
        exact ⟨fun _ => hv, fun _ => Perm.mem_support.mp (hCs hv)⟩
      · rw [hρ, restrictPerm_apply_of_notMem hC hv]
        exact ⟨fun h => absurd rfl h, fun h => absurd h hv⟩
    have hdisj : Perm.Disjoint σ ρ := by
      intro v
      by_cases hv : v ∈ C
      · exact Or.inl (hfix v hv)
      · right; rw [hρ, restrictPerm_apply_of_notMem hC hv]
    have hsupp : ∀ v, v ∈ (σ * ρ).support ↔ (v ∈ C ∨ v ∈ σ.support) := by
      intro v
      rw [hdisj.support_mul, Finset.mem_union, hsuppρ]
      tauto
    split_ifs with h1 hQσ hQσ
    · rw [hdisj.cycleType_mul, Multiset.card_add, pow_add]
      have hprod : ∏ v, (if v ∈ (σ * ρ).support then w₁ v else w₀ v) =
          (∏ v ∈ C, w₁ v) * ∏ v, (if v ∈ σ.support then (if v ∈ C then 0 else w₁ v)
            else (if v ∈ C then 1 else w₀ v)) := by
        rw [← Finset.prod_mul_prod_compl C, ← Finset.prod_mul_prod_compl C
          (fun v => if v ∈ σ.support then (if v ∈ C then 0 else w₁ v) else (if v ∈ C then 1 else w₀ v))]
        have e1 : ∏ v ∈ C, (if v ∈ (σ * ρ).support then w₁ v else w₀ v) = ∏ v ∈ C, w₁ v :=
          Finset.prod_congr rfl fun v hv => by rw [ite_eq_left ((hsupp v).mpr (Or.inl hv))]
        have e2 : ∏ v ∈ C, (if v ∈ σ.support then (if v ∈ C then 0 else w₁ v)
            else (if v ∈ C then 1 else w₀ v)) = 1 :=
          Finset.prod_eq_one fun v hv => by
            rw [ite_eq_right (Perm.notMem_support.mpr (hfix v hv)), ite_eq_left hv]
        have e3 : ∏ v ∈ Cᶜ, (if v ∈ (σ * ρ).support then w₁ v else w₀ v) =
            ∏ v ∈ Cᶜ, (if v ∈ σ.support then (if v ∈ C then 0 else w₁ v)
              else (if v ∈ C then 1 else w₀ v)) := by
          refine Finset.prod_congr rfl fun v hv => ?_
          have hvC : v ∉ C := Finset.mem_compl.mp hv
          have : v ∈ (σ * ρ).support ↔ v ∈ σ.support := by rw [hsupp]; tauto
          by_cases hs : v ∈ σ.support
          · rw [ite_eq_left (this.mpr hs), ite_eq_left hs, ite_eq_right hvC]
          · rw [ite_eq_right (fun h => hs (this.mp h)), ite_eq_right hs, ite_eq_right hvC]
        rw [e1, e2, e3, one_mul]
      rw [hprod]
      ring
    · exact absurd (hcont.mp h1) hQσ
    · exact absurd (hcont.mpr hQσ) h1
    · rw [mul_zero]
  · push Not at hfix
    obtain ⟨u, huC, hu⟩ := hfix
    have hcont : ¬ ContainsArcs (σ * ρ) (permArcsOn θ C ∪ Q) := by
      intro h
      have h1 := (containsArcs_permArcsOn.mp (containsArcs_union.mp h).1)
      set v := θ⁻¹ u with hv
      have hθv : θ v = u := by simp [hv]
      have hvC : v ∈ C := (hC v).mp (hθv ▸ huC)
      have := h1 v hvC
      rw [Perm.mul_apply, hρ, restrictPerm_apply_of_mem hC hvC, hθv] at this
      exact hu this
    rw [ite_eq_right hcont]
    split_ifs with hQσ
    · rw [Finset.prod_eq_zero (Finset.mem_univ u)
        (by rw [ite_eq_left (Perm.mem_support.mpr hu)]; simp [huC]), mul_zero, mul_zero]
    · rw [mul_zero]

open Classical in
/-- The vertices of `A` whose whole `θ`-orbit lies in `A` (the complete cycles of `θ` inside `A`). -/
noncomputable def fullCycles (θ : Perm V) (A : Finset V) : Finset V :=
  A.filter fun v => ∀ k : ℕ, (θ ^ k) v ∈ A

/-- The starts of `θ|_A`: vertices of `A` not entered by an arc of `θ|_A`. -/
def restrictStarts (θ : Perm V) (A : Finset V) : Finset V :=
  A \ A.image θ

omit [DecidableEq V] in
theorem fullCycles_invariant (θ : Perm V) (A : Finset V) :
    ∀ v, θ v ∈ fullCycles θ A ↔ v ∈ fullCycles θ A := by
  intro v
  simp only [fullCycles, Finset.mem_filter]
  constructor
  · rintro ⟨-, h⟩
    have hN : (θ ^ orderOf θ) = 1 := pow_orderOf_eq_one θ
    have hpos : 0 < orderOf θ := orderOf_pos θ
    have hv : v ∈ A := by
      have := h (orderOf θ - 1)
      rwa [← Perm.mul_apply, ← pow_succ, Nat.sub_add_cancel hpos, hN, Perm.one_apply] at this
    refine ⟨hv, fun k => ?_⟩
    cases k with
    | zero => simpa using hv
    | succ k => have := h k; rwa [← Perm.mul_apply, ← pow_succ] at this
  · rintro ⟨-, h⟩
    refine ⟨by have := h 1; simpa using this, fun k => ?_⟩
    have := h (k + 1)
    rwa [pow_succ, Perm.mul_apply] at this

omit [Fintype V] [DecidableEq V] in
open Classical in
theorem fullCycles_subset (θ : Perm V) (A : Finset V) : fullCycles θ A ⊆ A :=
  fun _ hv => (Finset.mem_filter.mp hv).1

omit [Fintype V] [DecidableEq V] in
/-- The arcs of the path `[g 0, g 1, …, g k]`. -/
theorem pathArcs_range_map (g : ℕ → V) (k : ℕ) :
    pathArcs ((List.range (k + 1)).map g) = (List.range k).map fun i => (g i, g (i + 1)) := by
  induction k generalizing g with
  | zero => simp [pathArcs]
  | succ k ih =>
    rw [List.range_succ_eq_map, List.map_cons, List.map_map]
    rw [List.range_succ_eq_map, List.map_cons, List.map_map]
    have := ih (g ∘ Nat.succ)
    rw [List.range_succ_eq_map, List.map_cons, List.map_map] at this
    simp only [pathArcs]
    rw [this]
    simp [Function.comp_def]

/-- The mark factor for the weights after removing the complete cycles `C` (`w₀' = 1`, `w₁' = 0` on `C`). -/
theorem markFactor_restrict (w₀ w₁ : V → R) (C W : Finset V) (q : ℕ) :
    markFactor (fun v => if v ∈ C then 1 else w₀ v) (fun v => if v ∈ C then 0 else w₁ v) W q =
      markFactor w₀ w₁ (C ∪ W) q := by
  have hprod : ∀ s : Finset V, ∏ v ∈ s, ((if v ∈ C then (1 : R) else w₀ v) + (if v ∈ C then 0 else w₁ v)) =
      ∏ v ∈ s \ C, (w₀ v + w₁ v) := by
    intro s
    rw [← Finset.prod_filter_mul_prod_filter_not s (fun v => v ∈ C),
      Finset.prod_eq_one (fun v hv => by rw [Finset.mem_filter] at hv; simp [hv.2]), one_mul]
    have : s.filter (fun v => v ∉ C) = s \ C := by ext; simp
    rw [this]
    exact Finset.prod_congr rfl fun v hv => by simp [(Finset.mem_sdiff.mp hv).2]
  have hset : (univ \ W) \ C = univ \ (C ∪ W) := by ext; simp [and_comm]
  unfold markFactor
  split_ifs with h0 h1
  · rw [hprod, hset]
    congr 1
    rw [← Finset.sum_filter_add_sum_filter_not (univ \ W) (fun u => u ∈ C),
      Finset.sum_eq_zero (fun u hu => by rw [Finset.mem_filter] at hu; simp [hu.2]), zero_add]
    have : (univ \ W).filter (fun u => u ∉ C) = univ \ (C ∪ W) := by ext; simp [and_comm]
    rw [this]
    refine Finset.sum_congr rfl fun u hu => ?_
    have huC : u ∉ C := by simp at hu; exact hu.1
    beta_reduce
    rw [ite_eq_right huC, hprod]
    congr 2
    ext v
    simp only [Finset.mem_sdiff, Finset.mem_erase, Finset.mem_univ, Finset.mem_union, true_and]
    tauto
  · rw [hprod, hset]
  · rfl

omit [Fintype V] [DecidableEq V] in
theorem mem_fullCycles {θ : Perm V} {A : Finset V} {v : V} :
    v ∈ fullCycles θ A ↔ v ∈ A ∧ ∀ k : ℕ, (θ ^ k) v ∈ A := by
  classical
  unfold fullCycles
  rw [Finset.mem_filter]

omit [Fintype V] in
/-- A finite set mapped into itself by `θ⁻¹` is `θ`-invariant. -/
theorem image_eq_of_inv_image_subset (θ : Perm V) (X : Finset V) (h : ∀ v ∈ X, θ⁻¹ v ∈ X) :
    ∀ v ∈ X, θ v ∈ X := by
  have hsub : X.image (⇑θ⁻¹) ⊆ X := fun w hw => by
    obtain ⟨v, hv, rfl⟩ := Finset.mem_image.mp hw; exact h v hv
  have heq : X.image (⇑θ⁻¹) = X :=
    Finset.eq_of_subset_of_card_le hsub (by rw [Finset.card_image_of_injective _ θ⁻¹.injective])
  intro v hv
  rw [← heq] at hv
  obtain ⟨w, hw, hwv⟩ := Finset.mem_image.mp hv
  rw [← hwv]
  simpa using hw

/-- **The run of `θ|_A` with one start.** If `s` is the only start of `θ|_A`, then `A` minus its complete cycles is
the run `s, θ s, …, θ^{k-1} s` (`k ≥ 1`), whose end `θ^k s` is not in `A`, and `θ^0 s, …, θ^k s` are distinct. -/
theorem exists_run (θ : Perm V) (A : Finset V) (hA : A ⊆ θ.support) {s : V}
    (hS : restrictStarts θ A = {s}) :
    ∃ k, 1 ≤ k ∧ (θ ^ k) s ∉ A ∧ A \ fullCycles θ A = (Finset.range k).image (fun i => (θ ^ i) s) ∧
      ∀ i ≤ k, ∀ j ≤ k, (θ ^ i) s = (θ ^ j) s → i = j := by
  classical
  have hsS : s ∈ restrictStarts θ A := by rw [hS]; exact Finset.mem_singleton_self s
  simp only [restrictStarts, Finset.mem_sdiff, Finset.mem_image, not_exists, not_and] at hsS
  obtain ⟨hsA, hsθ⟩ := hsS
  have hinv : θ⁻¹ s ∉ A := fun h => hsθ _ h (by simp)
  set N := orderOf θ with hN
  have hNpos : 0 < N := orderOf_pos θ
  have hθN : θ ^ N = 1 := pow_orderOf_eq_one θ
  have hN2 : 2 ≤ N := by
    by_contra h
    have : N = 1 := by omega
    rw [this, pow_one] at hθN
    exact Perm.mem_support.mp (hA hsA) (by rw [hθN]; rfl)
  have hpred : θ ^ (N - 1) = θ⁻¹ := by
    rw [eq_inv_iff_mul_eq_one, ← pow_succ, Nat.sub_add_cancel hNpos, hθN]
  have hex : ∃ j, 1 ≤ j ∧ (θ ^ j) s ∉ A := ⟨N - 1, by omega, by rw [hpred]; exact hinv⟩
  set k := Nat.find hex with hk
  obtain ⟨hk1, hkA⟩ := Nat.find_spec hex
  have hlt : ∀ i < k, (θ ^ i) s ∈ A := by
    intro i hi
    have := Nat.find_min hex hi
    by_cases h0 : i = 0
    · subst h0; simpa using hsA
    · by_contra h; exact this ⟨by omega, h⟩
  -- distinctness
  have hcomm : ∀ i j : ℕ, (θ ^ j) ((θ ^ i) s) = (θ ^ (j + i)) s := by
    intro i j; rw [pow_add, Perm.mul_apply]
  have hinj : ∀ i ≤ k, ∀ j ≤ k, (θ ^ i) s = (θ ^ j) s → i = j := by
    have key : ∀ i j, i < j → j ≤ k → (θ ^ i) s ≠ (θ ^ j) s := by
      intro i j hij hjk heq
      have hm : (θ ^ (j - i)) s = s := by
        have h1 : (θ ^ i) ((θ ^ (j - i)) s) = (θ ^ i) s := by
          rw [hcomm, heq, Nat.add_sub_cancel' hij.le]
        exact (θ ^ i).injective h1
      have hprevA : (θ ^ (j - i - 1)) s ∈ A := hlt _ (by omega)
      have : θ ((θ ^ (j - i - 1)) s) = s := by
        rw [← Perm.mul_apply, ← pow_succ', Nat.sub_add_cancel (by omega : 1 ≤ j - i), hm]
      exact hsθ _ hprevA this
    intro i hi j hj heq
    rcases lt_trichotomy i j with h | h | h
    · exact absurd heq (key i j h hj)
    · exact h
    · exact absurd heq.symm (key j i h hi)
  refine ⟨k, hk1, hkA, ?_, hinj⟩
  set T := (Finset.range k).image (fun i => (θ ^ i) s) with hT
  have hTsub : T ⊆ A \ fullCycles θ A := by
    intro v hv
    obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hv
    rw [Finset.mem_range] at hi
    refine Finset.mem_sdiff.mpr ⟨hlt i hi, fun hc => ?_⟩
    have := (mem_fullCycles.mp hc).2 (k - i)
    rw [hcomm, Nat.sub_add_cancel hi.le] at this
    exact hkA this
  refine Finset.Subset.antisymm ?_ hTsub
  -- the rest `X = (A \ C) \ T` is mapped into itself by `θ⁻¹`, hence `θ`-invariant, hence empty
  set X := (A \ fullCycles θ A) \ T with hX
  have hC := fullCycles_invariant θ A
  have hXinv : ∀ v ∈ X, θ⁻¹ v ∈ X := by
    intro v hv
    simp only [hX, Finset.mem_sdiff] at hv
    obtain ⟨⟨hvA, hvC⟩, hvT⟩ := hv
    have hpA : θ⁻¹ v ∈ A := by
      by_contra hp
      have : v ∈ restrictStarts θ A := by
        simp only [restrictStarts, Finset.mem_sdiff, Finset.mem_image]
        refine ⟨hvA, ?_⟩
        rintro ⟨w, hw, hwv⟩
        apply hp; rw [← hwv]; simpa using hw
      rw [hS, Finset.mem_singleton] at this
      exact hvT (Finset.mem_image.mpr ⟨0, Finset.mem_range.mpr (by omega), by simp [this]⟩)
    have hpC : θ⁻¹ v ∉ fullCycles θ A := fun h => hvC (by
      have := (hC (θ⁻¹ v)).mpr h; simpa using this)
    have hpT : θ⁻¹ v ∉ T := by
      intro h
      obtain ⟨i, hi, hiv⟩ := Finset.mem_image.mp h
      rw [Finset.mem_range] at hi
      have hv' : v = (θ ^ (i + 1)) s := by
        rw [pow_succ', Perm.mul_apply, hiv]; simp
      by_cases hik : i + 1 < k
      · exact hvT (Finset.mem_image.mpr ⟨i + 1, Finset.mem_range.mpr hik, hv'.symm⟩)
      · have : i + 1 = k := by omega
        rw [this] at hv'
        exact hkA (hv' ▸ hvA)
    simp only [hX, Finset.mem_sdiff]
    exact ⟨⟨hpA, hpC⟩, hpT⟩
  have hXθ := image_eq_of_inv_image_subset θ X hXinv
  have hXempty : X = ∅ := by
    by_contra hne
    obtain ⟨v, hv⟩ := Finset.nonempty_iff_ne_empty.mpr hne
    have horb : ∀ m : ℕ, (θ ^ m) v ∈ X := by
      intro m
      induction m with
      | zero => simpa using hv
      | succ m ih => rw [pow_succ', Perm.mul_apply]; exact hXθ _ ih
    have hvC : v ∈ fullCycles θ A := mem_fullCycles.mpr ⟨by
      have := hv; simp only [hX, Finset.mem_sdiff] at this; exact this.1.1,
      fun m => by have := horb m; simp only [hX, Finset.mem_sdiff] at this; exact this.1.1⟩
    have := hv; simp only [hX, Finset.mem_sdiff] at this
    exact this.1.2 hvC
  intro v hv
  by_contra hvT
  have : v ∈ X := Finset.mem_sdiff.mpr ⟨hv, hvT⟩
  rw [hXempty] at this
  exact Finset.notMem_empty v this

/-- Auxiliary form of `lambdaSumW_permArcsOn` with the complete cycles `C` as a variable. -/
theorem lambdaSumW_permArcsOn_aux (w₀ w₁ : V → R) (θ : Perm V) (A : Finset V) (hA : A ⊆ θ.support)
    (C : Finset V) (hCdef : C = fullCycles θ A) (hCinv : ∀ v, θ v ∈ C ↔ v ∈ C) :
    lambdaSumW w₀ w₁ (permArcsOn θ A) =
      (-1) ^ ((restrictPerm θ C hCinv).cycleType.card + #(restrictStarts θ A)) *
        (∏ v ∈ A ∪ A.image θ, w₁ v) * markFactor w₀ w₁ (A ∪ A.image θ) #(restrictStarts θ A) := by
  classical
  set S := restrictStarts θ A with hSdef
  have hCA : C ⊆ A := hCdef ▸ fullCycles_subset θ A
  have hcardE : #(A.image θ \ A) = #S := by
    have h1 := Finset.card_sdiff_add_card_inter (A.image θ) A
    have h2 := Finset.card_sdiff_add_card_inter A (A.image θ)
    rw [Finset.card_image_of_injective _ θ.injective, Finset.inter_comm] at h1
    simp only [hSdef, restrictStarts]
    omega
  rcases Nat.lt_or_ge #S 2 with hlt | hge
  · set Rn := A \ C with hR
    have hAR : A = C ∪ Rn := (Finset.union_sdiff_of_subset hCA).symm
    have hsplit : permArcsOn θ A = permArcsOn θ C ∪ permArcsOn θ Rn := by
      rw [← permArcsOn_union, ← hAR]
    rw [hsplit, lambdaSumW_restrict_invariant w₀ w₁ θ C hCinv (hCA.trans hA) _ (fun e he => by
      rw [mem_permArcsOn] at he; exact (Finset.mem_sdiff.mp he.1).2)]
    have hCθ : ∀ v ∈ C, θ v ∈ C := fun v hv => (hCinv v).mpr hv
    rcases Nat.lt_succ_iff.mp hlt |> Nat.le_one_iff_eq_zero_or_eq_one.mp with h0 | h1
    · -- no start: `A` is a union of complete cycles
      have hS0 : S = ∅ := Finset.card_eq_zero.mp h0
      have hAθ : A ⊆ A.image θ := by
        intro v hv
        by_contra h
        have : v ∈ S := Finset.mem_sdiff.mpr ⟨hv, h⟩
        rw [hS0] at this; exact Finset.notMem_empty v this
      have hθA : A.image θ = A := (Finset.eq_of_subset_of_card_le hAθ
        (by rw [Finset.card_image_of_injective _ θ.injective])).symm
      have hinvA : ∀ v ∈ A, θ v ∈ A := fun v hv => hθA ▸ Finset.mem_image_of_mem θ hv
      have hAC : A ⊆ C := by
        intro v hv
        rw [hCdef]
        refine mem_fullCycles.mpr ⟨hv, fun m => ?_⟩
        induction m with
        | zero => simpa using hv
        | succ m ih => rw [pow_succ', Perm.mul_apply]; exact hinvA _ ih
      have hRe : Rn = ∅ := Finset.sdiff_eq_empty_iff_subset.mpr hAC
      have hCeq : C = A := Finset.Subset.antisymm hCA hAC
      have harc : permArcsOn θ Rn = arcSet ([] : List (List V)) [] := by
        rw [hRe]; simp [permArcsOn, arcSet]
      rw [harc, lambdaSumW_arcSet _ _ [] [] (by simp) (by simp) (by simp)]
      have hvs : vertexSet ([] : List (List V)) [] = ∅ := rfl
      rw [hvs, markFactor_restrict, h0, hθA, Finset.union_self, Finset.union_empty]
      subst hCeq
      simp
    · -- one start: one run
      obtain ⟨s, hs⟩ := Finset.card_eq_one.mp h1
      obtain ⟨k, hk1, hkA, hrun, hinj⟩ := exists_run θ A hA hs
      rw [← hCdef] at hrun
      set L := (List.range (k + 1)).map fun i => (θ ^ i) s with hL
      have hRdef : Rn = (Finset.range k).image fun i => (θ ^ i) s := hrun
      have hLnd : L.Nodup := by
        rw [hL, List.nodup_map_iff_inj_on List.nodup_range]
        intro i hi j hj hij
        rw [List.mem_range] at hi hj
        exact hinj i (by omega) j (by omega) hij
      have harc : permArcsOn θ Rn = arcSet ([] : List (List V)) [L] := by
        ext e
        simp only [arcSet, List.flatMap_nil, List.flatMap_cons, List.flatMap_nil, List.append_nil,
          List.nil_append, List.mem_toFinset, hL, pathArcs_range_map, List.mem_map, List.mem_range,
          mem_permArcsOn, hRdef, Finset.mem_image, Finset.mem_range]
        constructor
        · rintro ⟨⟨i, hi, hie⟩, he2⟩
          refine ⟨i, hi, ?_⟩
          obtain ⟨a, b⟩ := e
          simp only at hie he2
          subst hie
          subst he2
          simp [pow_succ', Perm.mul_apply]
        · rintro ⟨i, hi, rfl⟩
          exact ⟨⟨i, hi, rfl⟩, by simp [pow_succ', Perm.mul_apply]⟩
      have hW : vertexSet ([] : List (List V)) [L] = (Finset.range (k + 1)).image fun i => (θ ^ i) s := by
        ext v; simp [vertexSet, hL]
      rw [harc, lambdaSumW_arcSet _ _ [] [L] (by simp) (by simp [hL]; omega) (by simpa using hLnd), hW,
        markFactor_restrict]
      set W' := (Finset.range (k + 1)).image fun i => (θ ^ i) s with hW'
      have hdisj : Disjoint C W' := by
        rw [Finset.disjoint_left]
        intro v hvC hvW
        obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hvW
        rw [Finset.mem_range] at hi
        by_cases hik : i < k
        · have : (θ ^ i) s ∈ Rn := by rw [hRdef]; exact Finset.mem_image.mpr ⟨i, Finset.mem_range.mpr hik, rfl⟩
          exact (Finset.mem_sdiff.mp this).2 hvC
        · have : i = k := by omega
          subst this
          exact hkA (hCA hvC)
      have hunion : A ∪ A.image θ = C ∪ W' := by
        ext v
        simp only [Finset.mem_union, Finset.mem_image, hW', Finset.mem_range]
        constructor
        · rintro (hv | ⟨w, hw, rfl⟩)
          · by_cases hvC : v ∈ C
            · exact Or.inl hvC
            · have : v ∈ Rn := Finset.mem_sdiff.mpr ⟨hv, hvC⟩
              rw [hRdef, Finset.mem_image] at this
              obtain ⟨i, hi, hiv⟩ := this
              exact Or.inr ⟨i, by rw [Finset.mem_range] at hi; omega, hiv⟩
          · by_cases hwC : w ∈ C
            · exact Or.inl (hCθ w hwC)
            · have : w ∈ Rn := Finset.mem_sdiff.mpr ⟨hw, hwC⟩
              rw [hRdef, Finset.mem_image] at this
              obtain ⟨i, hi, hiw⟩ := this
              rw [Finset.mem_range] at hi
              exact Or.inr ⟨i + 1, by omega, by rw [← hiw, pow_succ', Perm.mul_apply]⟩
        · rintro (hvC | ⟨i, hi, rfl⟩)
          · exact Or.inl (hCA hvC)
          · by_cases hik : i < k
            · left
              have : (θ ^ i) s ∈ Rn := by
                rw [hRdef]; exact Finset.mem_image.mpr ⟨i, Finset.mem_range.mpr hik, rfl⟩
              exact (Finset.mem_sdiff.mp this).1
            · right
              have hi' : i = (k - 1) + 1 := by omega
              refine ⟨(θ ^ (k - 1)) s, ?_, ?_⟩
              · have : (θ ^ (k - 1)) s ∈ Rn := by
                  rw [hRdef]; exact Finset.mem_image.mpr ⟨k - 1, Finset.mem_range.mpr (by omega), rfl⟩
                exact (Finset.mem_sdiff.mp this).1
              · rw [hi', pow_succ', Perm.mul_apply]
      have hprodW : ∏ v ∈ W', (if v ∈ C then (0 : R) else w₁ v) = ∏ v ∈ W', w₁ v :=
        Finset.prod_congr rfl fun v hv => by rw [ite_eq_right (Finset.disjoint_right.mp hdisj hv)]
      rw [hunion, hprodW, Finset.prod_union hdisj, h1]
      simp only [List.length_nil, List.length_cons, List.length_nil, zero_add]
      ring
  · -- two path ends: both sides vanish
    have hB : markFactor w₀ w₁ (A ∪ A.image θ) #S = 0 := by
      unfold markFactor; rw [ite_eq_right (by omega), ite_eq_right (by omega)]
    rw [hB, mul_zero]
    obtain ⟨e₁, he₁, e₂, he₂, hne⟩ := Finset.one_lt_card.mp (by omega : 1 < #(A.image θ \ A))
    obtain ⟨he₁θ, he₁A⟩ := Finset.mem_sdiff.mp he₁
    obtain ⟨he₂θ, he₂A⟩ := Finset.mem_sdiff.mp he₂
    obtain ⟨p₁, hp₁, hp₁e⟩ := Finset.mem_image.mp he₁θ
    obtain ⟨p₂, hp₂, hp₂e⟩ := Finset.mem_image.mp he₂θ
    exact lambdaSumW_eq_zero_of_two_ends w₀ w₁ _ hne (p₁ := p₁) (p₂ := p₂)
      (mem_permArcsOn.mpr ⟨hp₁, hp₁e⟩) (mem_permArcsOn.mpr ⟨hp₂, hp₂e⟩)
      (fun w h => he₁A (mem_permArcsOn.mp h).1) (fun w h => he₂A (mem_permArcsOn.mp h).1)

/-- **Lemma 5.4 for `θ|_A`.** Let `θ` be a permutation and `A ⊆ supp θ`. With `c` the number of cycles of `θ`
contained in `A`, `q` the number of starts of `θ|_A` (vertices of `A` not in `θ(A)`) and `V(P) = A ∪ θ(A)`,
`Λ_W(θ|_A) = (-1)^{c + q} ∏_{v ∈ V(P)} w₁ v · B(q)` (`B = markFactor`, which vanishes for `q ≥ 2`). -/
theorem lambdaSumW_permArcsOn (w₀ w₁ : V → R) (θ : Perm V) (A : Finset V) (hA : A ⊆ θ.support) :
    lambdaSumW w₀ w₁ (permArcsOn θ A) =
      (-1) ^ ((restrictPerm θ (fullCycles θ A) (fullCycles_invariant θ A)).cycleType.card +
          #(restrictStarts θ A)) *
        (∏ v ∈ A ∪ A.image θ, w₁ v) * markFactor w₀ w₁ (A ∪ A.image θ) #(restrictStarts θ A) :=
  lambdaSumW_permArcsOn_aux w₀ w₁ θ A hA _ rfl _

end AlonTarsiOrders
