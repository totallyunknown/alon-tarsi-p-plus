/-
Copyright (c) 2026 Nils Juenemann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Nils Juenemann
-/
import Mathlib

/-!
# Sign cancellation over partial derangements

This file proves Lemma 5.4 of the paper (sign cancellation) for the vertex weights
`w₀ v = [v ∉ K]`, `w₁ v = a^{[v ∉ K]}` (the form with general weights `w₀, w₁` stated in the paper is
`lambdaSumW_arcSet` in `AlonTarsiOrders.ClassificationWeights`; see also `weightedSum_arcSet` below). For an element
`a` of a commutative ring, a set `K` of vertices and a set `P` of arcs forming vertex-disjoint directed cycles and
paths (each path with at least one arc),
`Λ(P, K) = ∑_{σ ⊇ P, K ⊆ S_σ} (-1)^{c(σ)} a^{|S_σ \ K|} = (-1)^{c(P)} a^{|V(P) \ K|} B`,
with `B` depending only on `m₀ = |V \ (V(P) ∪ K)|`, `m_K = |K \ V(P)|` and the number `q` of paths.

## Representation

* A partial derangement `σ` (a fixed-point-free permutation of a subset `S_σ`) is a permutation
  `σ : Equiv.Perm V`, with `S_σ = σ.support` and `c(σ) = σ.cycleType.card`.
* The arc set `P` is given by two lists of lists of vertices: `cycles`, each `[x₀, …, x_k]` with
  `k ≥ 1` standing for `x₀ → x₁ → ⋯ → x_k → x₀`, and `paths`, each `[x₀, …, x_k]` with `k ≥ 1`
  standing for `x₀ → ⋯ → x_k`; all vertices are distinct
  (`(cycles.flatten ++ paths.flatten).Nodup`).
  `arcSet cycles paths : Finset (V × V)` is the arc set, `c(P) = cycles.length`,
  `q = paths.length`, `V(P) = vertexSet cycles paths`.
* `lambdaSum a P K` is `Λ(P, K)` for an arbitrary `P : Finset (V × V)`.

## Proof

Since `sign σ = (-1)^{|S_σ| + c(σ)}`, the summand is `sign σ ∏_v w_v(σ)` with vertex weights
`w_v = α v` if `σ v = v` and `β v` otherwise (`weightedSum`). Prescribed arcs are contracted one at
a time: `σ ↦ σ * swap x y` is a bijection from the permutations with `σ x = y` to those fixing
`y`, changing the sign (`weightedSum_contract`). This removes all cycles and paths at the cost of
explicit factors and modified vertex weights (`weightedSum_cycles`, `weightedSum_paths`). Without
prescribed arcs, expanding `∏_v (β v + (α v - β v) [σ v = v])` and using that the signs of the
permutations of a set with at least two elements cancel gives the determinant-type formula
`∏_v d v + ∑_u β u ∏_{v ≠ u} d v`, `d = α - β` (`weightedSum_true`). Evaluating it gives `B`.

## Main results

* `AlonTarsiOrders.lambdaSum_arcSet`: Lemma 5.4 for the weights above.
* `AlonTarsiOrders.weightedSum_arcSet`: the same for arbitrary vertex weights.
* `AlonTarsiOrders.lambdaSum_empty`: the case `P = ∅`.
* `AlonTarsiOrders.lambdaSum_eq_zero_of_out`, `AlonTarsiOrders.lambdaSum_eq_zero_of_in`:
  `Λ(P, K) = 0` if some vertex has out-degree or in-degree at least `2` in `P`.
-/

namespace AlonTarsiOrders

open Finset Equiv

variable {V : Type*} [Fintype V] [DecidableEq V] {R : Type*} [CommRing R]

/-- The weight of a vertex `v` under a permutation `σ`: `α v` if `σ` fixes `v`, `β v` otherwise. -/
def vertexWeight (α β : V → R) (σ : Perm V) (v : V) : R :=
  if σ v = v then α v else β v

open Classical in
/-- The signed weighted sum `∑ sign σ ∏_v vertexWeight α β σ v` over the permutations
satisfying `C`. -/
noncomputable def weightedSum (α β : V → R) (C : Perm V → Prop) : R :=
  ∑ σ : Perm V, if C σ then ((Perm.sign σ : ℤ) : R) * ∏ v, vertexWeight α β σ v else 0

/-- The signs of the permutations fixing every vertex outside `t` sum to `1` if `t` has at most one
element and to `0` otherwise. -/
theorem sum_sign_fixing (t : Finset V) :
    (∑ σ : Perm V, if (∀ v ∈ univ \ t, σ v = v) then ((Perm.sign σ : ℤ) : R) else 0) =
      if t.card ≤ 1 then 1 else 0 := by
  split_ifs with ht
  · rw [Finset.sum_eq_single (1 : Perm V)]
    · simp
    · intro σ _ hσ
      refine ite_eq_right_iff.mpr fun hfix => (hσ ?_).elim
      ext w
      by_contra hw
      have hw' : σ w ≠ w := hw
      have hwt : w ∈ t := by
        by_contra h
        exact hw' (hfix w (by simp [h]))
      have hσwt : σ w ∈ t := by
        by_contra h
        exact hw' (σ.injective (hfix (σ w) (by simp [h])))
      exact hw' (Finset.card_le_one.mp ht _ hσwt _ hwt)
    · simp
  · obtain ⟨a, ha, b, hb, hab⟩ := Finset.one_lt_card.mp (show 1 < t.card by omega)
    refine Finset.sum_involution (fun σ _ => σ * swap a b) ?_ ?_ (by simp) ?_
    · intro σ _
      have hiff : (∀ v ∈ univ \ t, (σ * swap a b) v = v) ↔ ∀ v ∈ univ \ t, σ v = v := by
        refine forall₂_congr fun v hv => ?_
        have hva : v ≠ a := by rintro rfl; simp [ha] at hv
        have hvb : v ≠ b := by rintro rfl; simp [hb] at hv
        simp [swap_apply_of_ne_of_ne hva hvb]
      by_cases h : ∀ v ∈ univ \ t, σ v = v
      · rw [ite_eq_left h, ite_eq_left (hiff.mpr h)]
        simp [Perm.sign_mul, Perm.sign_swap hab]
      · rw [ite_eq_right h, ite_eq_right (mt hiff.mp h)]
        simp
    · intro σ _ _ h
      have : swap a b = 1 := by simpa using h
      exact hab (swap_eq_one_iff.mp this)
    · intro σ _
      simp [mul_assoc]

/-- A sum over the subsets with at most one element. -/
theorem sum_powerset_card_le_one (g : Finset V → R) :
    (∑ t ∈ (univ : Finset V).powerset, if t.card ≤ 1 then g t else 0) = g ∅ + ∑ u, g {u} := by
  rw [← Finset.sum_filter]
  have hT : (univ : Finset V).powerset.filter (fun t => t.card ≤ 1) =
      insert ∅ ((univ : Finset V).image singleton) := by
    ext t
    simp only [Finset.mem_filter, Finset.mem_powerset, Finset.subset_univ, true_and,
      Finset.mem_insert, Finset.mem_image]
    constructor
    · intro h
      rcases Nat.le_one_iff_eq_zero_or_eq_one.mp h with h0 | h1
      · exact Or.inl (Finset.card_eq_zero.mp h0)
      · obtain ⟨u, rfl⟩ := Finset.card_eq_one.mp h1
        exact Or.inr ⟨u, Finset.mem_univ u, rfl⟩
    · rintro (rfl | ⟨u, -, rfl⟩) <;> simp
  rw [hT, Finset.sum_insert (by simp),
    Finset.sum_image (fun _ _ _ _ h => Finset.singleton_injective h)]

/-- **Determinant form of the case without prescribed arcs.** With `d v = α v - β v`,
`∑_σ sign σ ∏_v vertexWeight α β σ v = ∏_v d v + ∑_u β u ∏_{v ≠ u} d v`. -/
theorem weightedSum_true (α β : V → R) :
    weightedSum α β (fun _ => True) =
      ∏ v, (α v - β v) + ∑ u, β u * ∏ v ∈ univ.erase u, (α v - β v) := by
  classical
  have hw : ∀ σ : Perm V, ∏ v, vertexWeight α β σ v =
      ∑ t ∈ (univ : Finset V).powerset, (∏ v ∈ t, β v) *
        (if ∀ v ∈ univ \ t, σ v = v then ∏ v ∈ univ \ t, (α v - β v) else 0) := by
    intro σ
    have : ∀ v, vertexWeight α β σ v = β v + (if σ v = v then α v - β v else 0) := by
      intro v; unfold vertexWeight; split_ifs <;> ring
    simp_rw [this, Finset.prod_add, Finset.prod_ite_zero]
    exact Finset.sum_congr rfl fun t _ => by congr!
  unfold weightedSum
  simp only [ite_true]
  simp_rw [hw, Finset.mul_sum]
  rw [Finset.sum_comm]
  have key : ∀ t ∈ (univ : Finset V).powerset,
      (∑ σ : Perm V, ((Perm.sign σ : ℤ) : R) * ((∏ v ∈ t, β v) *
        (if ∀ v ∈ univ \ t, σ v = v then ∏ v ∈ univ \ t, (α v - β v) else 0))) =
      if t.card ≤ 1 then (∏ v ∈ t, β v) * (∏ v ∈ univ \ t, (α v - β v)) else 0 := by
    intro t _
    have h1 := sum_sign_fixing (R := R) t
    have h2 : (if t.card ≤ 1 then (∏ v ∈ t, β v) * (∏ v ∈ univ \ t, (α v - β v)) else 0) =
        (∏ v ∈ t, β v) * (∏ v ∈ univ \ t, (α v - β v)) * (if t.card ≤ 1 then 1 else 0) := by
      split_ifs <;> ring
    rw [h2, ← h1, Finset.mul_sum]
    refine Finset.sum_congr rfl fun σ _ => ?_
    split_ifs <;> ring
  rw [Finset.sum_congr rfl key, sum_powerset_card_le_one]
  simp [Finset.sdiff_singleton_eq_erase]

/-- `weightedSum` only depends on the condition up to equivalence. -/
theorem weightedSum_congr (α β : V → R) {C D : Perm V → Prop} (h : ∀ σ, C σ ↔ D σ) :
    weightedSum α β C = weightedSum α β D := by
  have : C = D := funext fun σ => propext (h σ)
  rw [this]

omit [Fintype V] in
/-- Changing the weights of one vertex `x` to `a` (fixed) and `b` (moved). -/
theorem prod_vertexWeight_update (α β : V → R) (σ : Perm V) {x : V} (a b : R) {s : Finset V}
    (hx : x ∈ s) :
    ∏ v ∈ s, vertexWeight (Function.update α x a) (Function.update β x b) σ v =
      (if σ x = x then a else b) * ∏ v ∈ s.erase x, vertexWeight α β σ v := by
  rw [← Finset.mul_prod_erase s _ hx]
  congr 1
  · simp [vertexWeight]
  · refine Finset.prod_congr rfl fun v hv => ?_
    have hvx : v ≠ x := Finset.ne_of_mem_erase hv
    simp [vertexWeight, Function.update_of_ne hvx]

/-- A prescribed fixed point `x` contributes the factor `α x`. -/
theorem weightedSum_fix (α β : V → R) (C : Perm V → Prop) (x : V) :
    weightedSum α β (fun σ => σ x = x ∧ C σ) =
      α x * weightedSum (Function.update α x 1) (Function.update β x 0) C := by
  unfold weightedSum
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun σ _ => ?_
  rw [prod_vertexWeight_update α β σ 1 0 (Finset.mem_univ x)]
  by_cases hx : σ x = x
  · by_cases hC : C σ
    · rw [ite_eq_left ⟨hx, hC⟩, ite_eq_left hC, ← Finset.mul_prod_erase _ _ (Finset.mem_univ x)]
      simp only [vertexWeight, hx, ite_true]
      ring
    · rw [ite_eq_right (fun h => hC h.2), ite_eq_right hC, mul_zero]
  · rw [ite_eq_right (fun h => hx h.1)]
    split_ifs <;> simp

/-- A vertex that every admissible permutation moves contributes the factor `β x`. -/
theorem weightedSum_moved (α β : V → R) (C : Perm V → Prop) (x : V)
    (hC : ∀ σ, C σ → σ x ≠ x) :
    weightedSum α β C =
      β x * weightedSum (Function.update α x 1) (Function.update β x 1) C := by
  unfold weightedSum
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun σ _ => ?_
  rw [prod_vertexWeight_update α β σ 1 1 (Finset.mem_univ x)]
  by_cases h : C σ
  · rw [ite_eq_left h, ite_eq_left h, ← Finset.mul_prod_erase _ _ (Finset.mem_univ x)]
    simp only [vertexWeight, hC σ h, ite_false, ite_self]
    ring
  · rw [ite_eq_right h, ite_eq_right h, mul_zero]

/-- **Contraction of an arc.** The permutations `σ` with `σ x = y` correspond to the permutations
`τ = σ * swap x y` fixing `y`; the sign changes, `x` and `y` are moved by `σ`. -/
theorem weightedSum_contract (α β : V → R) (C : Perm V → Prop) {x y : V} (hxy : x ≠ y) :
    weightedSum α β (fun σ => σ x = y ∧ C σ) =
      -(β x * β y) * weightedSum (Function.update (Function.update α x 1) y 1)
        (Function.update (Function.update β x 1) y 0) (fun τ => C (τ * swap x y)) := by
  unfold weightedSum
  rw [← Equiv.sum_comp (Equiv.mulRight (swap x y)), Finset.mul_sum]
  refine Finset.sum_congr rfl fun τ _ => ?_
  have hτx : (τ * swap x y) x = τ y := by simp
  rw [prod_vertexWeight_update _ _ τ 1 0 (Finset.mem_univ y),
    prod_vertexWeight_update α β τ 1 1 (Finset.mem_erase.mpr ⟨hxy, Finset.mem_univ x⟩)]
  simp only [ite_self, one_mul]
  split_ifs with h1 hC hy hy
  · simp only [coe_mulRight] at h1
    have hy : τ y = y := hτx.symm.trans h1.1
    have hτxy : τ x ≠ y := fun h => hxy (τ.injective (h.trans hy.symm))
    simp only [coe_mulRight]
    rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ y),
      ← Finset.mul_prod_erase _ _ (Finset.mem_erase.mpr ⟨hxy, Finset.mem_univ x⟩)]
    have hrest : ∏ v ∈ (univ.erase y).erase x, vertexWeight α β (τ * swap x y) v =
        ∏ v ∈ (univ.erase y).erase x, vertexWeight α β τ v := by
      refine Finset.prod_congr rfl fun v hv => ?_
      have hvx : v ≠ x := Finset.ne_of_mem_erase hv
      have hvy : v ≠ y := Finset.ne_of_mem_erase (Finset.mem_of_mem_erase hv)
      simp [vertexWeight, swap_apply_of_ne_of_ne hvx hvy]
    rw [hrest]
    have hwy : vertexWeight α β (τ * swap x y) y = β y := by
      simp [vertexWeight, hτxy]
    have hwx : vertexWeight α β (τ * swap x y) x = β x := by
      simp only [vertexWeight, hτx, hy, ite_eq_right hxy.symm]
    rw [hwy, hwx, Perm.sign_mul, Perm.sign_swap hxy]
    push_cast
    ring
  · simp only [coe_mulRight] at h1
    exact absurd (hτx.symm.trans h1.1) hy
  · simp only [coe_mulRight] at h1
    exact absurd h1.2 hC
  · simp only [coe_mulRight] at h1
    exact absurd ⟨hτx.trans ‹τ y = y›, hy⟩ h1
  · simp
  · simp

/-- `ChainTo σ [x₀, …, x_k] e` says that `σ` maps `x₀ ↦ x₁ ↦ ⋯ ↦ x_k ↦ e`. -/
def ChainTo (σ : Perm V) : List V → V → Prop
  | [], _ => True
  | x :: t, e => σ x = t.headD e ∧ ChainTo σ t e

omit [Fintype V] [DecidableEq V] in
/-- `ChainTo σ l e` only depends on the values of `σ` on `l`. -/
theorem chainTo_congr {σ τ : Perm V} {l : List V} (e : V) (h : ∀ w ∈ l, σ w = τ w) :
    ChainTo σ l e ↔ ChainTo τ l e := by
  induction l with
  | nil => simp [ChainTo]
  | cons x t ih =>
    simp only [ChainTo]
    rw [h x (by simp), ih (fun w hw => h w (by simp [hw]))]

omit [Fintype V] in
/-- Contracting the first arc `x → y` of a chain. -/
theorem chainTo_swap {τ : Perm V} {x y : V} {t : List V} (e : V) (hx : x ∉ t) (hy : y ∉ t) :
    ChainTo (τ * swap x y) (y :: t) e ↔ ChainTo τ (x :: t) e := by
  simp only [ChainTo]
  rw [chainTo_congr e (σ := τ * swap x y) (τ := τ) (fun w hw => by
    have hwx : w ≠ x := fun h => hx (h ▸ hw)
    have hwy : w ≠ y := fun h => hy (h ▸ hw)
    simp [swap_apply_of_ne_of_ne hwx hwy])]
  simp

/-- Contracting the arcs `x → y` of a chain one by one, with `x` of weight `1`. -/
theorem weightedSum_chain_tail (x e : V) (t : List V) (α β : V → R) (C : Perm V → Prop)
    (hα : α x = 1) (hβ : β x = 1) (hxt : x ∉ t) (hnd : t.Nodup)
    (hC : ∀ σ, ∀ y ∈ t, (C (σ * swap x y) ↔ C σ)) :
    weightedSum α β (fun σ => ChainTo σ (x :: t) e ∧ C σ) =
      (-1) ^ t.length * (t.map β).prod *
        weightedSum (fun v => if v ∈ t then 1 else α v) (fun v => if v ∈ t then 0 else β v)
          (fun σ => σ x = e ∧ C σ) := by
  induction t generalizing α β with
  | nil =>
    simp only [List.length_nil, pow_zero, List.map_nil, List.prod_nil, one_mul, List.not_mem_nil,
      ite_false]
    exact weightedSum_congr _ _ (fun σ => by simp [ChainTo])
  | cons y t ih =>
    have hxy : x ≠ y := fun h => hxt (h ▸ List.mem_cons_self)
    have hxt' : x ∉ t := fun h => hxt (List.mem_cons_of_mem _ h)
    have hyt : y ∉ t := (List.nodup_cons.mp hnd).1
    have hnd' : t.Nodup := (List.nodup_cons.mp hnd).2
    rw [weightedSum_congr α β (D := fun σ => σ x = y ∧ (ChainTo σ (y :: t) e ∧ C σ))
      (fun σ => by simp [ChainTo, and_assoc]), weightedSum_contract _ _ _ hxy,
      weightedSum_congr _ _ (D := fun τ => ChainTo τ (x :: t) e ∧ C τ)
        (fun τ => by rw [chainTo_swap e hxt' hyt, hC τ y List.mem_cons_self]),
      ih _ _ (by simp [hxy]) (by simp [hxy]) hxt' hnd'
        (fun σ z hz => hC σ z (List.mem_cons_of_mem _ hz))]
    have hmap : t.map (Function.update (Function.update β x 1) y 0) = t.map β :=
      List.map_congr_left (fun v hv => by
        rw [Function.update_of_ne (by rintro rfl; exact hyt hv),
          Function.update_of_ne (by rintro rfl; exact hxt' hv)])
    have hA : (fun v => if v ∈ t then 1 else Function.update (Function.update α x 1) y 1 v) =
        (fun v => if v ∈ y :: t then 1 else α v) := by
      funext v
      by_cases hvy : v = y
      · subst hvy; simp
      · by_cases hvx : v = x
        · subst hvx; simp [hxt', hα, hvy]
        · simp [hvy, hvx]
    have hB : (fun v => if v ∈ t then 0 else Function.update (Function.update β x 1) y 0 v) =
        (fun v => if v ∈ y :: t then 0 else β v) := by
      funext v
      by_cases hvy : v = y
      · subst hvy; simp
      · by_cases hvx : v = x
        · subst hvx; simp [hxt', hβ, hvy]
        · simp [hvy, hvx]
    rw [hmap, hA, hB, hβ]
    simp only [List.length_cons, List.map_cons, List.prod_cons, pow_succ]
    ring

omit [Fintype V] in
/-- A condition not depending on the values on `L` is invariant under swaps inside `L`. -/
theorem swap_invariant_of_congr (L : List V) (C : Perm V → Prop)
    (hC : ∀ σ τ : Perm V, (∀ v, v ∉ L → σ v = τ v) → (C σ ↔ C τ)) {u w : V} (hu : u ∈ L)
    (hw : w ∈ L) (σ : Perm V) : C (σ * swap u w) ↔ C σ :=
  hC _ _ fun v hv => by
    have hvu : v ≠ u := by rintro rfl; exact hv hu
    have hvw : v ≠ w := by rintro rfl; exact hv hw
    simp [swap_apply_of_ne_of_ne hvu hvw]

/-- **Removing a prescribed cycle** `x → x₁ → ⋯ → x_k → x` (`t = [x₁, …, x_k]` nonempty). -/
theorem weightedSum_cycle (x : V) (t : List V) (α β : V → R) (C : Perm V → Prop) (ht : t ≠ [])
    (hnd : (x :: t).Nodup)
    (hC : ∀ σ τ : Perm V, (∀ v, v ∉ x :: t → σ v = τ v) → (C σ ↔ C τ)) :
    weightedSum α β (fun σ => ChainTo σ (x :: t) x ∧ C σ) =
      (-1) ^ t.length * ((x :: t).map β).prod *
        weightedSum (fun v => if v ∈ x :: t then 1 else α v)
          (fun v => if v ∈ x :: t then 0 else β v) C := by
  have hxt : x ∉ t := (List.nodup_cons.mp hnd).1
  have hnd' : t.Nodup := (List.nodup_cons.mp hnd).2
  rw [weightedSum_moved α β _ x (fun σ hσ => by
      obtain ⟨y, t', rfl⟩ := List.exists_cons_of_ne_nil ht
      have h1 : σ x = y := by simpa [ChainTo] using hσ.1.1
      rw [h1]
      rintro rfl
      exact hxt List.mem_cons_self),
    weightedSum_chain_tail x x t _ _ C (by simp) (by simp) hxt hnd'
      (fun σ y hy => swap_invariant_of_congr _ C hC List.mem_cons_self
        (List.mem_cons_of_mem _ hy) σ),
    weightedSum_fix]
  have hmap : t.map (Function.update β x 1) = t.map β :=
    List.map_congr_left (fun v hv => Function.update_of_ne (by rintro rfl; exact hxt hv) _ _)
  have hA : Function.update (fun v => if v ∈ t then 1 else Function.update α x 1 v) x 1 =
      (fun v => if v ∈ x :: t then 1 else α v) := by
    funext v
    by_cases hvx : v = x
    · subst hvx; simp
    · simp [hvx]
  have hB : Function.update (fun v => if v ∈ t then 0 else Function.update β x 1 v) x 0 =
      (fun v => if v ∈ x :: t then 0 else β v) := by
    funext v
    by_cases hvx : v = x
    · subst hvx; simp
    · simp [hvx]
  rw [hmap, hA, hB]
  simp only [hxt, ite_false, Function.update_self, List.map_cons, List.prod_cons]
  ring

/-- **Removing a prescribed path** `x → x₁ → ⋯ → x_k → e` (`t = [x₁, …, x_k]`, possibly empty). The
first vertex `x` keeps weight `1` whether fixed or moved; all other vertices of the path become
forced fixed points of weight `1`. -/
theorem weightedSum_path (x e : V) (t : List V) (α β : V → R) (C : Perm V → Prop)
    (hnd : (x :: t).Nodup) (he : e ∉ x :: t)
    (hC : ∀ σ τ : Perm V, (∀ v, v ∉ e :: x :: t → σ v = τ v) → (C σ ↔ C τ)) :
    weightedSum α β (fun σ => ChainTo σ (x :: t) e ∧ C σ) =
      -((-1) ^ t.length * ((x :: t).map β).prod * β e) *
        weightedSum (fun v => if v ∈ e :: x :: t then 1 else α v)
          (fun v => if v = x then 1 else if v ∈ e :: t then 0 else β v) C := by
  have hxt : x ∉ t := (List.nodup_cons.mp hnd).1
  have hnd' : t.Nodup := (List.nodup_cons.mp hnd).2
  have hex : e ≠ x := fun h => he (h ▸ List.mem_cons_self)
  have het : e ∉ t := fun h => he (List.mem_cons_of_mem _ h)
  rw [weightedSum_moved α β _ x (fun σ hσ => by
      have h1 : σ x = t.headD e := hσ.1.1
      rw [h1]
      cases t with
      | nil => exact hex
      | cons y t' =>
        rintro h
        exact hxt (by simp [← h])),
    weightedSum_chain_tail x e t _ _ C (by simp) (by simp) hxt hnd'
      (fun σ y hy => swap_invariant_of_congr _ C hC (by simp)
        (by simp [hy]) σ),
    weightedSum_contract _ _ _ hex.symm,
    weightedSum_congr _ _ (D := C) (fun τ => swap_invariant_of_congr _ C hC (by simp)
        (by simp) τ)]
  have hmap : t.map (Function.update β x 1) = t.map β :=
    List.map_congr_left (fun v hv => Function.update_of_ne (by rintro rfl; exact hxt hv) _ _)
  have hA : Function.update (Function.update
      (fun v => if v ∈ t then 1 else Function.update α x 1 v) x 1) e 1 =
      (fun v => if v ∈ e :: x :: t then 1 else α v) := by
    funext v
    by_cases hve : v = e
    · subst hve; simp
    · by_cases hvx : v = x
      · subst hvx; simp [Function.update_of_ne hve]
      · simp [hve, hvx]
  have hB : Function.update (Function.update
      (fun v => if v ∈ t then 0 else Function.update β x 1 v) x 1) e 0 =
      (fun v => if v = x then 1 else if v ∈ e :: t then 0 else β v) := by
    funext v
    by_cases hve : v = e
    · subst hve; simp [hex]
    · by_cases hvx : v = x
      · subst hvx; simp [Function.update_of_ne hve]
      · simp [hve, hvx]
  rw [hmap, hA, hB]
  simp only [hxt, het, ite_false, Function.update_self, Function.update_of_ne hex,
    List.map_cons, List.prod_cons]
  ring

/-! ### Paths and cycles given as lists -/

/-- The arcs `(x₀, x₁), (x₁, x₂), …, (x_{k-1}, x_k)` of the path `[x₀, …, x_k]`. -/
def pathArcs : List V → List (V × V)
  | x :: y :: t => (x, y) :: pathArcs (y :: t)
  | _ => []

/-- The arcs `(x₀, x₁), …, (x_{k-1}, x_k), (x_k, x₀)` of the cycle `[x₀, …, x_k]`. -/
def cycleArcs : List V → List (V × V)
  | [] => []
  | x :: t => pathArcs (x :: t ++ [x])

omit [DecidableEq V] [Fintype V] in
theorem chainTo_iff_pathArcs (σ : Perm V) (e : V) (t : List V) (x : V) :
    ChainTo σ (x :: t) e ↔ ∀ p ∈ pathArcs (x :: t ++ [e]), σ p.1 = p.2 := by
  induction t generalizing x with
  | nil => simp [ChainTo, pathArcs]
  | cons y t ih =>
    have h : pathArcs (x :: y :: t ++ [e]) = (x, y) :: pathArcs (y :: t ++ [e]) := rfl
    rw [h]
    simp only [List.mem_cons, forall_eq_or_imp]
    rw [← ih y]
    simp [ChainTo]

omit [DecidableEq V] [Fintype V] in
theorem mem_of_mem_pathArcs {l : List V} {p : V × V} (h : p ∈ pathArcs l) : p.1 ∈ l := by
  induction l with
  | nil => simp [pathArcs] at h
  | cons x t ih =>
    cases t with
    | nil => simp [pathArcs] at h
    | cons y t =>
      simp only [pathArcs, List.mem_cons] at h
      rcases h with rfl | h
      · simp
      · exact List.mem_cons_of_mem _ (ih h)

omit [DecidableEq V] [Fintype V] in
theorem mem_of_mem_cycleArcs {l : List V} {p : V × V} (h : p ∈ cycleArcs l) : p.1 ∈ l := by
  cases l with
  | nil => simp [cycleArcs] at h
  | cons x t =>
    have := mem_of_mem_pathArcs h
    simp only [List.cons_append, List.mem_cons, List.mem_append] at this ⊢
    tauto

omit [DecidableEq V] [Fintype V] in
theorem exists_eq_cons_append {l : List V} (hl : 2 ≤ l.length) :
    ∃ x t e, l = x :: (t ++ [e]) := by
  match l, hl with
  | x :: y :: r, _ =>
    refine ⟨x, (y :: r).dropLast, (y :: r).getLast (List.cons_ne_nil _ _), ?_⟩
    rw [List.dropLast_append_getLast]

/-- **Removing a list of prescribed cycles.** `C` is any condition that only depends on the
values of a permutation on `T`, disjoint from the cycles. -/
theorem weightedSum_cycles (T : List V) (C : Perm V → Prop)
    (hC : ∀ σ τ : Perm V, (∀ v ∈ T, σ v = τ v) → (C σ ↔ C τ)) (cs : List (List V))
    (α β : V → R) (hcs : ∀ l ∈ cs, 2 ≤ l.length) (hnd : cs.flatten.Nodup)
    (hT : ∀ v ∈ T, v ∉ cs.flatten) :
    weightedSum α β (fun σ => (∀ l ∈ cs, ∀ p ∈ cycleArcs l, σ p.1 = p.2) ∧ C σ) =
      (cs.map fun l => -((-1) ^ l.length * (l.map β).prod)).prod *
        weightedSum (fun v => if v ∈ cs.flatten then 1 else α v)
          (fun v => if v ∈ cs.flatten then 0 else β v) C := by
  induction cs generalizing α β with
  | nil => simp
  | cons l cs ih =>
    rw [List.flatten_cons] at hnd hT
    obtain ⟨hndl, hndcs, hdisj⟩ := List.nodup_append.mp hnd
    obtain ⟨x, t, rfl⟩ : ∃ x t, l = x :: t := List.exists_cons_of_ne_nil
      (List.ne_nil_of_length_pos (by have := hcs l List.mem_cons_self; omega))
    have ht : t ≠ [] := by
      have := hcs _ List.mem_cons_self
      rintro rfl; simp at this
    set D : Perm V → Prop := fun σ => (∀ l ∈ cs, ∀ p ∈ cycleArcs l, σ p.1 = p.2) ∧ C σ with hD
    rw [weightedSum_congr α β (D := fun σ => ChainTo σ (x :: t) x ∧ D σ) (fun σ => by
      simp only [hD, List.forall_mem_cons, and_assoc]
      rw [chainTo_iff_pathArcs]
      rfl)]
    rw [weightedSum_cycle x t α β D ht hndl (fun σ τ h => by
      simp only [hD]
      refine and_congr (forall₂_congr fun l' hl' => forall₂_congr fun p hp => ?_) (hC σ τ ?_)
      · rw [h p.1 (fun hp' => hdisj _ hp' _ (List.mem_flatten.mpr ⟨l', hl',
          mem_of_mem_cycleArcs hp⟩) rfl)]
      · intro v hv
        exact h v (fun hv' => (hT v hv) (List.mem_append_left _ hv')))]
    rw [ih _ _ (fun l hl => hcs l (List.mem_cons_of_mem _ hl)) hndcs
      (fun v hv h => hT v hv (List.mem_append_right _ h))]
    have hmap : (cs.map fun l => -((-1) ^ l.length *
        (l.map (fun v => if v ∈ x :: t then 0 else β v)).prod)) =
        cs.map fun l => -((-1) ^ l.length * (l.map β).prod) := by
      refine List.map_congr_left fun l hl => ?_
      rw [List.map_congr_left (fun v hv => ite_eq_right (fun h' => hdisj v h' v
        (List.mem_flatten.mpr ⟨l, hl, hv⟩) rfl))]
    rw [hmap]
    simp only [List.map_cons, List.prod_cons, List.flatten_cons, List.mem_append]
    have hA : (fun v => if v ∈ cs.flatten then 1 else if v ∈ x :: t then 1 else α v) =
        (fun v => if v ∈ x :: t ∨ v ∈ cs.flatten then 1 else α v) := by
      funext v; by_cases h1 : v ∈ cs.flatten <;> by_cases h2 : v ∈ x :: t <;> simp [h1, h2]
    have hB : (fun v => if v ∈ cs.flatten then 0 else if v ∈ x :: t then 0 else β v) =
        (fun v => if v ∈ x :: t ∨ v ∈ cs.flatten then 0 else β v) := by
      funext v; by_cases h1 : v ∈ cs.flatten <;> by_cases h2 : v ∈ x :: t <;> simp [h1, h2]
    rw [hA, hB, List.length_cons, pow_succ]
    ring

omit [DecidableEq V] [Fintype V] in
theorem mem_flatten_of_mem_heads {ps : List (List V)} {v : V}
    (h : v ∈ ps.filterMap List.head?) : v ∈ ps.flatten := by
  obtain ⟨l, hl, hv⟩ := List.mem_filterMap.mp h
  obtain ⟨ys, rfl⟩ := List.head?_eq_some_iff.mp hv
  exact List.mem_flatten.mpr ⟨_, hl, List.mem_cons_self⟩

/-- **Removing a list of prescribed paths.** The first vertex of each path gets weight `1` whether
fixed or moved; all other path vertices become forced fixed points of weight `1`. -/
theorem weightedSum_paths (ps : List (List V)) (α β : V → R) (hps : ∀ l ∈ ps, 2 ≤ l.length)
    (hnd : ps.flatten.Nodup) :
    weightedSum α β (fun σ => ∀ l ∈ ps, ∀ p ∈ pathArcs l, σ p.1 = p.2) =
      (ps.map fun l => -((-1) ^ l.length * (l.map β).prod)).prod *
        weightedSum (fun v => if v ∈ ps.flatten then 1 else α v)
          (fun v => if v ∈ ps.filterMap List.head? then 1 else if v ∈ ps.flatten then 0 else β v)
          (fun _ => True) := by
  induction ps generalizing α β with
  | nil => simp
  | cons l ps ih =>
    rw [List.flatten_cons] at hnd
    obtain ⟨hndl, hndps, hdisj⟩ := List.nodup_append.mp hnd
    obtain ⟨x, t, e, rfl⟩ := exists_eq_cons_append (hps l List.mem_cons_self)
    have hndl' : ((x :: t) ++ [e]).Nodup := by rwa [List.cons_append]
    obtain ⟨hndxt, -, hdisje⟩ := List.nodup_append.mp hndl'
    have he : e ∉ x :: t := fun h => hdisje e h e (List.mem_singleton_self e) rfl
    have hout : ∀ v ∈ ps.flatten, v ≠ x ∧ v ∉ t ∧ v ≠ e := by
      intro v hv
      refine ⟨fun h => hdisj v (by simp [h]) v hv rfl, fun h => hdisj v (by simp [h]) v hv rfl,
        fun h => hdisj v (by simp [h]) v hv rfl⟩
    set D : Perm V → Prop := fun σ => ∀ l ∈ ps, ∀ p ∈ pathArcs l, σ p.1 = p.2 with hD
    rw [weightedSum_congr α β (D := fun σ => ChainTo σ (x :: t) e ∧ D σ) (fun σ => by
      simp only [hD, List.forall_mem_cons]
      rw [chainTo_iff_pathArcs]
      rfl)]
    rw [weightedSum_path x e t α β D hndxt he (fun σ τ h => by
      simp only [hD]
      refine forall₂_congr fun l' hl' => forall₂_congr fun p hp => ?_
      have hp1 : p.1 ∈ ps.flatten := List.mem_flatten.mpr ⟨l', hl', mem_of_mem_pathArcs hp⟩
      obtain ⟨h1, h2, h3⟩ := hout _ hp1
      rw [h p.1 (by simp [h1, h2, h3])])]
    rw [ih _ _ (fun l hl => hps l (List.mem_cons_of_mem _ hl)) hndps]
    have hmap : (ps.map fun l => -((-1) ^ l.length * (l.map
        (fun v => if v = x then 1 else if v ∈ e :: t then 0 else β v)).prod)) =
        ps.map fun l => -((-1) ^ l.length * (l.map β).prod) := by
      refine List.map_congr_left fun l hl => ?_
      rw [List.map_congr_left (g := β) (fun v hv => by
        obtain ⟨h1, h2, h3⟩ := hout v (List.mem_flatten.mpr ⟨l, hl, hv⟩)
        simp [h1, h2, h3])]
    rw [hmap]
    have hA : (fun v => if v ∈ ps.flatten then 1 else if v ∈ e :: x :: t then 1 else α v) =
        (fun v => if v ∈ ((x :: (t ++ [e])) :: ps).flatten then 1 else α v) := by
      funext v
      by_cases h1 : v ∈ ps.flatten
      · simp [h1]
      · simp only [h1, ite_false, List.flatten_cons, List.mem_append, or_false, List.mem_cons]
        by_cases h2 : v = e <;> by_cases h3 : v = x <;> by_cases h4 : v ∈ t <;> simp [h2, h3, h4]
    have hB : (fun v => if v ∈ ps.filterMap List.head? then 1 else if v ∈ ps.flatten then 0 else
          if v = x then 1 else if v ∈ e :: t then 0 else β v) =
        (fun v => if v ∈ ((x :: (t ++ [e])) :: ps).filterMap List.head? then 1 else
          if v ∈ ((x :: (t ++ [e])) :: ps).flatten then 0 else β v) := by
      funext v
      by_cases h1 : v ∈ ps.flatten
      · obtain ⟨hx, ht, he⟩ := hout v h1
        simp [h1, hx]
      · have h1' : v ∉ ps.filterMap List.head? := fun h => h1 (mem_flatten_of_mem_heads h)
        simp only [List.filterMap_cons, List.head?_cons, List.mem_cons, h1', or_false,
          List.flatten_cons, List.mem_append, h1]
        by_cases h2 : v = e <;> by_cases h3 : v = x <;> by_cases h4 : v ∈ t <;>
          simp [h2, h3, h4]
    rw [hA, hB]
    simp only [List.map_cons, List.map_append, List.prod_cons, List.prod_append, List.length_cons,
      List.length_append, List.map_nil, List.prod_nil, List.length_nil, List.prod_cons]
    ring

/-- The arc set `P` formed by the prescribed cycles and paths. -/
def arcSet (cycles paths : List (List V)) : Finset (V × V) :=
  (cycles.flatMap cycleArcs ++ paths.flatMap pathArcs).toFinset

omit [Fintype V] in
theorem forall_mem_arcSet_iff (σ : Perm V) (cycles paths : List (List V)) :
    (∀ p ∈ arcSet cycles paths, σ p.1 = p.2) ↔
      (∀ l ∈ cycles, ∀ p ∈ cycleArcs l, σ p.1 = p.2) ∧
        ∀ l ∈ paths, ∀ p ∈ pathArcs l, σ p.1 = p.2 := by
  simp only [arcSet, List.mem_toFinset, List.mem_append, List.mem_flatMap]
  constructor
  · intro h
    exact ⟨fun l hl p hp => h p (Or.inl ⟨l, hl, hp⟩), fun l hl p hp => h p (Or.inr ⟨l, hl, hp⟩)⟩
  · rintro ⟨h1, h2⟩ p (⟨l, hl, hp⟩ | ⟨l, hl, hp⟩)
    · exact h1 l hl p hp
    · exact h2 l hl p hp

/-- **General form.** For arbitrary vertex weights, the signed weighted sum over the permutations
containing the arcs of the prescribed vertex-disjoint cycles and paths. -/
theorem weightedSum_arcSet (α β : V → R) (cycles paths : List (List V))
    (hc : ∀ l ∈ cycles, 2 ≤ l.length) (hp : ∀ l ∈ paths, 2 ≤ l.length)
    (hnd : (cycles.flatten ++ paths.flatten).Nodup) :
    weightedSum α β (fun σ => ∀ p ∈ arcSet cycles paths, σ p.1 = p.2) =
      ((cycles ++ paths).map fun l => -((-1) ^ l.length * (l.map β).prod)).prod *
        (∏ v, ((if v ∈ paths.flatten then 1 else if v ∈ cycles.flatten then 1 else α v) -
            (if v ∈ paths.filterMap List.head? then 1 else if v ∈ paths.flatten then 0 else
              if v ∈ cycles.flatten then 0 else β v)) +
          ∑ u, (if u ∈ paths.filterMap List.head? then 1 else if u ∈ paths.flatten then 0 else
              if u ∈ cycles.flatten then 0 else β u) *
            ∏ v ∈ univ.erase u,
              ((if v ∈ paths.flatten then 1 else if v ∈ cycles.flatten then 1 else α v) -
                (if v ∈ paths.filterMap List.head? then 1 else if v ∈ paths.flatten then 0 else
                  if v ∈ cycles.flatten then 0 else β v))) := by
  obtain ⟨hndc, hndp, hdisj⟩ := List.nodup_append.mp hnd
  rw [weightedSum_congr α β (fun σ => forall_mem_arcSet_iff σ cycles paths),
    weightedSum_cycles paths.flatten _ (fun σ τ h => by
      refine forall₂_congr fun l hl => forall₂_congr fun p hp => ?_
      rw [h p.1 (List.mem_flatten.mpr ⟨l, hl, mem_of_mem_pathArcs hp⟩)]) cycles α β hc hndc
      (fun v hv hv' => hdisj v hv' v hv rfl),
    weightedSum_paths paths _ _ hp hndp, weightedSum_true]
  have hmap : (paths.map fun l => -((-1) ^ l.length *
      (l.map (fun v => if v ∈ cycles.flatten then 0 else β v)).prod)) =
      paths.map fun l => -((-1) ^ l.length * (l.map β).prod) := by
    refine List.map_congr_left fun l hl => ?_
    rw [List.map_congr_left (g := β) (fun v hv => ite_eq_right (fun h' =>
      hdisj v h' v (List.mem_flatten.mpr ⟨l, hl, hv⟩) rfl))]
  rw [hmap, List.map_append, List.prod_append, mul_assoc]

/-! ### The sum `Λ(P, K)` -/

open Classical in
/-- `Λ(P, K) = ∑_{σ ⊇ P, K ⊆ S_σ} (-1)^{c(σ)} a^{|S_σ \ K|}`. A partial derangement is modelled by a
permutation `σ` of `V`, with `S_σ = σ.support` and `c(σ) = σ.cycleType.card` its number of
cycles of length at least `2`; `σ ⊇ P` means `σ u = v` for every arc `(u, v) ∈ P`. -/
noncomputable def lambdaSum (a : R) (P : Finset (V × V)) (K : Finset V) : R :=
  ∑ σ : Perm V with (∀ p ∈ P, σ p.1 = p.2) ∧ K ⊆ σ.support,
    (-1) ^ σ.cycleType.card * a ^ (σ.support \ K).card

/-- `Λ(P, K)` as a signed weighted sum: a fixed vertex has weight `0` (in `K`) or `1` (not in `K`),
a moved vertex has weight `-1` (in `K`) or `-a` (not in `K`). -/
theorem lambdaSum_eq_weightedSum (a : R) (P : Finset (V × V)) (K : Finset V) :
    lambdaSum a P K = weightedSum (fun v => if v ∈ K then 0 else 1)
      (fun v => if v ∈ K then -1 else -a) (fun σ => ∀ p ∈ P, σ p.1 = p.2) := by
  classical
  unfold lambdaSum weightedSum
  rw [Finset.sum_filter]
  refine Finset.sum_congr rfl fun σ _ => ?_
  by_cases hP : ∀ p ∈ P, σ p.1 = p.2
  · by_cases hK : K ⊆ σ.support
    · rw [ite_eq_left ⟨hP, hK⟩, ite_eq_left hP]
      have hprod : ∏ v, vertexWeight (fun v => if v ∈ K then (0 : R) else 1)
          (fun v => if v ∈ K then -1 else -a) σ v =
          ∏ v ∈ σ.support, (if v ∈ K then (-1 : R) else -a) := by
        rw [← Finset.prod_subset (Finset.subset_univ σ.support)]
        · refine Finset.prod_congr rfl fun v hv => ?_
          rw [vertexWeight, ite_eq_right (Perm.mem_support.mp hv)]
        · intro v _ hv
          have hvK : v ∉ K := fun h => hv (hK h)
          rw [vertexWeight, ite_eq_left (Perm.notMem_support.mp hv), ite_eq_right hvK]
      rw [hprod, Finset.prod_ite, Finset.prod_const, Finset.prod_const, neg_pow a,
        Perm.sign_of_cycleType,
        Perm.sum_cycleType]
      have hcard := Finset.card_filter_add_card_filter_not (s := σ.support) (fun v => v ∈ K)
      have hsd : σ.support \ K = σ.support.filter (fun v => v ∉ K) := Finset.sdiff_eq_filter _ _
      rw [hsd]
      set n1 := (σ.support.filter (fun v => v ∈ K)).card
      set n2 := (σ.support.filter (fun v => v ∉ K)).card
      rw [← hcard]
      push_cast
      have h2 : ((-1 : R) ^ (n1 + n2)) ^ 2 = 1 := by
        rw [← pow_mul]; exact Even.neg_one_pow ⟨n1 + n2, by ring⟩
      linear_combination (-(-1 : R) ^ σ.cycleType.card * a ^ n2) * h2
    · rw [ite_eq_right (fun h => hK h.2), ite_eq_left hP]
      obtain ⟨v, hvK, hvS⟩ := Finset.not_subset.mp hK
      rw [Finset.prod_eq_zero (Finset.mem_univ v)
        (by rw [vertexWeight, ite_eq_left (Perm.notMem_support.mp hvS), ite_eq_left hvK]), mul_zero]
  · rw [ite_eq_right (fun h => hP h.1), ite_eq_right hP]

/-- The factor `B` of Lemma 5.4: `(1+a)^{m₀}(1 - m_K) - m₀ a (1+a)^{m₀-1}` if `q = 0`,
`-(1+a)^{m₀}` if `q = 1`, and `0` if `q ≥ 2`. -/
def factorB (a : R) (m₀ mK q : ℕ) : R :=
  if q = 0 then (1 + a) ^ m₀ * (1 - mK) - m₀ * a * (1 + a) ^ (m₀ - 1)
  else if q = 1 then -(1 + a) ^ m₀ else 0

/-- Evaluation of the closed form of `weightedSum_true` for the final weights. -/
theorem weightedSum_final_eval (a : R) (H W K : Finset V) (hHW : H ⊆ W) :
    (∏ v, (if v ∈ H then 0 else if v ∈ W then 1 else if v ∈ K then 1 else 1 + a : R)) +
      ∑ u, (if u ∈ H then 1 else if u ∈ W then 0 else if u ∈ K then -1 else -a : R) *
        ∏ v ∈ univ.erase u, (if v ∈ H then 0 else if v ∈ W then 1 else if v ∈ K then 1 else 1 + a) =
      (-1) ^ H.card * factorB a (univ \ (W ∪ K)).card (K \ W).card H.card := by
  set F : V → R := fun v => if v ∈ H then 0 else if v ∈ W then 1 else if v ∈ K then 1 else 1 + a
    with hF
  set p : V → Prop := fun v => v ∉ W ∧ v ∉ K with hp
  have hprodF : ∀ s : Finset V, (∀ v ∈ s, v ∉ H) →
      ∏ v ∈ s, F v = (1 + a) ^ (s.filter p).card := by
    intro s hs
    rw [Finset.prod_congr rfl (g := fun v => if p v then 1 + a else 1) (fun v hv => by
      simp only [hF, hp, ite_eq_right (hs v hv)]
      by_cases hW : v ∈ W <;> by_cases hK : v ∈ K <;> simp [hW, hK])]
    rw [Finset.prod_ite, Finset.prod_const, Finset.prod_const_one, mul_one]
  have hm0 : (univ.filter p).card = (univ \ (W ∪ K)).card := by
    congr 1; ext v; simp [hp]
  have hprod_erase : ∀ u, (∀ v ∈ univ.erase u, v ∉ H) →
      ∏ v ∈ univ.erase u, F v = (1 + a) ^ ((univ.filter p).erase u).card := by
    intro u hu
    rw [hprodF _ hu, Finset.filter_erase]
  rcases Nat.lt_or_ge H.card 2 with hlt | hge
  · rcases Nat.lt_succ_iff.mp hlt |> Nat.le_one_iff_eq_zero_or_eq_one.mp with h0 | h1
    · -- no path
      have hH : H = ∅ := Finset.card_eq_zero.mp h0
      subst hH
      have hnoH : ∀ s : Finset V, ∀ v ∈ s, v ∉ (∅ : Finset V) := fun _ _ _ => Finset.notMem_empty _
      rw [hprodF _ (hnoH _), hm0]
      have hterm : ∀ u, (if u ∈ (∅ : Finset V) then 1 else if u ∈ W then 0 else
            if u ∈ K then -1 else -a : R) * ∏ v ∈ univ.erase u, F v =
          if u ∈ W then 0 else if u ∈ K then -(1 + a) ^ (univ \ (W ∪ K)).card
            else -(a * (1 + a) ^ ((univ \ (W ∪ K)).card - 1)) := by
        intro u
        rw [hprod_erase u (hnoH _)]
        by_cases hW : u ∈ W
        · simp [hW]
        · by_cases hK : u ∈ K
          · have hu : u ∉ univ.filter p := by simp [hp, hK]
            rw [Finset.erase_eq_of_notMem hu, hm0]
            simp [hW, hK]
          · have hu : u ∈ univ.filter p := by simp [hp, hK, hW]
            rw [Finset.card_erase_of_mem hu, hm0]
            simp [hW, hK]
      rw [Finset.sum_congr rfl (fun u _ => hterm u), Finset.sum_ite, Finset.sum_const_zero,
        zero_add, Finset.sum_ite, Finset.sum_const, Finset.sum_const, nsmul_eq_mul, nsmul_eq_mul]
      have hc1 : ((univ.filter (fun u => u ∉ W)).filter (fun u => u ∈ K)).card = (K \ W).card := by
        congr 1; ext v; simp; tauto
      have hc2 : ((univ.filter (fun u => u ∉ W)).filter (fun u => u ∉ K)).card =
          (univ \ (W ∪ K)).card := by
        congr 1; ext v; simp
      rw [hc1, hc2]
      simp only [Finset.card_empty, pow_zero, one_mul, factorB, ite_true]
      ring
    · -- one path
      obtain ⟨h, rfl⟩ := Finset.card_eq_one.mp h1
      have hhW : h ∈ W := hHW (Finset.mem_singleton_self h)
      rw [Finset.prod_eq_zero (Finset.mem_univ h) (by simp), zero_add,
        Finset.sum_eq_single h]
      · have hnot : ∀ v ∈ univ.erase h, v ∉ ({h} : Finset V) := by
          intro v hv; simpa using Finset.ne_of_mem_erase hv
        rw [hprod_erase h hnot]
        have hu : h ∉ univ.filter p := by simp [hp, hhW]
        rw [Finset.erase_eq_of_notMem hu, hm0]
        simp [factorB]
      · intro u _ hu
        rw [Finset.prod_eq_zero (Finset.mem_erase.mpr ⟨Ne.symm hu, Finset.mem_univ h⟩)
          (by simp), mul_zero]
      · simp
  · -- at least two paths
    obtain ⟨h₁, hh₁, h₂, hh₂, h12⟩ := Finset.one_lt_card.mp (show 1 < H.card by omega)
    have hF1 : F h₁ = 0 := by simp [hF, hh₁]
    have hF2 : F h₂ = 0 := by simp [hF, hh₂]
    rw [Finset.prod_eq_zero (Finset.mem_univ h₁) hF1, zero_add]
    rw [Finset.sum_eq_zero (fun u _ => by
      by_cases hu : u = h₁
      · subst hu
        rw [Finset.prod_eq_zero (Finset.mem_erase.mpr ⟨Ne.symm h12, Finset.mem_univ h₂⟩) hF2,
          mul_zero]
      · rw [Finset.prod_eq_zero (Finset.mem_erase.mpr ⟨Ne.symm hu, Finset.mem_univ h₁⟩) hF1,
          mul_zero])]
    simp [factorB, show H.card ≠ 0 by omega, show H.card ≠ 1 by omega]

omit [DecidableEq V] [Fintype V] in
theorem filterMap_head_sublist (ps : List (List V)) :
    (ps.filterMap List.head?).Sublist ps.flatten := by
  induction ps with
  | nil => simp
  | cons l ps ih =>
    cases l with
    | nil =>
      simp only [List.filterMap_cons, List.head?_nil, List.flatten_cons, List.nil_append]
      exact ih
    | cons x r =>
      simp only [List.filterMap_cons, List.head?_cons, List.flatten_cons, List.cons_append]
      exact (ih.trans (List.sublist_append_right r _)).cons_cons x

omit [DecidableEq V] [Fintype V] in
theorem length_filterMap_head (ps : List (List V)) (h : ∀ l ∈ ps, l ≠ []) :
    (ps.filterMap List.head?).length = ps.length := by
  induction ps with
  | nil => simp
  | cons l ps ih =>
    obtain ⟨x, r, rfl⟩ := List.exists_cons_of_ne_nil (h l List.mem_cons_self)
    simp [ih (fun l hl => h l (List.mem_cons_of_mem _ hl))]

omit [Fintype V] in
theorem neg_one_pow_mul_prod (a : R) (K : Finset V) (l : List V) :
    (-1) ^ l.length * (l.map fun v => if v ∈ K then -1 else -a).prod =
      a ^ (l.filter fun v => v ∉ K).length := by
  induction l with
  | nil => simp
  | cons v l ih =>
    by_cases hv : v ∈ K
    · simp only [List.length_cons, List.map_cons, List.prod_cons, hv, ite_true,
        List.filter_cons, not_true_eq_false, decide_false, Bool.false_eq_true, ite_false, ← ih]
      ring
    · simp only [List.length_cons, List.map_cons, List.prod_cons, hv, ite_false,
        List.filter_cons, not_false_eq_true, decide_true, ite_true, List.length_cons, pow_succ,
        ← ih]
      ring

omit [Fintype V] in
theorem prod_chain_factors (a : R) (K : Finset V) (L : List (List V)) (hnd : L.flatten.Nodup) :
    (L.map fun l => -((-1) ^ l.length * (l.map fun v => if v ∈ K then -1 else -a).prod)).prod =
      (-1) ^ L.length * a ^ (L.flatten.toFinset \ K).card := by
  have hlen : (L.flatten.filter fun v => v ∉ K).length = (L.flatten.toFinset \ K).card := by
    rw [← List.toFinset_card_of_nodup (hnd.filter _)]
    congr 1; ext v
    simp only [List.mem_toFinset, List.mem_filter, Finset.mem_sdiff, decide_eq_true_eq]
  rw [← hlen]
  clear hlen hnd
  induction L with
  | nil => simp
  | cons l L ih =>
    rw [List.map_cons, List.prod_cons, ih, neg_one_pow_mul_prod]
    simp only [List.length_cons, List.flatten_cons, List.filter_append, List.length_append,
      pow_succ, pow_add]
    ring

/-- The vertex set `V(P)` of the prescribed cycles and paths. -/
def vertexSet (cycles paths : List (List V)) : Finset V :=
  (cycles.flatten ++ paths.flatten).toFinset

/-- **Lemma 5.4 (sign cancellation)**, for the weights `w₀ v = [v ∉ K]`, `w₁ v = a^{[v ∉ K]}`. Let `P` be the
arc set of `c(P)` vertex-disjoint directed cycles (`cycles`, each a list `[x₀, …, x_k]` with `k ≥ 1` and arcs
`x₀ → x₁ → ⋯ → x_k → x₀`) and `q` vertex-disjoint directed paths (`paths`, each a list `[x₀, …, x_k]` with
`k ≥ 1` and arcs `x₀ → x₁ → ⋯ → x_k`), all vertex-disjoint, with vertex set `V(P)`. Let `K ⊆ V`,
`m₀ = |V \ (V(P) ∪ K)|` and `m_K = |K \ V(P)|`. Then
`Λ(P, K) = (-1)^{c(P)} a^{|V(P) \ K|} B`, where `B = (1+a)^{m₀}(1 - m_K) - m₀ a (1+a)^{m₀-1}`
if `q = 0`, `B = -(1+a)^{m₀}` if `q = 1`, and `B = 0` if `q ≥ 2`. -/
theorem lambdaSum_arcSet (a : R) (K : Finset V) (cycles paths : List (List V))
    (hc : ∀ l ∈ cycles, 2 ≤ l.length) (hp : ∀ l ∈ paths, 2 ≤ l.length)
    (hnd : (cycles.flatten ++ paths.flatten).Nodup) :
    lambdaSum a (arcSet cycles paths) K =
      (-1) ^ cycles.length * a ^ (vertexSet cycles paths \ K).card *
        factorB a (univ \ (vertexSet cycles paths ∪ K)).card (K \ vertexSet cycles paths).card
          paths.length := by
  rw [lambdaSum_eq_weightedSum, weightedSum_arcSet _ _ _ _ hc hp hnd]
  set H : Finset V := (paths.filterMap List.head?).toFinset with hH
  set W : Finset V := vertexSet cycles paths with hW
  have hHW : H ⊆ W := by
    intro v hv
    rw [hH, List.mem_toFinset] at hv
    simp [hW, vertexSet, mem_flatten_of_mem_heads hv]
  have hd : ∀ v, ((if v ∈ paths.flatten then 1 else if v ∈ cycles.flatten then 1 else
        if v ∈ K then 0 else 1) -
      (if v ∈ paths.filterMap List.head? then 1 else if v ∈ paths.flatten then 0 else
        if v ∈ cycles.flatten then 0 else if v ∈ K then -1 else -a) : R) =
      if v ∈ H then 0 else if v ∈ W then 1 else if v ∈ K then 1 else 1 + a := by
    intro v
    by_cases h1 : v ∈ paths.filterMap List.head?
    · simp [hH, h1, mem_flatten_of_mem_heads h1]
    · by_cases h2 : v ∈ paths.flatten
      · simp [hH, hW, vertexSet, h1, h2]
      · by_cases h3 : v ∈ cycles.flatten
        · simp [hH, hW, vertexSet, h1, h2, h3]
        · by_cases h4 : v ∈ K
          · simp [hH, hW, vertexSet, h1, h2, h3, h4]
          · simp [hH, hW, vertexSet, h1, h2, h3, h4]
  have hb : ∀ v, (if v ∈ paths.filterMap List.head? then 1 else if v ∈ paths.flatten then 0 else
        if v ∈ cycles.flatten then 0 else if v ∈ K then -1 else -a : R) =
      if v ∈ H then 1 else if v ∈ W then 0 else if v ∈ K then -1 else -a := by
    intro v
    by_cases h1 : v ∈ paths.filterMap List.head?
    · simp [hH, h1]
    · by_cases h2 : v ∈ paths.flatten
      · simp [hH, hW, vertexSet, h1, h2]
      · by_cases h3 : v ∈ cycles.flatten
        · simp [hH, hW, vertexSet, h1, h2, h3]
        · simp [hH, hW, vertexSet, h1, h2, h3]
  simp only [hd]
  simp only [hb]
  rw [weightedSum_final_eval a H W K hHW]
  have hHcard : H.card = paths.length := by
    rw [hH, List.toFinset_card_of_nodup ((List.nodup_append.mp hnd).2.1.sublist
      (filterMap_head_sublist paths))]
    exact length_filterMap_head paths (fun l hl h => by have := hp l hl; simp [h] at this)
  rw [hHcard, prod_chain_factors a K _ (by rwa [List.flatten_append]), List.flatten_append,
    List.length_append]
  have hW' : (cycles.flatten ++ paths.flatten).toFinset = W := rfl
  rw [hW', pow_add]
  have h2 : ((-1 : R) ^ paths.length) ^ 2 = 1 := by
    rw [← pow_mul]; exact Even.neg_one_pow ⟨paths.length, by ring⟩
  linear_combination ((-1 : R) ^ cycles.length * a ^ (W \ K).card *
    factorB a (univ \ (W ∪ K)).card (K \ W).card paths.length) * h2

/-- **Lemma 5.4 without prescribed arcs** (`P = ∅`, so `q = c(P) = 0`):
`∑_{K ⊆ S_σ} (-1)^{c(σ)} a^{|S_σ \ K|} = (1+a)^{m₀}(1 - |K|) - m₀ a (1+a)^{m₀-1}` with
`m₀ = |V \ K|`. -/
theorem lambdaSum_empty (a : R) (K : Finset V) :
    lambdaSum a ∅ K = (1 + a) ^ (univ \ K).card * (1 - K.card) -
      (univ \ K).card * a * (1 + a) ^ ((univ \ K).card - 1) := by
  have h := lambdaSum_arcSet a K [] [] (by simp) (by simp) (by simp)
  have harc : arcSet ([] : List (List V)) [] = ∅ := rfl
  have hvert : vertexSet ([] : List (List V)) [] = ∅ := rfl
  rw [harc, hvert] at h
  simpa [factorB] using h

/-- If two arcs of `P` leave the same vertex towards different heads, no permutation contains
`P`. -/
theorem lambdaSum_eq_zero_of_out (a : R) (P : Finset (V × V)) (K : Finset V) {u v w : V}
    (hv : (u, v) ∈ P) (hw : (u, w) ∈ P) (hvw : v ≠ w) : lambdaSum a P K = 0 := by
  unfold lambdaSum
  refine Finset.sum_eq_zero fun σ hσ => ?_
  have h := (Finset.mem_filter.mp hσ).2.1
  have h1 : σ u = v := h (u, v) hv
  have h2 : σ u = w := h (u, w) hw
  exact absurd (h1.symm.trans h2) hvw

/-- If two arcs of `P` enter the same vertex from different tails, no permutation contains `P`. -/
theorem lambdaSum_eq_zero_of_in (a : R) (P : Finset (V × V)) (K : Finset V) {u v w : V}
    (hu : (u, w) ∈ P) (hv : (v, w) ∈ P) (huv : u ≠ v) : lambdaSum a P K = 0 := by
  unfold lambdaSum
  refine Finset.sum_eq_zero fun σ hσ => ?_
  have h := (Finset.mem_filter.mp hσ).2.1
  have h1 : σ u = w := h (u, w) hu
  have h2 : σ v = w := h (v, w) hv
  exact absurd (σ.injective (h1.trans h2.symm)) huv

/-- The sum of `(-1)^{(number of cycles of π, fixed points included)}` over all permutations `π`
of a set of size `N` is `1`, `-1`, `0` for `N = 0`, `N = 1`, `N ≥ 2`. (Not needed for the proof
above, which contracts arcs instead.) -/
theorem sum_neg_one_pow_numCycles :
    ∑ π : Perm V, (-1 : R) ^ (π.cycleType.card + (Fintype.card V - π.support.card)) =
      if Fintype.card V = 0 then 1 else if Fintype.card V = 1 then -1 else 0 := by
  have hterm : ∀ π : Perm V, (-1 : R) ^ (π.cycleType.card + (Fintype.card V - π.support.card)) =
      (-1) ^ Fintype.card V * ((Perm.sign π : ℤ) : R) := by
    intro π
    obtain ⟨f, hf⟩ := Nat.exists_eq_add_of_le (Finset.card_le_univ π.support)
    rw [hf, Nat.add_sub_cancel_left, Perm.sign_of_cycleType, Perm.sum_cycleType]
    push_cast
    have h2 : ((-1 : R) ^ π.support.card) ^ 2 = 1 := by
      rw [← pow_mul]; exact Even.neg_one_pow ⟨π.support.card, by ring⟩
    linear_combination (-(-1 : R) ^ (π.cycleType.card + f)) * h2
  simp_rw [hterm]
  rw [← Finset.mul_sum]
  have h : ∑ π : Perm V, ((Perm.sign π : ℤ) : R) = if Fintype.card V ≤ 1 then 1 else 0 := by
    rw [← Finset.card_univ, ← sum_sign_fixing (R := R) (univ : Finset V)]
    exact Finset.sum_congr rfl fun π _ => by simp
  rw [h]
  rcases Nat.lt_or_ge (Fintype.card V) 2 with hlt | hge
  · rcases Nat.lt_succ_iff.mp hlt |> Nat.le_one_iff_eq_zero_or_eq_one.mp with h0 | h1
    · simp [h0]
    · simp [h1]
  · simp [show Fintype.card V ≠ 0 by omega, show Fintype.card V ≠ 1 by omega,
      show ¬ Fintype.card V ≤ 1 by omega]

end AlonTarsiOrders
