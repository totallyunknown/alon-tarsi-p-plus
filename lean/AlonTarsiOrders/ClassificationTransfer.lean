/-
Copyright (c) 2026 Nils Juenemann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Nils Juenemann
-/
import AlonTarsiOrders.Lucas
import AlonTarsiOrders.ClassificationEGF

/-!
# Transfer matrices and products over the cycles of a permutation

Generic tools for the evaluation of the Leibniz sum of Theorem 5.5 (Section 5.4 of the paper).

* `trace_pow_succ_eq_sum`: `tr (M ^ l)` is the sum over the closed words `w : Fin l → S` of
  `∏_i M (w i) (w (i + 1))` (indices modulo `l`).
* `sum_forall_mem_eq_trace`: the same sum restricted to words with letters in `T` is the trace of a power of the
  matrix with the columns outside `T` removed (`maskCols`).
* `trace_fromBlocks_pow`, `trace_mul_pow_comm`: traces of powers of block diagonal matrices, and lumping
  (`tr ((R S) ^ l) = tr ((S R) ^ l)`).
* `sum_prod_cycleSets_eq_prod_sum`: a sum over all functions `V → L` of a product over the cycles of a permutation
  `θ`, where the factor of a cycle only depends on the values on that cycle, is the product over the cycles of the
  sums over the functions supported on the cycle.
* `sum_supported_cycleSet_eq`: such a sum over the functions supported on one cycle is a sum over the words
  `Fin l → L` (`l` the length of the cycle), read along the cycle.
* `prod_cycleSets_eq_permWeight`: `∏_{C} W #C = permWeight W θ`.
-/

namespace AlonTarsiOrders

open Finset Equiv

section Walks

variable {S R : Type*} [Fintype S] [DecidableEq S] [CommRing R]

/-- Entries of a matrix power as sums over open walks. -/
theorem pow_succ_apply_eq_sum (M : Matrix S S R) (k : ℕ) (a b : S) :
    (M ^ (k + 1)) a b = ∑ w : Fin (k + 1) → S, if w 0 = a then
      (∏ i : Fin k, M (w i.castSucc) (w i.succ)) * M (w (Fin.last k)) b else 0 := by
  induction k generalizing b with
  | zero =>
    rw [← (Equiv.funUnique (Fin 1) S).symm.sum_comp]
    simp [Equiv.funUnique]
  | succ k ih =>
    rw [pow_succ, Matrix.mul_apply]
    simp_rw [ih, Finset.sum_mul]
    rw [← Equiv.sum_comp (Fin.snocEquiv (fun _ : Fin (k + 2) => S)), Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun c _ => Finset.sum_congr rfl fun w _ => ?_
    simp only [Fin.snocEquiv_apply]
    have h0 : (0 : Fin (k + 2)) = Fin.castSucc (0 : Fin (k + 1)) := rfl
    rw [h0, Fin.snoc_castSucc, Fin.snoc_last, Fin.prod_univ_castSucc]
    simp only [Fin.snoc_castSucc, Fin.succ_castSucc, Fin.succ_last, Fin.snoc_last]
    split_ifs <;> ring

/-- **Closed walks.** `tr (M ^ (k + 1)) = ∑_w ∏_i M (w i) (w (i + 1))`, indices in `Fin (k + 1)` taken
cyclically (`finRotate`). -/
theorem trace_pow_succ_eq_sum (M : Matrix S S R) (k : ℕ) :
    (M ^ (k + 1)).trace = ∑ w : Fin (k + 1) → S, ∏ i, M (w i) (w (finRotate (k + 1) i)) := by
  rw [Matrix.trace]
  simp_rw [Matrix.diag, pow_succ_apply_eq_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun w _ => ?_
  rw [Finset.sum_ite_eq, if_pos (Finset.mem_univ _), Fin.prod_univ_castSucc, finRotate_last]
  congr 1
  refine Finset.prod_congr rfl fun i _ => ?_
  rw [finRotate_succ_apply, Fin.coeSucc_eq_succ]

/-- The matrix with the columns outside `T` replaced by `0`. -/
def maskCols (T : Finset S) (M : Matrix S S R) : Matrix S S R :=
  Matrix.of fun p c => if c ∈ T then M p c else 0

/-- **Restricted closed walks.** The sum over the closed words with all letters in `T`. -/
theorem sum_forall_mem_eq_trace (M : Matrix S S R) (T : Finset S) (k : ℕ) :
    ∑ w : Fin (k + 1) → S, (if ∀ i, w i ∈ T then ∏ i, M (w i) (w (finRotate (k + 1) i)) else 0) =
      ((maskCols T M) ^ (k + 1)).trace := by
  rw [trace_pow_succ_eq_sum]
  refine Finset.sum_congr rfl fun w _ => ?_
  simp only [maskCols, Matrix.of_apply]
  rw [Finset.prod_ite]
  by_cases h : ∀ i, w i ∈ T
  · rw [if_pos h, Finset.filter_true_of_mem (fun i _ => h _), Finset.filter_false_of_mem (fun i _ => by
      simpa using h _), Finset.prod_empty, mul_one]
  · rw [if_neg h]
    push_neg at h
    obtain ⟨i, hi⟩ := h
    have : (finRotate (k + 1)).symm i ∈ univ.filter (fun j => ¬ w (finRotate (k + 1) j) ∈ T) := by
      simp [hi]
    rw [Finset.prod_eq_zero this rfl, mul_zero]

/-- Powers of a block diagonal matrix. -/
theorem fromBlocks_zero_pow {m o : Type*} [Fintype m] [DecidableEq m] [Fintype o] [DecidableEq o]
    (A : Matrix m m R) (D : Matrix o o R) (k : ℕ) :
    Matrix.fromBlocks A 0 0 D ^ k = Matrix.fromBlocks (A ^ k) 0 0 (D ^ k) := by
  induction k with
  | zero => simp [Matrix.fromBlocks_one]
  | succ k ih => rw [pow_succ, ih, Matrix.fromBlocks_multiply]; simp [pow_succ]

/-- Traces of powers of a block diagonal matrix. -/
theorem trace_fromBlocks_pow {m o : Type*} [Fintype m] [DecidableEq m] [Fintype o] [DecidableEq o]
    (A : Matrix m m R) (D : Matrix o o R) (k : ℕ) :
    (Matrix.fromBlocks A 0 0 D ^ k).trace = (A ^ k).trace + (D ^ k).trace := by
  rw [fromBlocks_zero_pow, Matrix.trace, Fintype.sum_sum_type]
  rfl

/-- **Lumping.** `tr ((R S) ^ (k + 1)) = tr ((S R) ^ (k + 1))` for rectangular `R`, `S`. -/
theorem trace_mul_pow_comm {m o : Type*} [Fintype m] [DecidableEq m] [Fintype o] [DecidableEq o]
    (P : Matrix m o R) (Q : Matrix o m R) (k : ℕ) :
    ((P * Q) ^ (k + 1)).trace = ((Q * P) ^ (k + 1)).trace := by
  have h : ∀ k : ℕ, (P * Q) ^ (k + 1) = P * (Q * P) ^ k * Q := by
    intro k
    induction k with
    | zero => simp
    | succ k ih => rw [pow_succ, ih, pow_succ]; simp only [Matrix.mul_assoc]
  rw [h, Matrix.trace_mul_comm, ← Matrix.mul_assoc, ← pow_succ']

end Walks

section Factor

variable {V L R : Type*} [Fintype V] [DecidableEq V] [Fintype L] [DecidableEq L] [CommRing R]

/-- The functions `V → L` equal to `d₀` outside `X`. -/
def supported (d₀ : L) (X : Finset V) : Finset (V → L) :=
  Fintype.piFinset fun v => if v ∈ X then univ else {d₀}

theorem mem_supported {d₀ : L} {X : Finset V} {f : V → L} :
    f ∈ supported d₀ X ↔ ∀ v, v ∉ X → f v = d₀ := by
  simp only [supported, Fintype.mem_piFinset]
  refine forall_congr' fun v => ?_
  split_ifs with h <;> simp [h]

/-- **Products over a disjoint family.** -/
theorem sum_supported_prod_eq (d₀ : L) (P : Finset (Finset V))
    (hP : (P : Set (Finset V)).PairwiseDisjoint id) (G : Finset V → (V → L) → R)
    (hG : ∀ C ∈ P, ∀ f g : V → L, (∀ v ∈ C, f v = g v) → G C f = G C g) :
    ∑ f ∈ supported d₀ (P.biUnion id), ∏ C ∈ P, G C f = ∏ C ∈ P, ∑ f ∈ supported d₀ C, G C f := by
  induction P using Finset.induction_on with
  | empty =>
    simp only [Finset.biUnion_empty, Finset.prod_empty, Finset.sum_const, nsmul_eq_mul, mul_one]
    rw [supported, Fintype.card_piFinset]
    simp
  | @insert C₀ P hC₀ ih =>
    have hP' : (P : Set (Finset V)).PairwiseDisjoint id :=
      hP.subset (by simp [Set.subset_insert])
    have hG' : ∀ C ∈ P, ∀ f g : V → L, (∀ v ∈ C, f v = g v) → G C f = G C g :=
      fun C hC => hG C (Finset.mem_insert_of_mem hC)
    have hdisj : Disjoint C₀ (P.biUnion id) := by
      rw [Finset.disjoint_biUnion_right]
      intro C hC
      exact hP (by simp) (by simp [hC]) (fun h => hC₀ (h ▸ hC))
    rw [Finset.prod_insert hC₀, ← ih hP' hG', Finset.sum_mul_sum, ← Finset.sum_product']
    rw [Finset.biUnion_insert, id]
    set X := P.biUnion id
    let comb : (V → L) × (V → L) → (V → L) := fun p v => if v ∈ C₀ then p.1 v else p.2 v
    let split : (V → L) → (V → L) × (V → L) := fun f =>
      (fun v => if v ∈ C₀ then f v else d₀, fun v => if v ∈ C₀ then d₀ else f v)
    refine Finset.sum_nbij' split comb ?_ ?_ ?_ ?_ ?_
    · intro f hf
      rw [mem_supported] at hf
      simp only [Finset.mem_product, mem_supported, split]
      refine ⟨fun v hv => by simp [hv], fun v hv => ?_⟩
      by_cases h : v ∈ C₀
      · simp [h]
      · simp only [h, if_false]; exact hf v (by simp [h, hv])
    · intro p hp
      simp only [Finset.mem_product, mem_supported] at hp
      simp only [mem_supported, comb, Finset.mem_union, not_or]
      intro v ⟨h1, h2⟩
      simp [h1, hp.2 v h2]
    · intro f hf
      funext v
      simp only [comb, split]
      split_ifs <;> rfl
    · intro p hp
      simp only [Finset.mem_product, mem_supported] at hp
      simp only [comb, split]
      refine Prod.ext ?_ ?_
      · funext v
        by_cases h : v ∈ C₀
        · simp [h]
        · simp [h, hp.1 v h]
      · funext v
        by_cases h : v ∈ C₀
        · have : v ∉ X := Finset.disjoint_left.mp hdisj h
          simp [h, hp.2 v this]
        · simp [h]
    · intro f hf
      simp only [split]
      rw [Finset.prod_insert hC₀]
      congr 1
      · exact hG C₀ (by simp) _ _ fun v hv => by simp [hv]
      · refine Finset.prod_congr rfl fun C hC => hG' C hC _ _ fun v hv => ?_
        have : v ∉ C₀ := fun h => Finset.disjoint_left.mp hdisj h (Finset.mem_biUnion.mpr ⟨C, hC, hv⟩)
        simp [this]

/-- **Factorisation over the cycles of a permutation.** -/
theorem sum_prod_cycleSets_eq_prod_sum (d₀ : L) (θ : Perm V) (G : Finset V → (V → L) → R)
    (hG : ∀ C ∈ cycleSets θ, ∀ f g : V → L, (∀ v ∈ C, f v = g v) → G C f = G C g) :
    ∑ f : V → L, ∏ C ∈ cycleSets θ, G C f = ∏ C ∈ cycleSets θ, ∑ f ∈ supported d₀ C, G C f := by
  rw [← sum_supported_prod_eq d₀ _ (pairwiseDisjoint_cycleSets θ) G hG, biUnion_cycleSets]
  congr 1
  rw [supported]
  simp only [Finset.mem_univ, if_true]
  exact Fintype.piFinset_univ.symm

/-- The `i`-th point `θ ^ i v₀` of the cycle through `v₀`, for `i : Fin l`. -/
def cyclePoint (θ : Perm V) (v₀ : V) {l : ℕ} (i : Fin l) : V := (θ ^ (i : ℕ)) v₀

theorem pow_apply_eq_iterate (θ : Perm V) (i : ℕ) (v : V) : (θ ^ i) v = (⇑θ)^[i] v := by
  rw [Perm.iterate_eq_pow]

/-- Products along a cycle, indexed by `Fin (minimalPeriod)`. -/
theorem prod_cycleSet_eq_prod_fin {M : Type*} [CommMonoid M] (θ : Perm V) (v₀ : V) {k : ℕ}
    (hk : Function.minimalPeriod θ v₀ = k + 1) (g : V → M) :
    ∏ v ∈ cycleSet θ v₀, g v = ∏ i : Fin (k + 1), g (cyclePoint θ v₀ i) := by
  simp only [cyclePoint]
  rw [Fin.prod_univ_eq_prod_range (fun i => g ((θ ^ i) v₀)) (k + 1), ← hk]
  symm
  refine Finset.prod_nbij (fun i => (θ ^ i) v₀) ?_ ?_ ?_ ?_
  · intro i _
    exact mem_cycleSet.2 (Perm.sameCycle_pow_right.2 (Perm.SameCycle.refl _ _))
  · intro i hi j hj h
    simp only [pow_apply_eq_iterate] at h
    exact Function.iterate_injOn_Iio_minimalPeriod (f := θ) (x := v₀)
      (by simpa using hi) (by simpa using hj) h
  · intro y hy
    obtain ⟨m, hm⟩ := (mem_cycleSet.1 (Finset.mem_coe.1 hy)).exists_nat_pow_eq
    refine ⟨m % Function.minimalPeriod θ v₀,
      Finset.mem_coe.2 (Finset.mem_range.2 (Nat.mod_lt _ (minimalPeriod_pos_perm θ v₀))), ?_⟩
    simp only [pow_apply_eq_iterate] at hm ⊢
    rw [← hm]
    exact Function.iterate_mod_minimalPeriod_eq
  · intro i _
    rfl

theorem cyclePoint_mem (θ : Perm V) (v₀ : V) {l : ℕ} (i : Fin l) :
    cyclePoint θ v₀ i ∈ cycleSet θ v₀ :=
  mem_cycleSet.2 (Perm.sameCycle_pow_right.2 (Perm.SameCycle.refl _ _))

theorem cyclePoint_injective (θ : Perm V) (v₀ : V) {k : ℕ} (hk : Function.minimalPeriod θ v₀ = k + 1) :
    Function.Injective (cyclePoint θ v₀ (l := k + 1)) := by
  intro i j h
  simp only [cyclePoint, pow_apply_eq_iterate] at h
  have := Function.iterate_injOn_Iio_minimalPeriod (f := θ) (x := v₀)
    (by rw [hk]; exact i.2 : (i : ℕ) ∈ Set.Iio (Function.minimalPeriod θ v₀))
    (by rw [hk]; exact j.2 : (j : ℕ) ∈ Set.Iio (Function.minimalPeriod θ v₀)) h
  exact Fin.ext this

theorem exists_cyclePoint_eq (θ : Perm V) (v₀ : V) {k : ℕ} (hk : Function.minimalPeriod θ v₀ = k + 1)
    {v : V} (hv : v ∈ cycleSet θ v₀) : ∃ i : Fin (k + 1), cyclePoint θ v₀ i = v := by
  obtain ⟨m, hm⟩ := (mem_cycleSet.1 hv).exists_nat_pow_eq
  refine ⟨⟨m % (k + 1), Nat.mod_lt _ (Nat.succ_pos k)⟩, ?_⟩
  simp only [cyclePoint, pow_apply_eq_iterate] at hm ⊢
  rw [← hm, ← hk]
  exact Function.iterate_mod_minimalPeriod_eq

theorem apply_cyclePoint (θ : Perm V) (v₀ : V) {k : ℕ} (hk : Function.minimalPeriod θ v₀ = k + 1)
    (i : Fin (k + 1)) : θ (cyclePoint θ v₀ i) = cyclePoint θ v₀ (finRotate (k + 1) i) := by
  simp only [cyclePoint, pow_apply_eq_iterate]
  rw [← Function.iterate_succ_apply' θ, finRotate_succ_apply, Fin.val_add_one]
  split_ifs with h
  · subst h
    show θ^[k + 1] v₀ = v₀
    rw [← hk]
    exact Function.isPeriodicPt_minimalPeriod θ v₀
  · rfl

/-- **Reading a cycle as a word.** For the cycle `C` through `v₀` of length `k + 1` and `H` on words,
`∑_{f supported on C} H (f ∘ cyclePoint) = ∑_w H w`. -/
theorem sum_supported_cycleSet_eq (d₀ : L) (θ : Perm V) (v₀ : V) {k : ℕ}
    (hk : Function.minimalPeriod θ v₀ = k + 1) (H : (Fin (k + 1) → L) → R) :
    ∑ f ∈ supported d₀ (cycleSet θ v₀), H (fun i => f (cyclePoint θ v₀ i)) = ∑ w, H w := by
  classical
  have hsurj : ∀ {v}, v ∈ cycleSet θ v₀ → ∃ i : Fin (k + 1), cyclePoint θ v₀ i = v :=
    fun hv => exists_cyclePoint_eq θ v₀ hk hv
  have hinj := cyclePoint_injective θ v₀ hk
  let idx : V → Fin (k + 1) := fun v => if h : v ∈ cycleSet θ v₀ then (hsurj h).choose else 0
  have hidx : ∀ i, idx (cyclePoint θ v₀ i) = i := by
    intro i
    simp only [idx, dif_pos (cyclePoint_mem θ v₀ i)]
    exact hinj (hsurj (cyclePoint_mem θ v₀ i)).choose_spec
  have hidx' : ∀ v ∈ cycleSet θ v₀, cyclePoint θ v₀ (idx v) = v := by
    intro v hv
    simp only [idx, dif_pos hv]
    exact (hsurj hv).choose_spec
  refine Finset.sum_nbij' (fun f i => f (cyclePoint θ v₀ i))
    (fun w v => if v ∈ cycleSet θ v₀ then w (idx v) else d₀) ?_ ?_ ?_ ?_ ?_
  · intros; simp
  · intro w _
    rw [mem_supported]
    intro v hv
    simp [hv]
  · intro f hf
    rw [mem_supported] at hf
    funext v
    by_cases hv : v ∈ cycleSet θ v₀
    · simp only [hv, if_true]; rw [hidx' v hv]
    · simp only [hv, if_false]; exact (hf v hv).symm
  · intro w _
    funext i
    simp only []
    rw [if_pos (cyclePoint_mem θ v₀ i), hidx]
  · intros; rfl

end Factor

section CycleProduct

variable {V : Type*} [Fintype V] [DecidableEq V] {A : Type*} [CommRing A]

/-- The support of the cycle factor through `a` is the cycle set of `a`. -/
theorem support_cycleOf_eq_cycleSet (θ : Perm V) {a : V} (ha : θ a ≠ a) :
    (θ.cycleOf a).support = cycleSet θ a := by
  ext y
  rw [Perm.mem_support_cycleOf_iff, mem_cycleSet]
  exact ⟨fun h => h.1, fun h => ⟨h, Perm.mem_support.2 ha⟩⟩

/-- **Cycle products are permutation weights.** `∏_{C} W #C = permWeight W θ` (fixed points count as cycles of
length `1`). -/
theorem prod_cycleSets_eq_permWeight (W : ℕ → A) (θ : Perm V) :
    ∏ C ∈ cycleSets θ, W #C = ClassificationEGF.permWeight W θ := by
  rw [ClassificationEGF.permWeight, Perm.cycleType_def, Multiset.map_map, ← Finset.prod_eq_multiset_prod,
    ← Finset.prod_filter_mul_prod_filter_not (cycleSets θ) (fun C => #C = 1), mul_comm]
  congr 1
  · symm
    refine Finset.prod_nbij (fun c => c.support) ?_ ?_ ?_ ?_
    · intro c hc
      have hcyc := (Perm.mem_cycleFactorsFinset_iff.1 hc).1
      obtain ⟨a, ha⟩ := hcyc.nonempty_support
      have hca := Perm.cycle_is_cycleOf ha hc
      have hθa : θ a ≠ a := Perm.mem_support.1 (Perm.mem_cycleFactorsFinset_support_le hc ha)
      simp only [Finset.mem_filter]
      refine ⟨?_, ?_⟩
      · rw [hca, support_cycleOf_eq_cycleSet θ hθa]; exact cycleSet_mem_cycleSets θ a
      · have := hcyc.two_le_card_support; omega
    · intro c hc c' hc' h
      have hcyc := (Perm.mem_cycleFactorsFinset_iff.1 (Finset.mem_coe.1 hc)).1
      obtain ⟨a, ha⟩ := hcyc.nonempty_support
      have ha' : a ∈ c'.support := by simp only at h; rw [← h]; exact ha
      rw [Perm.cycle_is_cycleOf ha (Finset.mem_coe.1 hc), Perm.cycle_is_cycleOf ha' (Finset.mem_coe.1 hc')]
    · intro C hC
      simp only [Finset.coe_filter, Set.mem_setOf_eq] at hC
      obtain ⟨⟨a, rfl⟩, h1⟩ := And.imp_left mem_cycleSets.1 hC
      have hθa : θ a ≠ a := by
        intro h
        apply h1
        rw [Finset.card_eq_one]
        refine ⟨a, Finset.ext fun y => ?_⟩
        simp only [mem_cycleSet, Finset.mem_singleton]
        exact ⟨fun hy => (hy.eq_of_left h).symm, fun hy => hy ▸ Perm.SameCycle.refl _ _⟩
      exact ⟨θ.cycleOf a, Finset.mem_coe.2 (Perm.cycleOf_mem_cycleFactorsFinset_iff.2 (Perm.mem_support.2 hθa)),
        support_cycleOf_eq_cycleSet θ hθa⟩
    · intro c _; rfl
  · rw [Finset.prod_congr rfl (fun C hC => by rw [(Finset.mem_filter.1 hC).2]), Finset.prod_const]
    congr 1
    have h1 : #((cycleSets θ).filter (fun C => #C = 1)) = #(univ.filter (fun v => θ v = v)) := by
      symm
      refine Finset.card_nbij (fun v => {v}) ?_ ?_ ?_
      · intro v hv
        simp only [Finset.coe_filter, Finset.mem_univ, true_and, Set.mem_setOf_eq] at hv
        simp [singleton_mem_cycleSets_iff, hv]
      · intro v _ w _ h; simpa using h
      · intro C hC
        simp only [Finset.coe_filter, Set.mem_setOf_eq] at hC
        obtain ⟨a, rfl⟩ := Finset.card_eq_one.1 hC.2
        exact ⟨a, by simpa [singleton_mem_cycleSets_iff] using hC.1, rfl⟩
    rw [h1]
    have h2 : univ.filter (fun v => θ v = v) = θ.supportᶜ := by ext v; simp
    rw [h2, Finset.card_compl]

end CycleProduct

end AlonTarsiOrders
