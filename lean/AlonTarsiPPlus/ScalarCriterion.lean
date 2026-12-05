/-
Copyright (c) 2026 Nils Juenemann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Nils Juenemann
-/
import AlonTarsiPPlus.ExpIntegrality
import AlonTarsiPPlus.SmallCounts
import AlonTarsiOrders.Janssen

/-!
# The integer series `Φ_m` and the scalar criterion (Part I, Lemma 2.5 and Theorem 2.6)

Let `m = k + 1` be odd, so that the index set `I = Fin (k + 2)` has even size, and let `P = layerP O`, `Q = layerQ O`
be the polynomials of the pairing formula (`AlonTarsiOrders.fullLayer_pairing`, Part I, Theorem 2.3), for a total
order `O` of the blocks. The variable `y_I = var univ` of the whole index set occurs only in the monomial of the
partition with one block, with the coefficients `m!` in `P` and `1` in `Q` (`layerP_split`, `layerQ_split`).

* `layerPbar`, `layerQbar`: `P̄ = P - m! y_I` and `Q̄ = Q - y_I`;
* `phiCoeff O n = ⟨P̄^n, Q̄^n⟩ / (n!)^2`, the coefficient `φ_{m,n}` of `Φ_m`, and `integerSeries O = Φ_m`;
* `sq_factorial_dvd_pairing` (**Part I, Lemma 2.5**, integrality): `(n!)^2 ∣ ⟨P̄^n, Q̄^n⟩`, from Lemma 2.4;
* `fullLayer_eq_sum_phiCoeff`, `exp_mul_integerSeries` (**Part I, Lemma 2.5**, the identity
  `e^{m! z} Φ_m(z) = Σ_N A_{m-1}(N, 1) z^N / N!`);
* `phiCoeff_small` (**Part I, Lemma 2.5**, `φ_{m,n} = (-m!)^n / n!` for `n ≤ m`);
* `phiCoeff_eq_of_order`: `Φ_m` does not depend on the order of the blocks;
* `scalar_criterion` (**Part I, Theorem 2.6**) and `scalar_criterion_conclusion` (its last statement).

The arithmetic of the proof of Theorem 2.6 is `criterion_arith`, for every integer sequence with the initial
values of Lemma 2.5.
-/

namespace AlonTarsiPPlus

open Finset AlonTarsiOrders DeterminantFormula
open scoped Nat

variable {k q : ℕ}

/-! ### The partition with one block -/

/-- The partition of `Fin (k + 2)` with the single block `univ`. -/
def topPart (k : ℕ) : SetPartition (k + 2) := Finpartition.indiscrete Finset.univ_nonempty.ne_empty

lemma topPart_parts : (topPart k).parts = {univ} := rfl

lemma eq_topPart_of_univ_mem {τ : SetPartition (k + 2)} (h : univ ∈ τ.parts) : τ = topPart k := by
  refine Finpartition.ext ?_
  rw [topPart_parts]
  refine Finset.eq_singleton_iff_unique_mem.2 ⟨h, fun B hB => ?_⟩
  by_contra hne
  have hd : Disjoint B univ := τ.disjoint hB h hne
  rw [← Finset.top_eq_univ, disjoint_top] at hd
  exact τ.ne_bot hB hd

lemma two_le_card_parts {τ : SetPartition (k + 2)} (h : τ ≠ topPart k) : 2 ≤ #τ.parts := by
  have hne : τ.parts.Nonempty := τ.parts_nonempty Finset.univ_nonempty.ne_empty
  by_contra hlt
  obtain ⟨B, hB⟩ := (Finset.card_eq_one (s := τ.parts)).1 (by have := hne.card_pos; omega)
  have hsup := τ.sup_parts
  rw [hB, Finset.sup_singleton] at hsup
  exact h (eq_topPart_of_univ_mem (by rw [hB, ← hsup]; exact mem_singleton_self _))

lemma even_card_filter_odd {α : Type*} [DecidableEq α] (S : Finset (Finset α)) :
    Even #(S.filter fun B => Odd #B) ↔ Even (∑ B ∈ S, #B) := by
  induction S using Finset.induction_on with
  | empty => simp
  | insert a S ha ih =>
    rw [sum_insert ha, filter_insert]
    by_cases hodd : Odd #a
    · rw [ite_eq_left hodd, card_insert_of_notMem (fun h => ha (mem_filter.1 h).1), Nat.even_add_one, ih,
        Nat.even_add]
      simp [Nat.not_even_iff_odd.2 hodd]
    · rw [ite_eq_right hodd, ih, Nat.even_add]
      simp [Nat.not_odd_iff_even.1 hodd]

variable (O : BlockOrder (k + 2))

lemma length_partBlocks (τ : SetPartition (k + 2)) : (partBlocks O τ).length = #τ.parts := by
  rw [← List.toFinset_card_of_nodup (partBlocks_nodup O τ)]
  congr 1
  ext B
  simp [mem_partBlocks]

lemma length_oddPart_partBlocks (τ : SetPartition (k + 2)) :
    (oddPart (partBlocks O τ)).length = #(τ.parts.filter fun B => Odd #B) := by
  unfold oddPart
  rw [← List.toFinset_card_of_nodup ((partBlocks_nodup O τ).filter _)]
  congr 1
  ext B
  simp [oddPart, mem_partBlocks]

/-- The word of a partition other than `topPart` is admissible when `|I| = k + 2` is even. -/
lemma admissible_partBlocks (hk : Even k) {τ : SetPartition (k + 2)} (h : τ ≠ topPart k) :
    Admissible (partBlocks O τ) := by
  refine ⟨?_, by rw [length_partBlocks]; exact two_le_card_parts h⟩
  rw [length_oddPart_partBlocks, even_card_filter_odd, τ.sum_card_parts, card_univ, Fintype.card_fin]
  exact hk.add even_two

lemma partBlocks_topPart : partBlocks O (topPart k) = [univ] := by
  have hnd : (partBlocks O (topPart k)).Nodup := partBlocks_nodup O _
  have hp : (partBlocks O (topPart k)).Perm [univ] :=
    List.perm_of_nodup_nodup_toFinset_eq hnd (List.nodup_singleton _) (by ext B; simp [mem_partBlocks, topPart_parts])
  exact List.perm_singleton.1 hp

lemma var_univ_eq (hk : Even k) : var (univ : Finset (Fin (k + 2))) = evenVar univ := by
  rw [var, ite_eq_right]
  rw [card_univ, Fintype.card_fin, Nat.not_odd_iff_even]
  exact hk.add even_two

lemma partMonomial_topPart : partMonomial O (topPart k) = var univ := by
  rw [partMonomial, partBlocks_topPart]
  simp [wordProd]

lemma shuffleSign_topPart : shuffleSign O (topPart k) = 1 := by
  rw [shuffleSign, partWord, partBlocks_topPart, List.flatMap_singleton,
    invCount_eq_zero_of_pairwise (Finset.sortedLT_sort _).pairwise, pow_zero]

lemma coefP_topPart (hk : Even k) : coefP O (topPart k) = ((k + 1)! : ℤ) := by
  have h0 : ({0} : Finset (Fin (k + 2))) ∉ (topPart k).parts := by
    rw [topPart_parts, mem_singleton]
    intro h
    have : (1 : Fin (k + 2)) ∈ ({0} : Finset (Fin (k + 2))) := h ▸ mem_univ _
    simp at this
  rw [coefP, ite_eq_right h0, shuffleSign_topPart, partMobius, topPart_parts, prod_singleton, card_univ,
    Fintype.card_fin, show k + 2 - 1 = k + 1 by omega, (hk.add_one).neg_one_pow]
  push_cast
  ring

/-- `P = Σ_{τ ≠ top} coef_P(τ) z^τ + m! y_I`. -/
lemma layerP_split (hk : Even k) :
    layerP O = ∑ τ ∈ univ.erase (topPart k), coefP O τ • wordProd (partBlocks O τ) +
      ((k + 1)! : ℤ) • var univ := by
  rw [layerP_eq, ← add_sum_erase _ _ (mem_univ (topPart k)), coefP_topPart O hk, partMonomial_topPart]
  exact add_comm _ _

/-- `Q = Σ_{τ ≠ top} ε(τ) z^τ + y_I`. -/
lemma layerQ_split :
    layerQ O = ∑ τ ∈ univ.erase (topPart k), shuffleSign O τ • wordProd (partBlocks O τ) + var univ := by
  rw [layerQ, ← add_sum_erase _ _ (mem_univ (topPart k)), shuffleSign_topPart, partMonomial_topPart, one_smul]
  exact add_comm _ _

/-! ### `P̄`, `Q̄` and the coefficients `φ_{m,n}` -/

/-- `P̄ = P - m! y_I`, with `m = k + 1`. -/
noncomputable def layerPbar : Super (k + 2) := layerP O - ((k + 1)! : ℤ) • var univ

/-- `Q̄ = Q - y_I`. -/
noncomputable def layerQbar : Super (k + 2) := layerQ O - var univ

lemma layerPbar_eq (hk : Even k) :
    layerPbar O = ∑ τ ∈ univ.erase (topPart k), coefP O τ • wordProd (partBlocks O τ) := by
  rw [layerPbar, layerP_split O hk, add_sub_cancel_right]

lemma layerQbar_eq : layerQbar O = ∑ τ ∈ univ.erase (topPart k), shuffleSign O τ • wordProd (partBlocks O τ) := by
  rw [layerQbar, layerQ_split O, add_sub_cancel_right]

/-- **Part I, Lemma 2.5**, integrality: `(n!)^2` divides `⟨P̄^n, Q̄^n⟩` (an application of Lemma 2.4). -/
theorem sq_factorial_dvd_pairing (hk : Even k) (n : ℕ) :
    ((n ! : ℤ) ^ 2) ∣ pairing O (layerPbar O ^ n) (layerQbar O ^ n) := by
  rw [layerPbar_eq O hk, layerQbar_eq O]
  have h := pairing_pow_dvd O (univ.erase (topPart k)) (univ.erase (topPart k)) (coefP O) (partBlocks O)
    (shuffleSign O) (partBlocks O) (fun τ hτ => admissible_partBlocks O hk (ne_of_mem_erase hτ))
    (fun τ hτ => admissible_partBlocks O hk (ne_of_mem_erase hτ)) n n
  rwa [Nat.cast_mul, ← sq] at h

/-- The coefficient `φ_{m,n} = ⟨P̄^n, Q̄^n⟩ / (n!)^2` of `Φ_m` (`m = k + 1`); the division is exact
(`sq_factorial_dvd_pairing`). -/
noncomputable def phiCoeff (n : ℕ) : ℤ := pairing O (layerPbar O ^ n) (layerQbar O ^ n) / (n ! : ℤ) ^ 2

/-- The power series `Φ_m(z) = Σ_n φ_{m,n} z^n ∈ ℤ[[z]]`. -/
noncomputable def integerSeries : PowerSeries ℤ := PowerSeries.mk (phiCoeff O)

lemma phiCoeff_mul (hk : Even k) (n : ℕ) :
    (n ! : ℤ) ^ 2 * phiCoeff O n = pairing O (layerPbar O ^ n) (layerQbar O ^ n) :=
  Int.mul_ediv_cancel' (sq_factorial_dvd_pairing O hk n)

/-! ### Splitting off the variable of the whole index set -/

lemma var_pow (U : Finset (Fin q)) (a : ℕ) : var U ^ a = wordProd (List.replicate a U) := by
  induction a with
  | zero => simp [wordProd]
  | succ a ih => rw [pow_succ', ih, List.replicate_succ, wordProd_cons]

lemma ofFn_wordProd_prod {N : ℕ} (u : Fin N → List (Finset (Fin q))) :
    (List.ofFn fun v => wordProd (u v)).prod = wordProd (List.ofFn u).flatten := by
  simp [wordProd, List.map_flatten, List.prod_flatten, List.map_ofFn, Function.comp_def]

lemma oddPart_append_replicate {U : Finset (Fin q)} (hU : ¬ Odd #U) (L : List (Finset (Fin q))) (a : ℕ) :
    oddPart (L ++ List.replicate a U) = oddPart L := by
  simp [oddPart, List.filter_append, List.filter_replicate, hU]

lemma count_append_replicate (L : List (Finset (Fin q))) (U B : Finset (Fin q)) (a : ℕ) :
    (L ++ List.replicate a U).count B = L.count B + if B = U then a else 0 := by
  rw [List.count_append, List.count_replicate]
  by_cases h : B = U
  · subst h; simp
  · simp [h, Ne.symm h]

/-- The pairing of two words, each followed by a power of an even variable `y_U` that occurs in neither word:
`⟨w y_U^a, w' y_U^b⟩ = [a = b] a! ⟨w, w'⟩`. -/
lemma wordPairing_append_replicate (O : BlockOrder q) {U : Finset (Fin q)} (hU : ¬ Odd #U)
    {L L' : List (Finset (Fin q))} (hL : U ∉ L) (hL' : U ∉ L') (a b : ℕ) :
    wordPairing O (L ++ List.replicate a U) (L' ++ List.replicate b U) =
      if a = b then (a ! : ℤ) * wordPairing O L L' else 0 := by
  have hev : ∀ (M : List (Finset (Fin q))) (c : ℕ), U ∉ M →
      evenCnt (M ++ List.replicate c U) = evenCnt M + Finsupp.single U c := by
    intro M c hM
    ext B
    rw [evenCnt_apply, Finsupp.add_apply, evenCnt_apply, count_append_replicate, Finsupp.single_apply]
    by_cases hB : B = U
    · subst hB; simp [hU, List.count_eq_zero_of_not_mem hM]
    · simp [hB, Ne.symm hB]
  have hfw : ∀ (M : List (Finset (Fin q))) (c : ℕ), U ∉ M →
      factWeight (evenCnt (M ++ List.replicate c U)) = factWeight (evenCnt M) * c ! := by
    intro M c hM
    rw [factWeight_evenCnt, factWeight_evenCnt, ← mul_prod_erase _ _ (mem_univ U),
      ← mul_prod_erase _ (fun B => if Odd #B then 1 else ((M.count B)! : ℤ)) (mem_univ U)]
    simp only [ite_eq_right hU, count_append_replicate, ite_eq_left rfl, List.count_eq_zero_of_not_mem hM, zero_add,
      Nat.factorial_zero, Nat.cast_one, one_mul]
    rw [mul_comm]
    congr 1
    refine prod_congr rfl fun B hB => ?_
    rw [ite_eq_right (ne_of_mem_erase hB), add_zero]
  have hko : ∀ (M : List (Finset (Fin q))) (c : ℕ), koszul O (M ++ List.replicate c U) = koszul O M := by
    intro M c
    rw [koszul, koszul, oddPart_append_replicate hU]
  unfold wordPairing
  rw [oddPart_append_replicate hU, oddPart_append_replicate hU, hfw L a hL, hev L a hL, hev L' b hL', hko, hko]
  by_cases hab : a = b
  · subst hab
    simp only [add_left_inj, ite_true]
    split_ifs <;> ring
  · rw [ite_eq_right hab, ite_eq_right]
    intro h
    apply hab
    have := congrArg (fun f => f U) h.2.2.2
    simpa [evenCnt_apply, hU, List.count_eq_zero_of_not_mem hL, List.count_eq_zero_of_not_mem hL'] using this

lemma not_mem_flatten_ofFn {γ : Type*} {T : Finset γ} {U : Finset (Fin q)} (ww : γ → List (Finset (Fin q)))
    (hT : ∀ i ∈ T, U ∉ ww i) {N : ℕ} (f : Fin N → T) : U ∉ (List.ofFn fun x => ww (f x).1).flatten := by
  intro h
  rw [List.mem_flatten] at h
  obtain ⟨l, hl, hU'⟩ := h
  rw [List.mem_ofFn] at hl
  obtain ⟨x, rfl⟩ := hl
  exact hT _ (f x).2 hU'

/-- **The pairing factorises off an even variable `y_U`** that occurs in neither of two polynomials `F`, `G`:
`⟨F^j y_U^a, G^l y_U^b⟩ = [a = b] a! ⟨F^j, G^l⟩`. -/
lemma pairing_mul_var_pow (O : BlockOrder q) {ι κ : Type*} {U : Finset (Fin q)} (hU : ¬ Odd #U) (s : Finset ι)
    (t : Finset κ) (c : ι → ℤ) (w : ι → List (Finset (Fin q))) (d : κ → ℤ) (v : κ → List (Finset (Fin q)))
    (hw : ∀ i ∈ s, U ∉ w i) (hv : ∀ j ∈ t, U ∉ v j) (j l a b : ℕ) :
    pairing O ((∑ i ∈ s, c i • wordProd (w i)) ^ j * var U ^ a) ((∑ i ∈ t, d i • wordProd (v i)) ^ l * var U ^ b) =
      if a = b then (a ! : ℤ) * pairing O ((∑ i ∈ s, c i • wordProd (w i)) ^ j)
        ((∑ i ∈ t, d i • wordProd (v i)) ^ l) else 0 := by
  rw [← sum_coe_sort s, ← sum_coe_sort t, sum_smul_pow, sum_smul_pow, sum_mul, sum_mul]
  simp only [smul_mul_assoc, ofFn_wordProd_prod, var_pow, ← wordProd_append]
  rw [pairing_sum_smul, pairing_sum_smul]
  simp only [pairing_wordProd]
  simp only [wordPairing_append_replicate O hU (not_mem_flatten_ofFn w hw _) (not_mem_flatten_ofFn v hv _)]
  split_ifs
  · rw [mul_sum]
    exact sum_congr rfl fun f _ => by rw [mul_sum]; exact sum_congr rfl fun g _ => by ring
  · simp

/-! ### Part I, Lemma 2.5: the identity `e^{m! z} Φ_m = Σ_N A_{m-1}(N, 1) z^N / N!` -/

lemma univ_not_mem_partBlocks {τ : SetPartition (k + 2)} (hτ : τ ∈ univ.erase (topPart k)) :
    univ ∉ partBlocks O τ := fun h =>
  ne_of_mem_erase hτ (eq_topPart_of_univ_mem ((mem_partBlocks O).1 h))

/-- **Part I, Lemma 2.5**, coefficient form: `A_{m-1}(N, 1) = Σ_{j ≤ N} N!/(N-j)! · (m!)^{N-j} φ_{m,j}`, the
coefficient of `z^N/N!` in `e^{m! z} Φ_m(z)` (`m = k + 1`). -/
theorem fullLayer_eq_sum_phiCoeff (hk : Even k) (N : ℕ) :
    (fullLayerPoly k N).eval 1 =
      ∑ j ∈ range (N + 1), (N.descFactorial j : ℤ) * ((k + 1)! : ℤ) ^ (N - j) * phiCoeff O j := by
  have h := fullLayer_pairing hk O N
  set F := ∑ τ ∈ univ.erase (topPart k), coefP O τ • wordProd (partBlocks O τ) with hF
  set G := ∑ τ ∈ univ.erase (topPart k), shuffleSign O τ • wordProd (partBlocks O τ) with hG
  set c : ℤ := ((k + 1)! : ℤ)
  have hU : ¬ Odd #(univ : Finset (Fin (k + 2))) := by
    rw [card_univ, Fintype.card_fin, Nat.not_odd_iff_even]; exact hk.add even_two
  have hy : ∀ x : Super (k + 2), Commute x (var univ) := fun x => by
    rw [var_univ_eq hk]; exact (evenVar_commute _ x).symm
  rw [layerP_split O hk, layerQ_split O, ← hF, ← hG, ((hy F).smul_right c).add_pow, (hy G).add_pow] at h
  have e1 : ∀ j, F ^ j * (c • var univ) ^ (N - j) * (N.choose j : Super (k + 2)) =
      ((N.choose j : ℤ) * c ^ (N - j)) • (F ^ j * var univ ^ (N - j)) := fun j => by
    rw [← Nat.cast_comm, ← nsmul_eq_mul, smul_pow, mul_smul_comm, ← natCast_zsmul, smul_smul]
  have e2 : ∀ l, G ^ l * var univ ^ (N - l) * (N.choose l : Super (k + 2)) =
      (N.choose l : ℤ) • (G ^ l * var univ ^ (N - l)) := fun l => by
    rw [← Nat.cast_comm, ← nsmul_eq_mul, ← natCast_zsmul]
  simp only [e1, e2] at h
  rw [pairing_sum_smul] at h
  simp only [hF, hG, pairing_mul_var_pow O hU _ _ _ _ _ _ (fun τ hτ => univ_not_mem_partBlocks O hτ)
    (fun τ hτ => univ_not_mem_partBlocks O hτ)] at h
  rw [← hF, ← hG] at h
  have h2 : ∀ j ∈ range (N + 1), ∑ l ∈ range (N + 1), (N.choose j : ℤ) * c ^ (N - j) * (N.choose l : ℤ) *
      (if N - j = N - l then ((N - j)! : ℤ) * pairing O (F ^ j) (G ^ l) else 0) =
      (N.choose j : ℤ) * c ^ (N - j) * (N.choose j : ℤ) * (((N - j)! : ℤ) * pairing O (F ^ j) (G ^ j)) := by
    intro j hj
    rw [sum_eq_single j]
    · rw [ite_eq_left rfl]
    · intro l hl hlj
      rw [ite_eq_right (fun h' => hlj (by have := mem_range.1 hl; have := mem_range.1 hj; omega)), mul_zero]
    · intro h'; exact absurd hj h'
  rw [sum_congr rfl h2] at h
  have hpi : ∀ j, pairing O (F ^ j) (G ^ j) = (j ! : ℤ) ^ 2 * phiCoeff O j := fun j => by
    rw [phiCoeff_mul O hk, layerPbar_eq O hk, layerQbar_eq O]
  simp only [hpi] at h
  apply mul_left_cancel₀ (Nat.cast_ne_zero.2 (Nat.factorial_ne_zero N) : ((N ! : ℕ) : ℤ) ≠ 0)
  rw [h, mul_sum]
  refine sum_congr rfl fun j hj => ?_
  have hjN : j ≤ N := Nat.lt_succ_iff.1 (mem_range.1 hj)
  have hf := Nat.choose_mul_factorial_mul_factorial hjN
  rw [Nat.descFactorial_eq_factorial_mul_choose, ← hf]
  push_cast
  ring

/-- **Part I, Lemma 2.5**: `e^{m! z} Φ_m(z) = Σ_{N ≥ 0} A_{m-1}(N, 1) z^N / N!` as power series over `ℚ`
(`m = k + 1`). -/
theorem exp_mul_integerSeries (hk : Even k) :
    PowerSeries.rescale ((k + 1)! : ℚ) (PowerSeries.exp ℚ) * (integerSeries O).map (Int.castRingHom ℚ) =
      PowerSeries.mk fun N => (((fullLayerPoly k N).eval 1 : ℤ) : ℚ) / N ! := by
  ext N
  rw [PowerSeries.coeff_mul, PowerSeries.coeff_mk, Finset.Nat.sum_antidiagonal_eq_sum_range_succ
    (fun i j => PowerSeries.coeff i (PowerSeries.rescale ((k + 1)! : ℚ) (PowerSeries.exp ℚ)) *
      PowerSeries.coeff j ((integerSeries O).map (Int.castRingHom ℚ))), fullLayer_eq_sum_phiCoeff O hk N]
  simp only [PowerSeries.coeff_rescale, PowerSeries.coeff_exp, PowerSeries.coeff_map, integerSeries,
    PowerSeries.coeff_mk, eq_ratCast, Rat.cast_id, Int.coe_castRingHom]
  push_cast
  rw [Finset.sum_div, ← Finset.sum_range_reflect]
  refine sum_congr rfl fun i hi => ?_
  have hiN : i ≤ N := Nat.lt_succ_iff.1 (mem_range.1 hi)
  have h1 : N + 1 - 1 - i = N - i := by omega
  have h2 : N - (N - i) = i := by omega
  rw [h1, h2]
  have hd := Nat.factorial_mul_descFactorial hiN
  have hi0 : ((N - i)! : ℚ) ≠ 0 := Nat.cast_ne_zero.2 (Nat.factorial_ne_zero _)
  have hN0 : (N ! : ℚ) ≠ 0 := Nat.cast_ne_zero.2 (Nat.factorial_ne_zero N)
  have hd' : (N.descFactorial i : ℚ) = N ! / (N - i)! := by
    rw [eq_div_iff hi0, ← Nat.cast_mul, mul_comm, hd]
  rw [hd']
  field_simp

/-! ### Part I, Lemma 2.5: the coefficients `φ_{m,n}` for `n ≤ m`, and independence of the order -/

/-- A sequence `phi` with `A(N) = Σ_{j ≤ N} N!/(N-j)! c^{N-j} phi_j`, `A(0) = 1` and `A(N) = 0` for `1 ≤ N ≤ M` has
`n! phi_n = (-c)^n` for `n ≤ M`, i.e. `Σ_n phi_n z^n = e^{-cz} + O(z^{M+1})`. -/
lemma factorial_mul_eq_of_egf (c : ℤ) (phi A : ℕ → ℤ)
    (hA : ∀ N, A N = ∑ j ∈ range (N + 1), (N.descFactorial j : ℤ) * c ^ (N - j) * phi j) (M : ℕ) (h0 : A 0 = 1)
    (hM : ∀ N, 1 ≤ N → N ≤ M → A N = 0) : ∀ n ≤ M, (n ! : ℤ) * phi n = (-c) ^ n := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    intro hn
    have hAn : A n = 0 ^ n := by
      rcases Nat.eq_zero_or_pos n with rfl | hpos
      · simp [h0]
      · rw [hM n hpos hn, zero_pow hpos.ne']
    have hsum : ∑ j ∈ range n, (n.descFactorial j : ℤ) * c ^ (n - j) * phi j = 0 ^ n - (-c) ^ n := by
      have hb := (Commute.all (-c) c).add_pow n
      rw [neg_add_cancel, sum_range_succ, Nat.choose_self, Nat.sub_self, pow_zero, Nat.cast_one, mul_one,
        mul_one] at hb
      rw [hb, add_sub_cancel_right]
      refine sum_congr rfl fun j hj => ?_
      have hjn := mem_range.1 hj
      rw [Nat.descFactorial_eq_factorial_mul_choose, Nat.cast_mul]
      linear_combination ((n.choose j : ℤ) * c ^ (n - j)) * ih j hjn (by omega)
    rw [hA, sum_range_succ, hsum, Nat.descFactorial_self, Nat.sub_self, pow_zero, mul_one] at hAn
    linarith

/-- Two sequences with the same exponential generating identity agree. -/
lemma eq_of_egf (c : ℤ) (phi psi A : ℕ → ℤ)
    (hphi : ∀ N, A N = ∑ j ∈ range (N + 1), (N.descFactorial j : ℤ) * c ^ (N - j) * phi j)
    (hpsi : ∀ N, A N = ∑ j ∈ range (N + 1), (N.descFactorial j : ℤ) * c ^ (N - j) * psi j) : phi = psi := by
  funext n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    have h := (hphi n).symm.trans (hpsi n)
    rw [sum_range_succ, sum_range_succ, sum_congr rfl fun j hj => by rw [ih j (mem_range.1 hj)],
      add_right_inj, Nat.descFactorial_self, Nat.sub_self, pow_zero, mul_one] at h
    exact mul_left_cancel₀ (Nat.cast_ne_zero.2 (Nat.factorial_ne_zero n)) h

/-- **Part I, Lemma 2.5**, initial coefficients: `φ_{m,n} = (-m!)^n / n!` for `n ≤ m` (`m = k + 1`, `k ≥ 1`), i.e.
`Φ_m = e^{-m! z} + O(z^{m+1})`. -/
theorem phiCoeff_small (hk : Even k) (hk1 : 1 ≤ k) :
    ∀ n ≤ k + 1, (n ! : ℤ) * phiCoeff O n = (-((k + 1)! : ℤ)) ^ n :=
  factorial_mul_eq_of_egf _ _ (fun N => (fullLayerPoly k N).eval 1) (fullLayer_eq_sum_phiCoeff O hk) (k + 1)
    (by rw [fullLayerPoly_zero, Polynomial.eval_one]) (fun _ h1 h2 => fullLayer_eval_one_eq_zero hk1 h1 h2)

/-- `Φ_m` does not depend on the order of the blocks. -/
theorem phiCoeff_eq_of_order (hk : Even k) (O O' : BlockOrder (k + 2)) : phiCoeff O = phiCoeff O' :=
  eq_of_egf _ _ _ (fun N => (fullLayerPoly k N).eval 1) (fullLayer_eq_sum_phiCoeff O hk)
    (fullLayer_eq_sum_phiCoeff O' hk)

/-! ### Part I, Theorem 2.6: the arithmetic -/

/-- `Σ_{j ≤ m} (-1)^j C(n + 1, j) = (-1)^m C(n, m)`. -/
lemma alternating_sum_choose (n m : ℕ) :
    ∑ j ∈ range (m + 1), (-1 : ℤ) ^ j * ((n + 1).choose j : ℤ) = (-1) ^ m * (n.choose m : ℤ) := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [sum_range_succ, ih, Nat.choose_succ_succ', pow_succ]
    push_cast
    ring

/-- Falling factorials modulo `p` depend only on the residue: `(p + n)_j ≡ (n)_j`. -/
lemma descFactorial_add_prime_cast (p n j : ℕ) :
    (((p + n).descFactorial j : ℕ) : ZMod p) = (n.descFactorial j : ZMod p) := by
  rw [← descPochhammer_eval_eq_descFactorial, ← descPochhammer_eval_eq_descFactorial]
  simp

/-- `(p - 1)(p - 2) ⋯ (p - j) ≡ (-1)^j j! (mod p)` for `j < p`. -/
lemma descFactorial_pred_cast {p : ℕ} (j : ℕ) (hj : j < p) :
    (((p - 1).descFactorial j : ℕ) : ZMod p) = (-1) ^ j * (j ! : ZMod p) := by
  induction j with
  | zero => simp
  | succ j ih =>
    rw [Nat.descFactorial_succ, Nat.cast_mul, ih (by omega), Nat.factorial_succ, Nat.cast_mul, pow_succ]
    have h1 : ((p - 1 - j : ℕ) : ZMod p) = -((j + 1 : ℕ) : ZMod p) := by
      rw [eq_neg_iff_add_eq_zero, ← Nat.cast_add, show p - 1 - j + (j + 1) = p by omega, ZMod.natCast_self]
    rw [h1]
    push_cast
    ring

/-- **The arithmetic of Part I, Theorem 2.6.** Let `m` be odd, `p > m` prime, `c = m!`, and let `φ` be an integer
sequence with `n! φ_n = (-c)^n` for `n ≤ m`. Then `A = Σ_{j ≤ p+m} (p+m)!/(p+m-j)! · c^{p+m-j} φ_j` is divisible by
`p`, and `A/p ≡ c (Σ_{j<p} (-1)^j j! c^{-j} φ_{m+1+j} - c^m/m) (mod p)`. -/
theorem criterion_arith {p m : ℕ} [hp : Fact p.Prime] (hodd : Odd m) (hmp : m < p) (phi : ℕ → ℤ)
    (hsmall : ∀ n ≤ m, (n ! : ℤ) * phi n = (-(m ! : ℤ)) ^ n) :
    (p : ℤ) ∣ ∑ j ∈ range (p + m + 1), ((p + m).descFactorial j : ℤ) * (m ! : ℤ) ^ (p + m - j) * phi j ∧
      (((∑ j ∈ range (p + m + 1), ((p + m).descFactorial j : ℤ) * (m ! : ℤ) ^ (p + m - j) * phi j) / p : ℤ) :
          ZMod p) =
        (m ! : ZMod p) * (∑ j ∈ range p, (-1) ^ j * (j ! : ZMod p) * ((m ! : ZMod p)⁻¹) ^ j *
          (phi (m + 1 + j) : ZMod p) - (m ! : ZMod p) ^ m / m) := by
  have hm1 : 1 ≤ m := hodd.pos
  have hp1 : 1 ≤ p := hp.out.one_lt.le
  set c : ℤ := (m ! : ℤ) with hc
  set N := p + m with hN
  -- the part `j ≤ m`
  have hS1 : ∑ j ∈ range (m + 1), (N.descFactorial j : ℤ) * c ^ (N - j) * phi j =
      (p : ℤ) * (-(c ^ (N - 1) * ((m - 1)! : ℤ) * ((p + m - 1).choose (m - 1) : ℤ))) := by
    have h1 : ∀ j ∈ range (m + 1), (N.descFactorial j : ℤ) * c ^ (N - j) * phi j =
        c ^ N * ((-1) ^ j * (N.choose j : ℤ)) := by
      intro j hj
      have hjm : j ≤ m := Nat.lt_succ_iff.1 (mem_range.1 hj)
      have hs := hsmall j hjm
      rw [neg_pow] at hs
      have hcN : c ^ N = c ^ j * c ^ (N - j) := by rw [← pow_add]; congr 1; omega
      rw [Nat.descFactorial_eq_factorial_mul_choose, Nat.cast_mul]
      linear_combination ((N.choose j : ℤ) * c ^ (N - j)) * hs - ((-1) ^ j * (N.choose j : ℤ)) * hcN
    rw [sum_congr rfl h1, ← mul_sum, show N = (p + m - 1) + 1 by omega, alternating_sum_choose, hodd.neg_one_pow]
    have h2 := Nat.choose_succ_right_eq (p + m - 1) (m - 1)
    rw [show m - 1 + 1 = m by omega, show p + m - 1 - (m - 1) = p by omega] at h2
    have h3 : c = (m : ℤ) * ((m - 1)! : ℤ) := by rw [hc]; exact_mod_cast (Nat.mul_factorial_pred (by omega)).symm
    rw [show p + m - 1 + 1 - 1 = p + m - 1 by omega, show (p + m - 1 + 1) = (p + m - 1) + 1 from rfl, pow_succ,
      h3]
    have h2' : ((p + m - 1).choose m : ℤ) * m = ((p + m - 1).choose (m - 1) : ℤ) * p := by exact_mod_cast h2
    linear_combination (-(((m : ℤ) * ((m - 1)! : ℤ)) ^ (p + m - 1)) * ((m - 1)! : ℤ)) * h2'
  -- the part `j = m + 1 + i`, `i < p`
  have hS2 : ∀ i ∈ range p, (N.descFactorial (m + 1 + i) : ℤ) * c ^ (N - (m + 1 + i)) * phi (m + 1 + i) =
      (p : ℤ) * ((N.descFactorial m : ℤ) * ((p - 1).descFactorial i : ℤ) * c ^ (p - 1 - i) * phi (m + 1 + i)) := by
    intro i hi
    have h1 := Nat.descFactorial_mul_descFactorial (n := N) (show m ≤ m + 1 + i by omega)
    rw [show N - m = (p - 1) + 1 by omega, show m + 1 + i - m = i + 1 by omega, Nat.succ_descFactorial_succ,
      show p - 1 + 1 = p by omega] at h1
    rw [← h1, show N - (m + 1 + i) = p - 1 - i by omega]
    push_cast
    ring
  have hsplit : ∑ j ∈ range (N + 1), (N.descFactorial j : ℤ) * c ^ (N - j) * phi j =
      ∑ j ∈ range (m + 1), (N.descFactorial j : ℤ) * c ^ (N - j) * phi j +
        ∑ i ∈ range p, (N.descFactorial (m + 1 + i) : ℤ) * c ^ (N - (m + 1 + i)) * phi (m + 1 + i) := by
    rw [show N + 1 = (m + 1) + p by omega, sum_range_add]
  set B : ℤ := -(c ^ (N - 1) * ((m - 1)! : ℤ) * ((p + m - 1).choose (m - 1) : ℤ)) +
    ∑ i ∈ range p, (N.descFactorial m : ℤ) * ((p - 1).descFactorial i : ℤ) * c ^ (p - 1 - i) * phi (m + 1 + i)
    with hB
  have hA : ∑ j ∈ range (N + 1), (N.descFactorial j : ℤ) * c ^ (N - j) * phi j = (p : ℤ) * B := by
    rw [hsplit, hS1, sum_congr rfl hS2, ← mul_sum, hB, mul_add]
  have hp0 : (p : ℤ) ≠ 0 := Nat.cast_ne_zero.2 hp.out.ne_zero
  refine ⟨⟨B, hA⟩, ?_⟩
  rw [hA, Int.mul_ediv_cancel_left _ hp0, hB]
  -- reduction modulo `p`
  have hcp : (c : ZMod p) = (m ! : ZMod p) := by rw [hc]; push_cast; rfl
  have hc0 : (m ! : ZMod p) ≠ 0 := by
    rw [Ne, ZMod.natCast_eq_zero_iff, hp.out.dvd_factorial]; omega
  have hm0 : (m : ZMod p) ≠ 0 := by
    rw [Ne, ZMod.natCast_eq_zero_iff]; exact fun h => absurd (Nat.le_of_dvd (by omega) h) (by omega)
  have hf0 : ((m - 1)! : ZMod p) ≠ 0 := by
    rw [Ne, ZMod.natCast_eq_zero_iff, hp.out.dvd_factorial]; omega
  have hferm : (m ! : ZMod p) ^ (p - 1) = 1 := ZMod.pow_card_sub_one_eq_one hc0
  have hpow : ((m ! : ZMod p)) ^ (N - 1) = (m ! : ZMod p) ^ m := by
    rw [show N - 1 = (p - 1) + m by omega, pow_add, hferm, one_mul]
  have hchoose : (((p + m - 1).choose (m - 1) : ℕ) : ZMod p) = 1 := by
    have h := Nat.descFactorial_eq_factorial_mul_choose (p + m - 1) (m - 1)
    have h' := congrArg (fun x : ℕ => (x : ZMod p)) h
    have hd : (((p + m - 1).descFactorial (m - 1) : ℕ) : ZMod p) = ((m - 1)! : ZMod p) := by
      rw [show p + m - 1 = p + (m - 1) by omega, descFactorial_add_prime_cast, Nat.descFactorial_self]
    simp only [hd, Nat.cast_mul] at h'
    exact (mul_eq_left₀ hf0).1 h'.symm
  have hdm : ((N.descFactorial m : ℕ) : ZMod p) = (m ! : ZMod p) := by
    rw [hN, descFactorial_add_prime_cast, Nat.descFactorial_self]
  have hinv : ∀ i ∈ range p, (m ! : ZMod p) ^ (p - 1 - i) = ((m ! : ZMod p)⁻¹) ^ i := by
    intro i hi
    have hi' := mem_range.1 hi
    rw [inv_pow]
    apply eq_inv_of_mul_eq_one_left
    rw [← pow_add, show p - 1 - i + i = p - 1 by omega, hferm]
  have hfm : ((m - 1)! : ZMod p) = (m ! : ZMod p) / m := by
    rw [eq_div_iff hm0, ← Nat.cast_mul, mul_comm, Nat.mul_factorial_pred (by omega)]
  have hsum : ∑ x ∈ range p, (m ! : ZMod p) * (((p - 1).descFactorial x : ℕ) : ZMod p) *
      (m ! : ZMod p) ^ (p - 1 - x) * (phi (m + 1 + x) : ZMod p) =
      (m ! : ZMod p) * ∑ j ∈ range p, (-1) ^ j * (j ! : ZMod p) * ((m ! : ZMod p)⁻¹) ^ j *
        (phi (m + 1 + j) : ZMod p) := by
    rw [mul_sum]
    refine sum_congr rfl fun i hi => ?_
    rw [descFactorial_pred_cast i (mem_range.1 hi), hinv i hi]
    ring
  push_cast
  rw [hcp, hpow, hchoose, hdm, hfm, mul_one, hsum]
  ring

/-! ### Part I, Theorem 2.6 -/

/-- `v_p(D) = 3` from `p^3 ∣ D` and `p^4 ∤ D`. -/
lemma padicValInt_eq_three_of_dvd {p : ℕ} [hp : Fact p.Prime] {D : ℤ} (h3 : (p : ℤ) ^ 3 ∣ D)
    (h4 : ¬ (p : ℤ) ^ 4 ∣ D) : padicValInt p D = 3 := by
  have hD : D ≠ 0 := fun h => h4 (h ▸ dvd_zero _)
  have a := (padicValInt_dvd_iff 3 D).1 h3
  have b : ¬ (D = 0 ∨ 4 ≤ padicValInt p D) := fun h => h4 ((padicValInt_dvd_iff 4 D).2 h)
  rcases a with a | a
  · exact absurd a hD
  · simp only [not_or, not_le] at b
    omega

/-- **Part I, Theorem 2.6 (the scalar criterion).** Let `m ≥ 3` be odd, `p > m` prime and `c = m!`, and let
`φ_{m,k} = phiCoeff O k` be the coefficients of `Φ_m`, for any total order `O` of the subsets of `{0, ..., m}`
(`phiCoeff_eq_of_order`). Then `p^3 ∣ D_{p+m}` and
`D_{p+m}/p^3 ≡ ((m-1)!)^2 (Σ_{j<p} (-1)^j j! c^{-j} φ_{m,m+1+j} - c^m/m) (mod p)`. -/
theorem scalar_criterion {p m : ℕ} [hp : Fact p.Prime] (hodd : Odd m) (hm : 3 ≤ m) (hmp : m < p)
    (O : BlockOrder (m - 1 + 2)) :
    (p : ℤ) ^ 3 ∣ signedLatinCount (p + m) ∧
      ((signedLatinCount (p + m) / (p : ℤ) ^ 3 : ℤ) : ZMod p) =
        ((m - 1)! : ZMod p) ^ 2 * (∑ j ∈ range p, (-1) ^ j * (j ! : ZMod p) * ((m ! : ZMod p)⁻¹) ^ j *
          (phiCoeff O (m + 1 + j) : ZMod p) - (m ! : ZMod p) ^ m / m) := by
  haveI : NeZero (p + m) := ⟨by omega⟩
  obtain ⟨-, -, h3, -, hD⟩ := fullLayer_corollary_zmod (p := p) (m := m) (n := p + m) hodd hm hmp rfl
  have hk : Even (m - 1) := Nat.Odd.sub_odd hodd odd_one
  have hc : m - 1 + 1 = m := by omega
  have hsmall := phiCoeff_small O hk (by omega)
  rw [hc] at hsmall
  have hegf := fullLayer_eq_sum_phiCoeff O hk (p + m)
  rw [hc] at hegf
  obtain ⟨-, harith⟩ := criterion_arith hodd hmp (phiCoeff O) hsmall
  refine ⟨h3, ?_⟩
  rw [hD, hegf, harith]
  have hm0 : (m : ZMod p) ≠ 0 := by
    rw [Ne, ZMod.natCast_eq_zero_iff]; exact fun h => absurd (Nat.le_of_dvd (by omega) h) (by omega)
  have hfac : (m ! : ZMod p) = m * ((m - 1)! : ZMod p) := by
    rw [← Nat.cast_mul, Nat.mul_factorial_pred (by omega)]
  rw [hfac]
  field_simp

/-- **Part I, Theorem 2.6**, last statement: if the right side of `scalar_criterion` is not `0` modulo `p`, then
`v_p(D_{p+m}) = 3`, and the Alon-Tarsi conjecture holds for `n = p + m`: `D_n ≠ 0`, `L_n^re - L_n^ro ≠ 0` and
`L_n^e - L_n^o ≠ 0`. -/
theorem scalar_criterion_conclusion {p m : ℕ} [hp : Fact p.Prime] (hodd : Odd m) (hm : 3 ≤ m) (hmp : m < p)
    (O : BlockOrder (m - 1 + 2))
    (hne : ((m - 1)! : ZMod p) ^ 2 * (∑ j ∈ range p, (-1) ^ j * (j ! : ZMod p) * ((m ! : ZMod p)⁻¹) ^ j *
      (phiCoeff O (m + 1 + j) : ZMod p) - (m ! : ZMod p) ^ m / m) ≠ 0) :
    ¬ (p : ℤ) ^ 4 ∣ signedLatinCount (p + m) ∧ padicValInt p (signedLatinCount (p + m)) = 3 ∧
      signedLatinCount (p + m) ≠ 0 ∧ alonTarsiNumber (p + m) ≠ 0 ∧ alonTarsiEvenOdd (p + m) ≠ 0 := by
  haveI : NeZero (p + m) := ⟨by omega⟩
  obtain ⟨h3, hD⟩ := scalar_criterion hodd hm hmp O
  obtain ⟨-, -, -, -, hD'⟩ := fullLayer_corollary_zmod (p := p) (m := m) (n := p + m) hodd hm hmp rfl
  have hp0 : (p : ℤ) ≠ 0 := Nat.cast_ne_zero.2 hp.out.ne_zero
  have hA2 : ¬ (p : ℤ) ^ 2 ∣ (fullLayerPoly (m - 1) (p + m)).eval 1 := by
    rintro ⟨x, hx⟩
    apply hne
    rw [← hD, hD', hx, sq, mul_assoc, Int.mul_ediv_cancel_left _ hp0]
    push_cast
    simp
  obtain ⟨-, h4, hD0, hAT⟩ := fullLayer_corollary_exact hp.out hodd hm hmp rfl hA2
  exact ⟨h4, padicValInt_eq_three_of_dvd h3 h4, hD0, hAT, (alonTarsiEvenOdd_ne_zero_iff _).2 hD0⟩

end AlonTarsiPPlus
