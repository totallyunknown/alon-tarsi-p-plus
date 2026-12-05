/-
Copyright (c) 2026 Nils Juenemann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Nils Juenemann
-/
import AlonTarsiOrders.ClassificationGF
import AlonTarsiOrders.ClassificationTransfer

/-!
# Decorated permutations: the weights of the cycles (Theorem 5.5, Section 5.4)

A decoration of a permutation `θ` assigns to every vertex a letter (`Letter = Fin 3 ⊕ Fin 2`): `σ`, `τ`, `B`
(`inl 0`, `inl 1`, `inl 2`) for a vertex of a cycle of `π` whose `π`-arc is an arc of `σ` only, of `τ` only, or
common, and `I`, `O` (`inr 0`, `inr 1`) for a vertex fixed by `π`, in `A'` or not. The weight of a decorated
permutation is `∏_C κ_C ∏_v Φ(λ v, λ (θ v))` (`decoWeight`): `Φ` is the transfer matrix `M6 = MU ⊕ Mr` on arcs
between moved vertices and the mark polynomial `wfix` at fixed points, and `κ_C` the signs of complete cycles.

* `sum_decoWeight_eq`: `∑_λ decoWeight θ λ = ∏_C cycleWeight n #C` (factorisation over the cycles, transfer
  matrices, `trace_combination_eq`).
-/

namespace AlonTarsiOrders

namespace ClassificationGF

open Finset Equiv ClassificationPowers

/-- The letters of a decoration. -/
abbrev Letter := Fin 3 ⊕ Fin 2

/-- The letters of vertices moved by `π`. -/
def SU : Finset Letter := {Sum.inl 0, Sum.inl 1, Sum.inl 2}

/-- The letters of vertices in `A_σ`. -/
def Ssig : Finset Letter := {Sum.inl 0, Sum.inl 2, Sum.inr 0}

/-- The letters of vertices in `A_τ`. -/
def Stau : Finset Letter := {Sum.inl 1, Sum.inl 2, Sum.inr 0}

/-- The transfer matrix on all letters. -/
noncomputable def M6 (n : ℕ) : Matrix Letter Letter LA := Matrix.fromBlocks (MU (αn n) (βn n)) 0 0 (Mr (αn n))

/-- The factor of an arc `v → θ v` with letters `p`, `c`; `fixed` says whether `θ v = v`. -/
noncomputable def Φ (n : ℕ) (fixed : Prop) [Decidable fixed] (p c : Letter) : LA :=
  if fixed then (if p = Sum.inr 1 ∧ c = Sum.inr 1 then wfix n else 0) else M6 n p c

/-- The sign `±1` attached to a cycle by a predicate on its letters. -/
def sgnIf (P : Prop) [Decidable P] : LA := if P then -1 else 1

/-- The sign of a word: `-1` for each of the conditions all letters in `SU`, in `Ssig`, in `Stau`. -/
def kappaW {l : ℕ} (w : Fin l → Letter) : LA :=
  sgnIf (∀ i, w i ∈ SU) * sgnIf (∀ i, w i ∈ Ssig) * sgnIf (∀ i, w i ∈ Stau)

/-! ### One cycle -/

theorem sgnIf_congr {P Q : Prop} [Decidable P] [Decidable Q] (h : P ↔ Q) : sgnIf P = sgnIf Q := by
  unfold sgnIf
  by_cases hP : P
  · rw [if_pos hP, if_pos (h.1 hP)]
  · rw [if_neg hP, if_neg (fun hQ => hP (h.2 hQ))]

theorem sgnIf_eq (P : Prop) [Decidable P] : sgnIf P = 1 - 2 * (if P then 1 else 0) := by
  unfold sgnIf; split_ifs <;> ring

theorem ite_and_one (P Q : Prop) [Decidable P] [Decidable Q] :
    (if P then (1 : LA) else 0) * (if Q then 1 else 0) = if P ∧ Q then 1 else 0 := by
  split_ifs <;> simp_all

theorem forall_and_mem {l : ℕ} (w : Fin l → Letter) (S T : Finset Letter) :
    ((∀ i, w i ∈ S) ∧ (∀ i, w i ∈ T)) ↔ ∀ i, w i ∈ S ∩ T := by
  simp only [Finset.mem_inter]; exact forall_and.symm

/-- The sum over the words with all letters in `S`, as a trace. -/
theorem sum_ite_forall (n k : ℕ) (S : Finset Letter) :
    ∑ w : Fin (k + 1) → Letter, (if ∀ i, w i ∈ S then (1 : LA) else 0) *
      ∏ i, M6 n (w i) (w (finRotate (k + 1) i)) = ((maskCols S (M6 n)) ^ (k + 1)).trace := by
  rw [← sum_forall_mem_eq_trace]
  refine Finset.sum_congr rfl fun w _ => ?_
  split_ifs <;> simp

theorem maskCols_fromBlocks {m o : Type*} [Fintype m] [DecidableEq m] [Fintype o] [DecidableEq o]
    (A : Matrix m m LA) (D : Matrix o o LA) (S : Finset (m ⊕ o)) :
    maskCols S (Matrix.fromBlocks A 0 0 D) =
      Matrix.fromBlocks (maskCols (S.preimage Sum.inl Sum.inl_injective.injOn) A) 0 0
        (maskCols (S.preimage Sum.inr Sum.inr_injective.injOn) D) := by
  refine Matrix.ext fun i j => ?_
  rcases i with i | i <;> rcases j with j | j <;> simp [maskCols, Matrix.fromBlocks]

section Masks

variable (a b : ℚ)

/-- Proof of a column mask identity entry by entry. -/
macro "mask_tac" : tactic => `(tactic| (refine Matrix.ext fun i j => ?_; fin_cases i <;> fin_cases j <;>
  simp [maskCols, SU, Ssig, Stau, MU, MUs, MUt, MUB, Mr, MrI, ← mkA_zero]))

theorem mU_SU : maskCols (SU.preimage Sum.inl Sum.inl_injective.injOn) (MU a b) = MU a b := by mask_tac
theorem mr_SU : maskCols (SU.preimage Sum.inr Sum.inr_injective.injOn) (Mr a) = 0 := by mask_tac
theorem mU_Ssig : maskCols (Ssig.preimage Sum.inl Sum.inl_injective.injOn) (MU a b) = MUs a b := by mask_tac
theorem mr_Ssig : maskCols (Ssig.preimage Sum.inr Sum.inr_injective.injOn) (Mr a) = MrI a := by mask_tac
theorem mU_Stau : maskCols (Stau.preimage Sum.inl Sum.inl_injective.injOn) (MU a b) = MUt a b := by mask_tac
theorem mr_Stau : maskCols (Stau.preimage Sum.inr Sum.inr_injective.injOn) (Mr a) = MrI a := by mask_tac
theorem mU_SUs : maskCols ((SU ∩ Ssig).preimage Sum.inl Sum.inl_injective.injOn) (MU a b) = MUs a b := by
  mask_tac
theorem mr_SUs : maskCols ((SU ∩ Ssig).preimage Sum.inr Sum.inr_injective.injOn) (Mr a) = 0 := by mask_tac
theorem mU_SUt : maskCols ((SU ∩ Stau).preimage Sum.inl Sum.inl_injective.injOn) (MU a b) = MUt a b := by
  mask_tac
theorem mr_SUt : maskCols ((SU ∩ Stau).preimage Sum.inr Sum.inr_injective.injOn) (Mr a) = 0 := by mask_tac
theorem mU_Sst : maskCols ((Ssig ∩ Stau).preimage Sum.inl Sum.inl_injective.injOn) (MU a b) = MUB a b := by
  mask_tac
theorem mr_Sst : maskCols ((Ssig ∩ Stau).preimage Sum.inr Sum.inr_injective.injOn) (Mr a) = MrI a := by
  mask_tac
theorem mU_S3 : maskCols ((SU ∩ Ssig ∩ Stau).preimage Sum.inl Sum.inl_injective.injOn) (MU a b) = MUB a b := by
  mask_tac
theorem mr_S3 : maskCols ((SU ∩ Ssig ∩ Stau).preimage Sum.inr Sum.inr_injective.injOn) (Mr a) = 0 := by
  mask_tac

end Masks

/-- **The weight of a cycle of length `k + 2` of moved vertices.** -/
theorem sum_word_moved (n k : ℕ) (hn : 4 ≤ n) :
    ∑ w : Fin (k + 1 + 1) → Letter, kappaW w * ∏ i, M6 n (w i) (w (finRotate (k + 1 + 1) i)) =
      cycW (αn n) (βn n) (k + 2) := by
  have hn' : (4 : ℚ) ≤ n := by exact_mod_cast hn
  have hd : αn n + 2 * βn n ≠ 0 := by
    have h1 : 0 < αn n := by rw [αn]; exact div_pos one_pos (by linarith)
    have h2 : 0 < βn n := by rw [βn]; exact div_pos one_pos (mul_pos (by linarith) (by linarith))
    linarith
  rw [← trace_combination_eq hd]
  simp only [kappaW, sgnIf_eq]
  have e : ∀ w : Fin (k + 1 + 1) → Letter,
      (1 - 2 * (if ∀ i, w i ∈ SU then (1 : LA) else 0)) * (1 - 2 * (if ∀ i, w i ∈ Ssig then 1 else 0)) *
        (1 - 2 * (if ∀ i, w i ∈ Stau then 1 else 0)) =
      1 - 2 * (if ∀ i, w i ∈ SU then 1 else 0) - 2 * (if ∀ i, w i ∈ Ssig then 1 else 0) -
        2 * (if ∀ i, w i ∈ Stau then 1 else 0) + 4 * (if ∀ i, w i ∈ SU ∩ Ssig then 1 else 0) +
        4 * (if ∀ i, w i ∈ SU ∩ Stau then 1 else 0) + 4 * (if ∀ i, w i ∈ Ssig ∩ Stau then 1 else 0) -
        8 * (if ∀ i, w i ∈ SU ∩ Ssig ∩ Stau then 1 else 0) := by
    intro w
    simp only [← forall_and_mem]
    by_cases h1 : ∀ i, w i ∈ SU <;> by_cases h2 : ∀ i, w i ∈ Ssig <;> by_cases h3 : ∀ i, w i ∈ Stau <;>
      simp only [h1, h2, h3, and_self, and_true, true_and, and_false, false_and, if_true, if_false] <;> norm_num
  set P : (Fin (k + 1 + 1) → Letter) → LA := fun w => ∏ i, M6 n (w i) (w (finRotate (k + 1 + 1) i)) with hP
  have e' : ∀ w : Fin (k + 1 + 1) → Letter, (1 - 2 * (if ∀ i, w i ∈ SU then (1 : LA) else 0)) *
      (1 - 2 * (if ∀ i, w i ∈ Ssig then 1 else 0)) * (1 - 2 * (if ∀ i, w i ∈ Stau then 1 else 0)) * P w =
      P w - 2 * ((if ∀ i, w i ∈ SU then 1 else 0) * P w) - 2 * ((if ∀ i, w i ∈ Ssig then 1 else 0) * P w) -
        2 * ((if ∀ i, w i ∈ Stau then 1 else 0) * P w) + 4 * ((if ∀ i, w i ∈ SU ∩ Ssig then 1 else 0) * P w) +
        4 * ((if ∀ i, w i ∈ SU ∩ Stau then 1 else 0) * P w) +
        4 * ((if ∀ i, w i ∈ Ssig ∩ Stau then 1 else 0) * P w) -
        8 * ((if ∀ i, w i ∈ SU ∩ Ssig ∩ Stau then 1 else 0) * P w) := by
    intro w; rw [e w]; ring
  rw [Finset.sum_congr rfl fun w _ => e' w]
  simp only [Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum, hP]
  have hall : ∑ w : Fin (k + 1 + 1) → Letter, ∏ i, M6 n (w i) (w (finRotate (k + 1 + 1) i)) =
      ((M6 n) ^ (k + 1 + 1)).trace := (trace_pow_succ_eq_sum (M6 n) (k + 1)).symm
  rw [hall]
  rw [sum_ite_forall n (k + 1) SU, sum_ite_forall n (k + 1) Ssig, sum_ite_forall n (k + 1) Stau,
    sum_ite_forall n (k + 1) (SU ∩ Ssig), sum_ite_forall n (k + 1) (SU ∩ Stau), sum_ite_forall n (k + 1) (Ssig ∩ Stau),
    sum_ite_forall n (k + 1) (SU ∩ Ssig ∩ Stau)]
  simp only [M6, maskCols_fromBlocks]
  simp only [trace_fromBlocks_pow (R := LA)]
  rw [mU_SU, mr_SU, mU_Ssig, mr_Ssig, mU_Stau, mr_Stau, mU_SUs, mr_SUs, mU_SUt, mr_SUt, mU_Sst, mr_Sst,
    mU_S3, mr_S3, zero_pow (by omega), Matrix.trace_zero]
  have h2 : ∀ x : LA, (2 : ℚ) • x = 2 * x := fun x => by rw [two_smul, two_mul]
  have h4 : ∀ x : LA, (4 : ℚ) • x = 4 * x := fun x => by
    rw [show (4 : ℚ) • x = (2 : ℚ) • ((2 : ℚ) • x) by rw [smul_smul]; norm_num, h2, h2]; ring
  rw [h2, h2, h4]
  ring

/-- **The weight of a fixed point of `θ`.** -/
theorem sum_word_fixed (n : ℕ) :
    ∑ w : Fin 1 → Letter, kappaW w * ∏ i, Φ n True (w i) (w (finRotate 1 i)) = wfix n := by
  rw [← (Equiv.funUnique (Fin 1) Letter).symm.sum_comp]
  simp [Φ, kappaW, sgnIf, Fintype.sum_sum_type, Fin.sum_univ_three, Fin.sum_univ_two, SU, Ssig, Stau]

/-! ### Decorated permutations -/

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- The sign of a cycle `C` of `θ` under a decoration `λ`. -/
def kappaC (C : Finset V) (lam : V → Letter) : LA :=
  sgnIf (∀ v ∈ C, lam v ∈ SU) * sgnIf (∀ v ∈ C, lam v ∈ Ssig) * sgnIf (∀ v ∈ C, lam v ∈ Stau)

/-- The weight of a decorated permutation. -/
noncomputable def decoWeight (n : ℕ) (θ : Perm V) (lam : V → Letter) : LA :=
  ∏ C ∈ cycleSets θ, (kappaC C lam * ∏ v ∈ C, Φ n (θ v = v) (lam v) (lam (θ v)))

theorem card_cycleSet (θ : Perm V) (v₀ : V) : #(cycleSet θ v₀) = Function.minimalPeriod θ v₀ := by
  have := sum_range_minimalPeriod (M := ℕ) θ (fun _ => 1) v₀
  simp only [Finset.sum_const, Finset.card_range, smul_eq_mul, mul_one] at this
  exact this.symm

/-- **Factorisation of the decorated sum.** -/
theorem sum_decoWeight_eq (n : ℕ) (hn : 4 ≤ n) (θ : Perm V) :
    ∑ lam : V → Letter, decoWeight n θ lam = ∏ C ∈ cycleSets θ, cycleWeight n #C := by
  have hmem : ∀ C ∈ cycleSets θ, ∀ v ∈ C, θ v ∈ C := by
    intro C hC v hv
    rw [eq_cycleSet_of_mem hC hv, mem_cycleSet]
    exact (Perm.SameCycle.refl _ _).trans (Perm.sameCycle_apply_right.2 (Perm.SameCycle.refl _ _))
  simp only [decoWeight]
  rw [sum_prod_cycleSets_eq_prod_sum (Sum.inr 1) θ
    (fun C lam => kappaC C lam * ∏ v ∈ C, Φ n (θ v = v) (lam v) (lam (θ v)))]
  · refine Finset.prod_congr rfl fun C hC => ?_
    obtain ⟨v₀, rfl⟩ := mem_cycleSets.1 hC
    obtain ⟨k, hk⟩ : ∃ k, Function.minimalPeriod θ v₀ = k + 1 :=
      ⟨_, (Nat.succ_pred_eq_of_pos (minimalPeriod_pos_perm θ v₀)).symm⟩
    rw [card_cycleSet, hk]
    have hsurj : ∀ v ∈ cycleSet θ v₀, ∃ i : Fin (k + 1), cyclePoint θ v₀ i = v :=
      fun v hv => exists_cyclePoint_eq θ v₀ hk hv
    have hfix : ∀ i : Fin (k + 1), (θ (cyclePoint θ v₀ i) = cyclePoint θ v₀ i) ↔ k = 0 := by
      intro i
      rw [apply_cyclePoint θ v₀ hk]
      constructor
      · intro h
        have := cyclePoint_injective θ v₀ hk h
        rcases k with _ | k
        · rfl
        · exfalso
          rw [finRotate_succ_apply] at this
          have h' : i + 1 = i + 0 := by rw [add_zero]; exact this
          have h1 := Fin.one_eq_zero_iff.1 (add_left_cancel h')
          omega
      · rintro rfl
        exact congrArg _ (Fin.ext (by have h1 := ((finRotate (0 + 1)) i).2; have h2 := i.2; omega))
    have hG : ∀ lam : V → Letter, kappaC (cycleSet θ v₀) lam *
        ∏ v ∈ cycleSet θ v₀, Φ n (θ v = v) (lam v) (lam (θ v)) =
        (fun w : Fin (k + 1) → Letter => kappaW w * ∏ i, Φ n (k = 0) (w i) (w (finRotate (k + 1) i)))
          (fun i => lam (cyclePoint θ v₀ i)) := by
      intro lam
      have hall : ∀ P : Letter → Prop, (∀ v ∈ cycleSet θ v₀, P (lam v)) ↔
          ∀ i : Fin (k + 1), P (lam (cyclePoint θ v₀ i)) := by
        intro P
        constructor
        · intro h i; exact h _ (cyclePoint_mem θ v₀ i)
        · intro h v hv; obtain ⟨i, rfl⟩ := hsurj v hv; exact h i
      simp only [kappaC, kappaW, sgnIf, hall]
      congr 1
      rw [prod_cycleSet_eq_prod_fin θ v₀ hk]
      refine Finset.prod_congr rfl fun i _ => ?_
      simp only [Φ, hfix i]
      simp only [apply_cyclePoint θ v₀ hk]
    simp_rw [hG]
    refine (sum_supported_cycleSet_eq (Sum.inr 1) θ v₀ hk
      (fun w => kappaW w * ∏ i, Φ n (k = 0) (w i) (w (finRotate (k + 1) i)))).trans ?_
    rcases k with _ | k
    · simp only [cycleWeight, if_true]
      convert sum_word_fixed n using 3
    · have h1 : k + 1 + 1 ≠ 1 := by omega
      simp only [cycleWeight, h1, if_false, show k + 1 ≠ 0 by omega]
      simp only [Φ, if_false]
      exact sum_word_moved n k hn
  · intro C hC f g hfg
    have hθ : ∀ v ∈ C, f (θ v) = g (θ v) := fun v hv => hfg _ (hmem C hC v hv)
    have hk : kappaC C f = kappaC C g := by
      simp only [kappaC]
      rw [sgnIf_congr (forall₂_congr fun v hv => by rw [hfg v hv] : (∀ v ∈ C, f v ∈ SU) ↔ ∀ v ∈ C, g v ∈ SU),
        sgnIf_congr (forall₂_congr fun v hv => by rw [hfg v hv] : (∀ v ∈ C, f v ∈ Ssig) ↔ ∀ v ∈ C, g v ∈ Ssig),
        sgnIf_congr (forall₂_congr fun v hv => by rw [hfg v hv] : (∀ v ∈ C, f v ∈ Stau) ↔ ∀ v ∈ C, g v ∈ Stau)]
    rw [hk]
    congr 1
    exact Finset.prod_congr rfl fun v hv => by rw [hfg v hv, hθ v hv]

end ClassificationGF


end AlonTarsiOrders
