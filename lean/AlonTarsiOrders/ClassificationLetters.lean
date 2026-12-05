/-
Copyright (c) 2026 Nils Juenemann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Nils Juenemann
-/
import AlonTarsiOrders.ClassificationTheta
import AlonTarsiOrders.ClassificationCycles
import AlonTarsiOrders.ClassificationMarks

/-!
# The Leibniz sum as a sum over decorated permutations (Theorem 5.5, Section 5.4)

For a permutation `θ`, the configurations `(U, B_σ, D, A')` of `leibnizSum_eq_theta` are encoded by decorations
`λ : V → Letter`: `σ` on `B_σ \ D`, `τ` on `U \ (B_σ ∪ D)`, `B` on `D`, `I` on `A'`, `O` elsewhere (the two choices
of `B_σ` on `D` give a factor `2` per letter `B`). The summand becomes `L(decoWeight n θ λ)`, and decorations not
coming from a configuration have weight `0` (`theta_sum_eq`).

* `card_cycleType_restrictPerm`: the number of cycles of `θ|_X` is the number of cycles of `θ` inside `X`.
* `Φ_eq_brk`: the transfer matrix entries are the local factors (signs, starts, `ψ_v` with marks).
-/

namespace AlonTarsiOrders

namespace ClassificationGF

open Finset Equiv ClassificationPowers

/-! ### Cycles of a restriction -/

section CycleCount

variable {V : Type*} [Fintype V] [DecidableEq V]

theorem restrictPerm_pow_apply {θ : Perm V} {X : Finset V} (h : ∀ v, θ v ∈ X ↔ v ∈ X) {v : V} (hv : v ∈ X)
    (k : ℕ) : (restrictPerm θ X h ^ k) v = (θ ^ k) v ∧ (θ ^ k) v ∈ X := by
  induction k with
  | zero => simp [hv]
  | succ k ih =>
    rw [pow_succ', Perm.mul_apply, ih.1, restrictPerm_apply_of_mem h ih.2, pow_succ', Perm.mul_apply]
    exact ⟨rfl, (h _).2 ih.2⟩

theorem sameCycle_restrictPerm_iff {θ : Perm V} {X : Finset V} (h : ∀ v, θ v ∈ X ↔ v ∈ X) {v w : V}
    (hv : v ∈ X) : (restrictPerm θ X h).SameCycle v w ↔ θ.SameCycle v w := by
  constructor
  · intro hs
    obtain ⟨k, hk⟩ := hs.exists_nat_pow_eq
    rw [(restrictPerm_pow_apply h hv k).1] at hk
    exact ⟨k, by rw [zpow_natCast]; exact hk⟩
  · intro hs
    obtain ⟨k, hk⟩ := hs.exists_nat_pow_eq
    rw [← (restrictPerm_pow_apply h hv k).1] at hk
    exact ⟨k, by rw [zpow_natCast]; exact hk⟩

theorem cycleSet_subset_of_mem {θ : Perm V} {X : Finset V} (h : ∀ v, θ v ∈ X ↔ v ∈ X) {v : V} (hv : v ∈ X) :
    cycleSet θ v ⊆ X := by
  intro w hw
  obtain ⟨k, rfl⟩ := (mem_cycleSet.1 hw).exists_nat_pow_eq
  exact (restrictPerm_pow_apply h hv k).2

/-- **Cycles of a restriction.** For a `θ`-invariant `X ⊆ supp θ`, the number of cycles of `θ|_X` is the number
of cycles of `θ` contained in `X`. -/
theorem card_cycleType_restrictPerm {θ : Perm V} {X : Finset V} (h : ∀ v, θ v ∈ X ↔ v ∈ X)
    (hX : X ⊆ θ.support) :
    Multiset.card (restrictPerm θ X h).cycleType = #((cycleSets θ).filter (· ⊆ X)) := by
  set σ := restrictPerm θ X h
  have hW := prod_cycleSets_eq_permWeight (A := ℚ) (fun l => if 2 ≤ l then 2 else 1) σ
  rw [ClassificationEGF.permWeight] at hW
  have hct : ∀ l ∈ σ.cycleType, (fun l : ℕ => if 2 ≤ l then (2 : ℚ) else 1) l = 2 := fun l hl => by
    simp [Perm.two_le_of_mem_cycleType hl]
  rw [Multiset.map_congr rfl hct, Multiset.map_const', Multiset.prod_replicate, if_neg (by omega), one_pow,
    mul_one, Finset.prod_ite, Finset.prod_const, Finset.prod_const_one, mul_one] at hW
  have hfilt : (cycleSets σ).filter (fun C => 2 ≤ #C) = (cycleSets θ).filter (· ⊆ X) := by
    ext C
    simp only [Finset.mem_filter]
    constructor
    · rintro ⟨hC, h2⟩
      obtain ⟨v, rfl⟩ := mem_cycleSets.1 hC
      by_cases hv : v ∈ X
      · have : cycleSet σ v = cycleSet θ v := by
          ext w; simp only [mem_cycleSet]; exact sameCycle_restrictPerm_iff h hv
        rw [this]
        exact ⟨cycleSet_mem_cycleSets θ v, cycleSet_subset_of_mem h hv⟩
      · exfalso
        have hfix : σ v = v := restrictPerm_apply_of_notMem h hv
        have : cycleSet σ v = {v} := by
          ext w
          simp only [mem_cycleSet, Finset.mem_singleton]
          exact ⟨fun hw => (hw.eq_of_left hfix).symm, fun hw => hw ▸ Perm.SameCycle.refl _ _⟩
        rw [this, Finset.card_singleton] at h2
        omega
    · rintro ⟨hC, hCX⟩
      obtain ⟨v, rfl⟩ := mem_cycleSets.1 hC
      have hv : v ∈ X := hCX (self_mem_cycleSet θ v)
      have : cycleSet σ v = cycleSet θ v := by
        ext w; simp only [mem_cycleSet]; exact sameCycle_restrictPerm_iff h hv
      refine ⟨this ▸ cycleSet_mem_cycleSets σ v, ?_⟩
      have hθv : θ v ≠ v := Perm.mem_support.1 (hX hv)
      have h1 : v ∈ cycleSet θ v := self_mem_cycleSet θ v
      have h2 : θ v ∈ cycleSet θ v := mem_cycleSet.2 (Perm.sameCycle_apply_right.2 (Perm.SameCycle.refl _ _))
      exact Finset.one_lt_card.2 ⟨v, h1, θ v, h2, hθv.symm⟩
  rw [hfilt] at hW
  exact (Nat.pow_right_injective (le_refl 2) (by exact_mod_cast hW)).symm

theorem subset_fullCycles_iff (θ : Perm V) (A : Finset V) {C : Finset V} (hC : C ∈ cycleSets θ) :
    C ⊆ fullCycles θ A ↔ C ⊆ A := by
  obtain ⟨v, rfl⟩ := mem_cycleSets.1 hC
  constructor
  · exact fun h => h.trans (fullCycles_subset θ A)
  · intro h w hw
    rw [mem_fullCycles]
    refine ⟨h hw, fun k => h ?_⟩
    exact mem_cycleSet.2 ((mem_cycleSet.1 hw).trans (Perm.sameCycle_pow_right.2 (Perm.SameCycle.refl _ _)))

end CycleCount

/-! ### Local factors -/

section Local

/-- `leibPsi` as a function of the five conditions `π v = v`, `v ∈ W_σ`, `v ∈ W_τ`, `μ_σ = v`, `μ_τ = v`. -/
noncomputable def lpsi (n : ℕ) (fx wσ wτ mσ mτ : Prop) [Decidable fx] [Decidable wσ] [Decidable wτ]
    [Decidable mσ] [Decidable mτ] : ℚ :=
  (if fx then 1 / ((n : ℚ) - 3) - ladderA n ^ 2 * ((n : ℚ) - 1) ^ 2 / n else ladderKappa n) *
      (if wσ then 1 else if mσ then -1 else 0 + 1) * (if wτ then 1 else if mτ then -1 else 0 + 1) +
    (if fx then (n : ℚ) else 1) *
      (if wσ then (if fx then ladderA n * ((n : ℚ) - 1) / n else ladderA n) else
        if mσ then -(if fx then ladderA n * ((n : ℚ) - 1) / n else ladderA n) else
          1 + (if fx then ladderA n * ((n : ℚ) - 1) / n else ladderA n)) *
      (if wτ then (if fx then ladderA n * ((n : ℚ) - 1) / n else ladderA n) else
        if mτ then -(if fx then ladderA n * ((n : ℚ) - 1) / n else ladderA n) else
          1 + (if fx then ladderA n * ((n : ℚ) - 1) / n else ladderA n))

theorem leibPsi_eq_lpsi {n : ℕ} (π : Perm (Fin n)) (Wσ Wτ : Finset (Fin n)) (μσ μτ : Option (Fin n))
    (v : Fin n) : leibPsi n π Wσ Wτ μσ μτ v = lpsi n (π v = v) (v ∈ Wσ) (v ∈ Wτ) (μσ = some v) (μτ = some v) :=
  rfl

/-- The sign of a letter: `-1` for a vertex moved by `π`, `-2` more for `B` (sign and two choices of the layer),
`-1` for `I`. -/
def sgnL (c : Letter) : LA :=
  mkA ((if c ∈ SU then -1 else 1) * (if c = Sum.inr 0 then -1 else 1) * (if c = Sum.inl 2 then -2 else 1)) 0 0 0

/-- The start factor of `σ`: `-s` if the head is in `A_σ` and the tail is not. -/
def stS (p c : Letter) : LA := if c ∈ Ssig ∧ p ∉ Ssig then mkA 0 0 (-1) 0 else mkA 1 0 0 0

/-- The start factor of `τ`. -/
def stT (p c : Letter) : LA := if c ∈ Stau ∧ p ∉ Stau then mkA 0 (-1) 0 0 else mkA 1 0 0 0

/-- The vertex factor `Ψ_v` in terms of the letters of the tail `p` and the head `c`. -/
noncomputable def psiL (n : ℕ) (p c : Letter) : LA :=
  mkA (lpsi n (c ∉ SU) (c ∈ Ssig ∨ p ∈ Ssig) (c ∈ Stau ∨ p ∈ Stau) False False)
    (if c ∈ Stau ∨ p ∈ Stau then 0 else lpsi n (c ∉ SU) (c ∈ Ssig ∨ p ∈ Ssig) (c ∈ Stau ∨ p ∈ Stau) False True)
    (if c ∈ Ssig ∨ p ∈ Ssig then 0 else lpsi n (c ∉ SU) (c ∈ Ssig ∨ p ∈ Ssig) (c ∈ Stau ∨ p ∈ Stau) True False)
    (if c ∈ Ssig ∨ p ∈ Ssig then 0 else if c ∈ Stau ∨ p ∈ Stau then 0 else
      lpsi n (c ∉ SU) (c ∈ Ssig ∨ p ∈ Ssig) (c ∈ Stau ∨ p ∈ Stau) True True)

/-- The local factor of an arc with tail letter `p` and head letter `c`. -/
noncomputable def brk (n : ℕ) (p c : Letter) : LA := sgnL c * stS p c * stT p c * psiL n p c

set_option hygiene false in
/-- Entry-by-entry comparison. -/
macro "brk_tac" : tactic => `(tactic| (
  simp [Φ, M6, MU, Mr, wfix, brk, sgnL, stS, stT, psiL, lpsi, SU, Ssig, Stau, αn, βn, ladderA, ladderKappa,
    Matrix.fromBlocks] <;>
  (try rw [mkA_inj]) <;> (try refine ⟨?_, ?_, ?_, ?_⟩) <;> field_simp <;> ring))

theorem Φ_eq_brk_U {n : ℕ} (hn : 4 ≤ n) (p c : Letter) (hp : p ∈ SU) (hc : c ∈ SU) :
    Φ n False p c = brk n p c := by
  have hn' : (4 : ℚ) ≤ n := by exact_mod_cast hn
  have h0 : (n : ℚ) ≠ 0 := by intro h; linarith
  have h2 : (n : ℚ) - 2 ≠ 0 := by intro h; linarith
  have h3 : (n : ℚ) - 3 ≠ 0 := by intro h; linarith
  rcases p with p | p <;> rcases c with c | c <;> simp [SU] at hp hc <;> fin_cases p <;> fin_cases c <;> brk_tac

theorem Φ_eq_brk_r {n : ℕ} (hn : 4 ≤ n) (p c : Letter) (hp : p ∉ SU) (hc : c ∉ SU)
    (hO : ¬(p = Sum.inr 1 ∧ c = Sum.inr 1)) : Φ n False p c = brk n p c := by
  have hn' : (4 : ℚ) ≤ n := by exact_mod_cast hn
  have h0 : (n : ℚ) ≠ 0 := by intro h; linarith
  have h2 : (n : ℚ) - 2 ≠ 0 := by intro h; linarith
  have h3 : (n : ℚ) - 3 ≠ 0 := by intro h; linarith
  rcases p with p | p <;> rcases c with c | c <;> simp [SU] at hp hc <;> fin_cases p <;> fin_cases c <;>
    simp at hp hc hO <;> brk_tac

theorem Φ_eq_brk_fix {n : ℕ} (hn : 4 ≤ n) : Φ n True (Sum.inr 1) (Sum.inr 1) = brk n (Sum.inr 1) (Sum.inr 1) := by
  have hn' : (4 : ℚ) ≤ n := by exact_mod_cast hn
  have h0 : (n : ℚ) ≠ 0 := by intro h; linarith
  have h2 : (n : ℚ) - 2 ≠ 0 := by intro h; linarith
  have h3 : (n : ℚ) - 3 ≠ 0 := by intro h; linarith
  brk_tac

end Local

/-! ### One configuration -/

section Config

variable {n : ℕ}

open Classical in
/-- The summand of `leibnizSum_eq_theta`. -/
noncomputable def thetaTerm (n : ℕ) (θ : Perm (Fin n)) (U Bσ D A' : Finset (Fin n)) : ℚ :=
  (-1) ^ (#D + #A') * ((Perm.sign (restrictPermOf θ U) : ℤ) : ℚ) *
    ((-1) ^ ((restrictPerm θ (fullCycles θ ((Bσ ∪ D) ∪ A')) (fullCycles_invariant θ _)).cycleType.card +
        #(restrictStarts θ ((Bσ ∪ D) ∪ A'))) *
      (-1) ^ ((restrictPerm θ (fullCycles θ (((U \ Bσ) ∪ D) ∪ A')) (fullCycles_invariant θ _)).cycleType.card +
        #(restrictStarts θ (((U \ Bσ) ∪ D) ∪ A')))) *
    ∑ μσ ∈ markSet (((Bσ ∪ D) ∪ A') ∪ ((Bσ ∪ D) ∪ A').image θ) #(restrictStarts θ ((Bσ ∪ D) ∪ A')),
      ∑ μτ ∈ markSet ((((U \ Bσ) ∪ D) ∪ A') ∪ (((U \ Bσ) ∪ D) ∪ A').image θ)
          #(restrictStarts θ (((U \ Bσ) ∪ D) ∪ A')),
        ∏ v, leibPsi n (restrictPermOf θ U) (((Bσ ∪ D) ∪ A') ∪ ((Bσ ∪ D) ∪ A').image θ)
          ((((U \ Bσ) ∪ D) ∪ A') ∪ (((U \ Bσ) ∪ D) ∪ A').image θ) μσ μτ v

/-- The decoration of a configuration. -/
def enc (U B D A : Finset (Fin n)) (v : Fin n) : Letter :=
  if v ∈ D then Sum.inl 2 else if v ∈ B then Sum.inl 0 else if v ∈ U then Sum.inl 1 else
    if v ∈ A then Sum.inr 0 else Sum.inr 1

theorem Lfun_scalar (r : ℚ) (x : LA) : Lfun (mkA r 0 0 0 * x) = r * Lfun x := by
  rw [eq_mkA x, mkA_mul]; simp [Lfun]; ring

theorem prod_mkA_scalar {ι : Type*} (s : Finset ι) (f : ι → ℚ) :
    ∏ i ∈ s, mkA (f i) 0 0 0 = mkA (∏ i ∈ s, f i) 0 0 0 := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [← mkA_one]
  | @insert a s ha ih => rw [Finset.prod_insert ha, Finset.prod_insert ha, ih, mkA_mul]; simp

theorem prod_ite_card {ι : Type*} [Fintype ι] (P : ι → Prop) [DecidablePred P] (a : LA) :
    ∏ i, (if P i then a else 1) = a ^ #(univ.filter P) := by
  rw [Finset.prod_ite, Finset.prod_const, Finset.prod_const_one, mul_one]

theorem prod_ite_card_ℚ {ι : Type*} [Fintype ι] (P : ι → Prop) [DecidablePred P] (a : ℚ) :
    ∏ i, (if P i then a else 1) = a ^ #(univ.filter P) := by
  rw [Finset.prod_ite, Finset.prod_const, Finset.prod_const_one, mul_one]

theorem decoWeight_eq_mul (θ : Perm (Fin n)) (lam : Fin n → Letter) :
    decoWeight n θ lam = (∏ C ∈ cycleSets θ, kappaC C lam) *
      ∏ v, Φ n (θ v = v) (lam v) (lam (θ v)) := by
  rw [decoWeight, Finset.prod_mul_distrib]
  congr 1
  have := Finset.prod_biUnion (pairwiseDisjoint_cycleSets θ) (f := fun v => Φ n (θ v = v) (lam v) (lam (θ v)))
  rw [biUnion_cycleSets] at this
  simpa [id] using this.symm

theorem prod_kappaC (θ : Perm (Fin n)) (lam : Fin n → Letter) :
    ∏ C ∈ cycleSets θ, kappaC C lam = mkA ((-1) ^ (#((cycleSets θ).filter (· ⊆ univ.filter (lam · ∈ SU))) +
      #((cycleSets θ).filter (· ⊆ univ.filter (lam · ∈ Ssig))) +
      #((cycleSets θ).filter (· ⊆ univ.filter (lam · ∈ Stau))))) 0 0 0 := by
  have h : ∀ (S : Finset Letter) C [Decidable (∀ v ∈ C, lam v ∈ S)], sgnIf (∀ v ∈ C, lam v ∈ S) =
      mkA (if C ⊆ univ.filter (lam · ∈ S) then -1 else 1) 0 0 0 := by
    intro S C _
    have : (∀ v ∈ C, lam v ∈ S) ↔ C ⊆ univ.filter (lam · ∈ S) := by
      simp [Finset.subset_iff]
    rw [sgnIf_congr this, sgnIf]
    split_ifs
    · exact LA_ext (by simp) (by simp) (by simp) (by simp)
    · exact mkA_one
  simp only [kappaC, Finset.prod_mul_distrib]
  simp only [h]
  rw [prod_mkA_scalar, prod_mkA_scalar, prod_mkA_scalar]
  simp only [mkA_mul, mul_zero, zero_mul, add_zero]
  congr 1
  rw [Finset.prod_ite, Finset.prod_ite, Finset.prod_ite]
  simp only [Finset.prod_const, Finset.prod_const_one, mul_one]
  ring

/-- The hypotheses on a configuration `(U, B, D, A')` of `θ`. -/
structure ValidConfig (θ : Perm (Fin n)) (U B D A : Finset (Fin n)) : Prop where
  inv : ∀ v, θ v ∈ U ↔ v ∈ U
  supp : U ⊆ θ.support
  hD : D ⊆ U
  hB : B ⊆ U \ D
  hA : A ⊆ θ.support \ U
  closure : IsClosure (restrictPermOf θ (θ.support \ U)) A

section Valid

variable {θ : Perm (Fin n)} {U B D A : Finset (Fin n)} (hv : ValidConfig θ U B D A)
include hv

theorem enc_SU (v : Fin n) : enc U B D A v ∈ SU ↔ v ∈ U := by
  have h1 := @hv.hD v; have h2 := @hv.hB v; have h3 := @hv.hA v
  simp only [Finset.mem_sdiff] at h2 h3
  by_cases a : v ∈ D <;> by_cases b : v ∈ B <;> by_cases c : v ∈ U <;> by_cases d : v ∈ A <;>
    simp_all [enc, SU]

theorem enc_Ssig (v : Fin n) : enc U B D A v ∈ Ssig ↔ v ∈ (B ∪ D) ∪ A := by
  have h1 := @hv.hD v; have h2 := @hv.hB v; have h3 := @hv.hA v
  simp only [Finset.mem_sdiff] at h2 h3
  by_cases a : v ∈ D <;> by_cases b : v ∈ B <;> by_cases c : v ∈ U <;> by_cases d : v ∈ A <;>
    simp_all [enc, Ssig]

theorem enc_Stau (v : Fin n) : enc U B D A v ∈ Stau ↔ v ∈ ((U \ B) ∪ D) ∪ A := by
  have h1 := @hv.hD v; have h2 := @hv.hB v; have h3 := @hv.hA v
  simp only [Finset.mem_sdiff] at h2 h3
  by_cases a : v ∈ D <;> by_cases b : v ∈ B <;> by_cases c : v ∈ U <;> by_cases d : v ∈ A <;>
    simp_all [enc, Stau]

theorem enc_I (v : Fin n) : enc U B D A v = Sum.inr 0 ↔ v ∈ A := by
  have h1 := @hv.hD v; have h2 := @hv.hB v; have h3 := @hv.hA v
  simp only [Finset.mem_sdiff] at h2 h3
  by_cases a : v ∈ D <;> by_cases b : v ∈ B <;> by_cases c : v ∈ U <;> by_cases d : v ∈ A <;>
    simp_all [enc]

theorem enc_B (v : Fin n) : enc U B D A v = Sum.inl 2 ↔ v ∈ D := by
  by_cases a : v ∈ D <;> by_cases b : v ∈ B <;> by_cases c : v ∈ U <;> by_cases d : v ∈ A <;>
    simp_all [enc]

theorem enc_O (v : Fin n) : enc U B D A v = Sum.inr 1 ↔ v ∉ U ∧ v ∉ A := by
  have h1 := @hv.hD v; have h2 := @hv.hB v; have h3 := @hv.hA v
  simp only [Finset.mem_sdiff] at h2 h3
  by_cases a : v ∈ D <;> by_cases b : v ∈ B <;> by_cases c : v ∈ U <;> by_cases d : v ∈ A <;>
    simp_all [enc]

theorem Φ_eq_brk_arc (hn : 4 ≤ n) (v : Fin n) :
    Φ n (θ v = v) (enc U B D A v) (enc U B D A (θ v)) = brk n (enc U B D A v) (enc U B D A (θ v)) := by
  by_cases hfix : θ v = v
  · have hvU : v ∉ U := fun h => Perm.mem_support.1 (hv.supp h) hfix
    have hvA : v ∉ A := fun h => (Finset.mem_sdiff.1 (hv.hA h)).1 |> Perm.mem_support.1 <| hfix
    have hO : enc U B D A v = Sum.inr 1 := (enc_O hv v).2 ⟨hvU, hvA⟩
    rw [hfix, hO]
    have := Φ_eq_brk_fix (n := n) hn
    simp only [Φ, if_true] at this ⊢
    exact this
  · have hmv : Φ n (θ v = v) (enc U B D A v) (enc U B D A (θ v)) =
        Φ n False (enc U B D A v) (enc U B D A (θ v)) := by simp only [Φ, hfix, if_false]
    rw [hmv]
    by_cases hU : v ∈ U
    · exact Φ_eq_brk_U hn _ _ ((enc_SU hv v).2 hU) ((enc_SU hv _).2 ((hv.inv v).2 hU))
    · refine Φ_eq_brk_r hn _ _ (fun h => hU ((enc_SU hv v).1 h))
        (fun h => hU ((hv.inv v).1 ((enc_SU hv _).1 h))) ?_
      rintro ⟨h1, h2⟩
      rw [enc_O hv] at h1 h2
      have hρ : (restrictPermOf θ (θ.support \ U)).support = θ.support \ U :=
        support_restrictPermOf (sdiff_invariant hv.inv) Finset.sdiff_subset
      have hvs : v ∈ θ.support \ U := Finset.mem_sdiff.2 ⟨Perm.mem_support.2 hfix, hU⟩
      have hθvs : θ v ∈ θ.support \ U := Finset.mem_sdiff.2 ⟨Perm.apply_mem_support.2
        (Perm.mem_support.2 hfix), h2.1⟩
      have hρv : restrictPermOf θ (θ.support \ U) v = θ v := by
        rw [restrictPermOf_eq (sdiff_invariant hv.inv), restrictPerm_apply_of_mem _ hvs]
      have hsame : (restrictPermOf θ (θ.support \ U)).SameCycle v (θ v) := ⟨1, by simp [hρv]⟩
      rw [← hρ] at hvs hθvs
      exact hfix (hv.closure.2 v hvs (θ v) hθvs h1.2 h2.2 hsame).symm

theorem brk_eq_PsiA (w : Fin n) :
    brk n (enc U B D A (θ⁻¹ w)) (enc U B D A w) =
      sgnL (enc U B D A w) * stS (enc U B D A (θ⁻¹ w)) (enc U B D A w) *
        stT (enc U B D A (θ⁻¹ w)) (enc U B D A w) *
        PsiA n (restrictPermOf θ U) (((B ∪ D) ∪ A) ∪ ((B ∪ D) ∪ A).image θ)
          ((((U \ B) ∪ D) ∪ A) ∪ (((U \ B) ∪ D) ∪ A).image θ) w := by
  rw [brk]
  congr 1
  have eπ : restrictPermOf θ U w = w ↔ enc U B D A w ∉ SU := by
    rw [enc_SU hv, restrictPermOf_eq hv.inv]
    by_cases hw : w ∈ U
    · rw [restrictPerm_apply_of_mem _ hw]; exact ⟨fun h => absurd h (Perm.mem_support.1 (hv.supp hw)),
        fun h => absurd hw h⟩
    · rw [restrictPerm_apply_of_notMem _ hw]; exact ⟨fun _ => hw, fun _ => rfl⟩
  have himg : ∀ X : Finset (Fin n), w ∈ X ∪ X.image θ ↔ w ∈ X ∨ θ⁻¹ w ∈ X := by
    intro X
    rw [Finset.mem_union, Finset.mem_image]
    refine or_congr Iff.rfl ⟨fun ⟨a, ha, haw⟩ => by rw [← haw]; simpa using ha, fun h => ⟨_, h, by simp⟩⟩
  have eσ : w ∈ ((B ∪ D) ∪ A) ∪ ((B ∪ D) ∪ A).image θ ↔
      enc U B D A w ∈ Ssig ∨ enc U B D A (θ⁻¹ w) ∈ Ssig := by
    rw [himg, enc_Ssig hv, enc_Ssig hv]
  have eτ : w ∈ (((U \ B) ∪ D) ∪ A) ∪ (((U \ B) ∪ D) ∪ A).image θ ↔
      enc U B D A w ∈ Stau ∨ enc U B D A (θ⁻¹ w) ∈ Stau := by
    rw [himg, enc_Stau hv, enc_Stau hv]
  simp only [psiL, PsiA, leibPsi_eq_lpsi, eπ, eσ, eτ, reduceCtorEq, Option.some.injEq]

theorem filter_enc_SU : univ.filter (fun w => enc U B D A w ∈ SU) = U := by
  ext w; simp [enc_SU hv]

theorem filter_enc_Ssig : univ.filter (fun w => enc U B D A w ∈ Ssig) = (B ∪ D) ∪ A := by
  ext w; rw [Finset.mem_filter, enc_Ssig hv]; simp

theorem filter_enc_Stau : univ.filter (fun w => enc U B D A w ∈ Stau) = ((U \ B) ∪ D) ∪ A := by
  ext w; rw [Finset.mem_filter, enc_Stau hv]; simp

theorem mem_image_perm (X : Finset (Fin n)) (w : Fin n) : w ∈ X.image θ ↔ θ⁻¹ w ∈ X :=
  ⟨fun h => by obtain ⟨a, ha, rfl⟩ := Finset.mem_image.1 h; simpa using ha,
    fun h => Finset.mem_image.2 ⟨_, h, by simp⟩⟩

theorem prod_sgnL : ∏ w, sgnL (enc U B D A w) = mkA ((-1) ^ #U * (-1) ^ #A * (-2) ^ #D) 0 0 0 := by
  simp only [sgnL]
  rw [prod_mkA_scalar, Finset.prod_mul_distrib, Finset.prod_mul_distrib, prod_ite_card_ℚ, prod_ite_card_ℚ,
    prod_ite_card_ℚ, filter_enc_SU hv]
  have hA' : univ.filter (fun w => enc U B D A w = Sum.inr 0) = A := by ext w; simp [enc_I hv]
  have hD' : univ.filter (fun w => enc U B D A w = Sum.inl 2) = D := by ext w; simp [enc_B hv]
  rw [hA', hD']

theorem prod_stS : ∏ w, stS (enc U B D A (θ⁻¹ w)) (enc U B D A w) =
    mkA 0 0 (-1) 0 ^ #(restrictStarts θ ((B ∪ D) ∪ A)) := by
  simp only [stS, ← mkA_one]
  rw [prod_ite_card]
  congr 2
  ext w
  simp only [Finset.mem_filter, Finset.mem_univ, true_and, restrictStarts, Finset.mem_sdiff, enc_Ssig hv,
    mem_image_perm hv]

theorem prod_stT : ∏ w, stT (enc U B D A (θ⁻¹ w)) (enc U B D A w) =
    mkA 0 (-1) 0 0 ^ #(restrictStarts θ (((U \ B) ∪ D) ∪ A)) := by
  simp only [stT, ← mkA_one]
  rw [prod_ite_card]
  congr 2
  ext w
  simp only [Finset.mem_filter, Finset.mem_univ, true_and, restrictStarts, Finset.mem_sdiff, enc_Stau hv,
    mem_image_perm hv]

theorem sign_restrictPermOf : ((Perm.sign (restrictPermOf θ U) : ℤ) : ℚ) =
    (-1) ^ (#U + #((cycleSets θ).filter (· ⊆ U))) := by
  rw [Perm.sign_of_cycleType, Perm.sum_cycleType, support_restrictPermOf hv.inv hv.supp, restrictPermOf_eq hv.inv,
    card_cycleType_restrictPerm hv.inv hv.supp]
  push_cast; ring

end Valid

theorem card_cycleType_fullCycles (θ : Perm (Fin n)) (X : Finset (Fin n)) (hX : X ⊆ θ.support) :
    Multiset.card (restrictPerm θ (fullCycles θ X) (fullCycles_invariant θ X)).cycleType =
      #((cycleSets θ).filter (· ⊆ X)) := by
  rw [card_cycleType_restrictPerm _ ((fullCycles_subset θ X).trans hX)]
  congr 1
  exact Finset.filter_congr fun C hC => subset_fullCycles_iff θ X hC

/-- **One configuration.** For a valid configuration, `L(decoWeight) = 2^{|D|}` times the summand of
`leibnizSum_eq_theta` (the factor `2^{|D|}` counts the choices of `B_σ` on `D`). -/
theorem config_eq (hn : 4 ≤ n) {θ : Perm (Fin n)} {U B D A : Finset (Fin n)} (hv : ValidConfig θ U B D A) :
    Lfun (decoWeight n θ (enc U B D A)) = 2 ^ #D * thetaTerm n θ U B D A := by
  have hσs : (B ∪ D) ∪ A ⊆ θ.support := by
    intro v h
    simp only [Finset.mem_union] at h
    rcases h with (h | h) | h
    · exact hv.supp (Finset.mem_sdiff.1 (hv.hB h)).1
    · exact hv.supp (hv.hD h)
    · exact (Finset.mem_sdiff.1 (hv.hA h)).1
  have hτs : ((U \ B) ∪ D) ∪ A ⊆ θ.support := by
    intro v h
    simp only [Finset.mem_union] at h
    rcases h with (h | h) | h
    · exact hv.supp (Finset.mem_sdiff.1 h).1
    · exact hv.supp (hv.hD h)
    · exact (Finset.mem_sdiff.1 (hv.hA h)).1
  have hΦ : ∏ v, Φ n (θ v = v) (enc U B D A v) (enc U B D A (θ v)) =
      ∏ w, brk n (enc U B D A (θ⁻¹ w)) (enc U B D A w) := by
    rw [Finset.prod_congr rfl fun v _ => Φ_eq_brk_arc hv hn v]
    exact Fintype.prod_equiv θ _ _ (fun v => by simp)
  rw [decoWeight_eq_mul, hΦ, Finset.prod_congr rfl fun w _ => brk_eq_PsiA hv w, Finset.prod_mul_distrib,
    Finset.prod_mul_distrib, Finset.prod_mul_distrib, prod_sgnL hv, prod_stS hv, prod_stT hv, prod_kappaC,
    filter_enc_SU hv, filter_enc_Ssig hv, filter_enc_Stau hv]
  rw [thetaTerm, sum_markSet_leibPsi, sign_restrictPermOf hv, card_cycleType_fullCycles θ _ hσs,
    card_cycleType_fullCycles θ _ hτs]
  set Y := mkA 0 0 1 0 ^ #(restrictStarts θ ((B ∪ D) ∪ A)) *
    mkA 0 1 0 0 ^ #(restrictStarts θ (((U \ B) ∪ D) ∪ A)) *
    ∏ v, PsiA n (restrictPermOf θ U) (((B ∪ D) ∪ A) ∪ ((B ∪ D) ∪ A).image θ)
      ((((U \ B) ∪ D) ∪ A) ∪ (((U \ B) ∪ D) ∪ A).image θ) v with hY
  have hs : mkA 0 0 (-1) 0 = mkA (-1) 0 0 0 * mkA 0 0 1 0 := by simp
  have ht : mkA 0 (-1) 0 0 = mkA (-1) 0 0 0 * mkA 0 1 0 0 := by simp
  have hpow : ∀ (r : ℚ) (k : ℕ), mkA r 0 0 0 ^ k = mkA (r ^ k) 0 0 0 := by
    intro r k; rw [← algebraMap_LA, ← algebraMap_LA, map_pow]
  rw [hs, ht]
  simp only [← algebraMap_LA]
  set m := #(restrictStarts θ ((B ∪ D) ∪ A))
  set m' := #(restrictStarts θ (((U \ B) ∪ D) ∪ A))
  have key : ∀ (K S : ℚ), algebraMap ℚ LA K * (algebraMap ℚ LA S *
      (algebraMap ℚ LA (-1) * mkA 0 0 1 0) ^ m * (algebraMap ℚ LA (-1) * mkA 0 1 0 0) ^ m' *
      ∏ v, PsiA n (restrictPermOf θ U) (((B ∪ D) ∪ A) ∪ ((B ∪ D) ∪ A).image θ)
        ((((U \ B) ∪ D) ∪ A) ∪ (((U \ B) ∪ D) ∪ A).image θ) v) =
      algebraMap ℚ LA (K * S * (-1) ^ m * (-1) ^ m') * Y := by
    intro K S
    rw [hY, map_mul, map_mul, map_mul, map_pow, map_pow]
    ring
  rw [key, algebraMap_LA, Lfun_scalar]
  rw [show (-2 : ℚ) ^ #D = (-1) ^ #D * 2 ^ #D from by rw [← mul_pow]; norm_num]
  ring

/-! ### Decorations not coming from configurations -/

section Invalid

variable {θ : Perm (Fin n)} {U B D A : Finset (Fin n)}

theorem encS_SU (hD : D ⊆ U) (hB : B ⊆ U \ D) (v : Fin n) : enc U B D A v ∈ SU ↔ v ∈ U := by
  have h1 := @hD v; have h2 := @hB v
  simp only [Finset.mem_sdiff] at h2
  by_cases a : v ∈ D <;> by_cases b : v ∈ B <;> by_cases c : v ∈ U <;> by_cases d : v ∈ A <;>
    simp_all [enc, SU]

theorem encS_O (hD : D ⊆ U) (hB : B ⊆ U \ D) (v : Fin n) : enc U B D A v = Sum.inr 1 ↔ v ∉ U ∧ v ∉ A := by
  have h1 := @hD v; have h2 := @hB v
  simp only [Finset.mem_sdiff] at h2
  by_cases a : v ∈ D <;> by_cases b : v ∈ B <;> by_cases c : v ∈ U <;> by_cases d : v ∈ A <;>
    simp_all [enc]

theorem M6_mixed (p c : Letter) (h : ¬(p ∈ SU ↔ c ∈ SU)) : M6 n p c = 0 := by
  rcases p with p | p <;> rcases c with c | c <;> simp_all [SU, M6, Matrix.fromBlocks] <;> fin_cases p <;>
    fin_cases c <;> simp_all

theorem prod_eq_zero_of_arc (lam : Fin n → Letter) (v : Fin n) (h : Φ n (θ v = v) (lam v) (lam (θ v)) = 0) :
    decoWeight n θ lam = 0 := by
  rw [decoWeight_eq_mul]
  exact mul_eq_zero_of_right _
    (Finset.prod_eq_zero (f := fun v => Φ n (θ v = v) (lam v) (lam (θ v))) (Finset.mem_univ v) h)

/-- Decorations whose letters `O` (outside `U ∪ A'`) do not form a valid closure have weight `0`. -/
theorem decoWeight_eq_zero (hD : D ⊆ U) (hB : B ⊆ U \ D) (hAU : A ⊆ univ \ U)
    (hnot : ¬((∀ v, θ v ∈ U ↔ v ∈ U) ∧ U ⊆ θ.support ∧ A ⊆ θ.support \ U ∧
      IsClosure (restrictPermOf θ (θ.support \ U)) A)) :
    decoWeight n θ (enc U B D A) = 0 := by
  by_cases hinv : ∀ v, θ v ∈ U ↔ v ∈ U
  swap
  · push_neg at hinv
    obtain ⟨v, hv⟩ := hinv
    have hfix : θ v ≠ v := fun h => by rw [h] at hv; simp at hv
    refine prod_eq_zero_of_arc _ v ?_
    simp only [Φ, hfix, if_false]
    refine M6_mixed _ _ ?_
    rw [encS_SU hD hB, encS_SU hD hB]
    tauto
  by_cases hsupp : U ⊆ θ.support
  swap
  · obtain ⟨v, hvU, hvs⟩ := Finset.not_subset.1 hsupp
    have hfix : θ v = v := Perm.notMem_support.1 hvs
    refine prod_eq_zero_of_arc _ v ?_
    simp only [Φ, hfix, if_true]
    rw [if_neg]
    rintro ⟨h1, -⟩
    exact ((encS_O hD hB v).1 h1).1 hvU
  by_cases hA : A ⊆ θ.support \ U
  swap
  · obtain ⟨v, hvA, hvs⟩ := Finset.not_subset.1 hA
    have hvU : v ∉ U := (Finset.mem_sdiff.1 (hAU hvA)).2
    have hfix : θ v = v := by
      by_contra h; exact hvs (Finset.mem_sdiff.2 ⟨Perm.mem_support.2 h, hvU⟩)
    refine prod_eq_zero_of_arc _ v ?_
    simp only [Φ, hfix, if_true]
    rw [if_neg]
    rintro ⟨h1, -⟩
    exact ((encS_O hD hB v).1 h1).2 hvA
  have hcl : ¬IsClosure (restrictPermOf θ (θ.support \ U)) A := fun h => hnot ⟨hinv, hsupp, hA, h⟩
  have hρ : (restrictPermOf θ (θ.support \ U)).support = θ.support \ U :=
    support_restrictPermOf (sdiff_invariant hinv) Finset.sdiff_subset
  simp only [IsClosure, hρ, hA, true_and] at hcl
  push_neg at hcl
  obtain ⟨u, hu, w, hw, huA, hwA, -, huw⟩ := hcl
  -- the arcs leaving `u` and `w` both carry the factor `s t`
  have harc : ∀ x ∈ θ.support \ U, x ∉ A → ∃ r : ℚ, Φ n (θ x = x) (enc U B D A x) (enc U B D A (θ x)) =
      mkA 0 0 0 r := by
    intro x hx hxA
    obtain ⟨hxs, hxU⟩ := Finset.mem_sdiff.1 hx
    have hfix : θ x ≠ x := Perm.mem_support.1 hxs
    have hO : enc U B D A x = Sum.inr 1 := (encS_O hD hB x).2 ⟨hxU, hxA⟩
    have hθU : enc U B D A (θ x) ∉ SU := fun h => hxU ((hinv x).1 ((encS_SU hD hB _).1 h))
    simp only [Φ, hfix, if_false, hO]
    rcases hc : enc U B D A (θ x) with c | c
    · rw [hc] at hθU; simp [SU] at hθU; fin_cases c <;> simp_all
    · fin_cases c
      · exact ⟨-αn n, by simp [M6, Mr, Matrix.fromBlocks]⟩
      · exact ⟨0, by simp [M6, Mr, Matrix.fromBlocks]⟩
  obtain ⟨r, hr⟩ := harc u hu huA
  obtain ⟨r', hr'⟩ := harc w hw hwA
  rw [decoWeight_eq_mul]
  apply mul_eq_zero_of_right
  set F := fun v => Φ n (θ v = v) (enc U B D A v) (enc U B D A (θ v)) with hF
  show ∏ v, F v = 0
  have hFu : F u = mkA 0 0 0 r := hr
  have hFw : F w = mkA 0 0 0 r' := hr'
  rw [← Finset.mul_prod_erase univ F (Finset.mem_univ u),
    ← Finset.mul_prod_erase _ F (Finset.mem_erase.2 ⟨Ne.symm huw, Finset.mem_univ w⟩), hFu, hFw, ← mul_assoc,
    mkA_mul]
  simp [← mkA_zero]

end Invalid

/-! ### Decorations as configurations -/

section Bij

/-- The sets of a decoration. -/
def Uf (lam : Fin n → Letter) : Finset (Fin n) := univ.filter (fun v => lam v ∈ SU)
def Df (lam : Fin n → Letter) : Finset (Fin n) := univ.filter (fun v => lam v = Sum.inl 2)
def Bf (lam : Fin n → Letter) : Finset (Fin n) := univ.filter (fun v => lam v = Sum.inl 0)
def Af (lam : Fin n → Letter) : Finset (Fin n) := univ.filter (fun v => lam v = Sum.inr 0)

theorem enc_of (lam : Fin n → Letter) : enc (Uf lam) (Bf lam) (Df lam) (Af lam) = lam := by
  funext v
  rcases h : lam v with c | c <;> fin_cases c <;> simp [enc, Uf, Bf, Df, Af, SU, h]

theorem of_enc {U B D A : Finset (Fin n)} (hD : D ⊆ U) (hB : B ⊆ U \ D) (hA : A ⊆ univ \ U) :
    Uf (enc U B D A) = U ∧ Df (enc U B D A) = D ∧ Bf (enc U B D A) = B ∧ Af (enc U B D A) = A := by
  have key : ∀ v, (enc U B D A v ∈ SU ↔ v ∈ U) ∧ (enc U B D A v = Sum.inl 2 ↔ v ∈ D) ∧
      (enc U B D A v = Sum.inl 0 ↔ v ∈ B) ∧ (enc U B D A v = Sum.inr 0 ↔ v ∈ A) := by
    intro v
    have h1 := @hD v; have h2 := @hB v; have h3 := @hA v
    simp only [Finset.mem_sdiff, Finset.mem_univ, true_and] at h2 h3
    by_cases a : v ∈ D <;> by_cases b : v ∈ B <;> by_cases c : v ∈ U <;> by_cases d : v ∈ A <;>
      simp_all [enc, SU]
  refine ⟨?_, ?_, ?_, ?_⟩ <;> ext v <;> simp only [Uf, Df, Bf, Af, Finset.mem_filter, Finset.mem_univ, true_and]
  · exact (key v).1
  · exact (key v).2.1
  · exact (key v).2.2.1
  · exact (key v).2.2.2

/-- **Decorations as configurations.** -/
theorem sum_letters {M : Type*} [AddCommMonoid M] (G : (Fin n → Letter) → M) :
    ∑ lam, G lam = ∑ U ∈ (univ : Finset (Fin n)).powerset, ∑ D ∈ U.powerset, ∑ B ∈ (U \ D).powerset,
      ∑ A ∈ (univ \ U).powerset, G (enc U B D A) := by
  rw [← Finset.sum_fiberwise_of_maps_to (g := Uf) (t := (univ : Finset (Fin n)).powerset)
    (fun lam _ => Finset.mem_powerset.2 (Finset.subset_univ _))]
  refine Finset.sum_congr rfl fun U _ => ?_
  rw [← Finset.sum_fiberwise_of_maps_to (g := Df) (t := U.powerset) (fun lam hl => by
    rw [Finset.mem_filter] at hl
    rw [Finset.mem_powerset, ← hl.2]
    intro v; simp [Df, Uf, SU]; intro h; simp [h])]
  refine Finset.sum_congr rfl fun D _ => ?_
  rw [← Finset.sum_fiberwise_of_maps_to (g := Bf) (t := (U \ D).powerset) (fun lam hl => by
    simp only [Finset.mem_filter] at hl
    rw [Finset.mem_powerset, ← hl.1.2, ← hl.2]
    intro v; simp [Df, Uf, Bf, SU]; intro h; simp [h])]
  refine Finset.sum_congr rfl fun B _ => ?_
  rw [← Finset.sum_fiberwise_of_maps_to (g := Af) (t := (univ \ U).powerset) (fun lam hl => by
    simp only [Finset.mem_filter] at hl
    rw [Finset.mem_powerset, ← hl.1.1.2]
    intro v; simp [Af, Uf, SU]; intro h; simp [h])]
  refine Finset.sum_congr rfl fun A hA => ?_
  have hDU : D ⊆ U := Finset.mem_powerset.1 ‹D ∈ U.powerset›
  have hBU : B ⊆ U \ D := Finset.mem_powerset.1 ‹B ∈ (U \ D).powerset›
  have hAU : A ⊆ univ \ U := Finset.mem_powerset.1 hA
  have hsing : (((univ.filter (fun lam => Uf lam = U)).filter (fun lam => Df lam = D)).filter
      (fun lam => Bf lam = B)).filter (fun lam => Af lam = A) = {enc U B D A} := by
    ext lam
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
    constructor
    · rintro ⟨⟨⟨rfl, rfl⟩, rfl⟩, rfl⟩
      exact (enc_of lam).symm
    · rintro rfl
      obtain ⟨h1, h2, h3, h4⟩ := of_enc hDU hBU hAU
      exact ⟨⟨⟨h1, h2⟩, h3⟩, h4⟩
  rw [hsing, Finset.sum_singleton]

end Bij

/-! ### The two choices of the layer on common arcs -/

theorem thetaTerm_sdiff (θ : Perm (Fin n)) (U Bσ D A : Finset (Fin n)) :
    thetaTerm n θ U Bσ D A = thetaTerm n θ U (Bσ \ D) D A := by
  have h1 : Bσ ∪ D = (Bσ \ D) ∪ D := Finset.sdiff_union_self_eq_union.symm
  have h2 : (U \ Bσ) ∪ D = (U \ (Bσ \ D)) ∪ D := by
    ext x; simp only [Finset.mem_union, Finset.mem_sdiff]; tauto
  simp only [thetaTerm, h1, h2]

theorem sum_powerset_sdiff {M : Type*} [AddCommMonoid M] (U D : Finset (Fin n)) (hD : D ⊆ U)
    (φ : Finset (Fin n) → M) :
    ∑ X ∈ U.powerset, φ (X \ D) = 2 ^ #D • ∑ Y ∈ (U \ D).powerset, φ Y := by
  rw [← Finset.sum_fiberwise_of_maps_to (g := fun X => X \ D) (t := (U \ D).powerset) (fun X hX =>
    Finset.mem_powerset.2 (Finset.sdiff_subset_sdiff (Finset.mem_powerset.1 hX) le_rfl)), Finset.smul_sum]
  refine Finset.sum_congr rfl fun Y hY => ?_
  have hYU := Finset.mem_powerset.1 hY
  rw [Finset.sum_congr rfl (fun X hX => by rw [(Finset.mem_filter.1 hX).2]), Finset.sum_const]
  congr 1
  rw [← Finset.card_powerset D]
  refine Finset.card_nbij' (fun X => X ∩ D) (fun E => Y ∪ E) ?_ ?_ ?_ ?_
  · intro X _; simp
  · intro E hE
    simp only [Finset.coe_powerset, Set.mem_preimage, Set.mem_powerset_iff, Finset.coe_subset] at hE
    simp only [Finset.coe_filter, Finset.mem_powerset, Set.mem_setOf_eq]
    refine ⟨Finset.union_subset (hYU.trans Finset.sdiff_subset) (hE.trans hD), ?_⟩
    ext x
    have := @hYU x; have := @hE x
    simp only [Finset.mem_sdiff, Finset.mem_union] at *
    tauto
  · intro X hX
    simp only [Finset.coe_filter, Finset.mem_powerset, Set.mem_setOf_eq] at hX
    ext x
    have := hX.2 ▸ (rfl : X \ D = X \ D)
    have h2 : x ∈ X \ D ↔ x ∈ Y := by rw [hX.2]
    simp only [Finset.mem_union, Finset.mem_inter, Finset.mem_sdiff] at h2 ⊢
    tauto
  · intro E hE
    simp only [Finset.coe_powerset, Set.mem_preimage, Set.mem_powerset_iff, Finset.coe_subset] at hE
    ext x
    have := @hYU x; have := @hE x
    simp only [Finset.mem_sdiff, Finset.mem_union, Finset.mem_inter] at *
    tauto

theorem Lfun_add (x y : LA) : Lfun (x + y) = Lfun x + Lfun y := by simp [Lfun]; ring

theorem Lfun_sum {ι : Type*} (s : Finset ι) (f : ι → LA) : Lfun (∑ i ∈ s, f i) = ∑ i ∈ s, Lfun (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [Lfun]
  | @insert a s ha ih => rw [Finset.sum_insert ha, Finset.sum_insert ha, Lfun_add, ih]

theorem Lfun_zero : Lfun 0 = 0 := by simp [Lfun]

open Classical in
/-- **The inner sum of `leibnizSum_eq_theta` for one permutation `θ`.** -/
theorem theta_sum_eq (hn : 4 ≤ n) (θ : Perm (Fin n)) :
    ∑ U ∈ θ.support.powerset.filter (fun U => ∀ v, θ v ∈ U ↔ v ∈ U), ∑ Bσ ∈ U.powerset, ∑ D ∈ U.powerset,
      ∑ A ∈ (θ.support \ U).powerset.filter (IsClosure (restrictPermOf θ (θ.support \ U))),
        thetaTerm n θ U Bσ D A = Lfun (∑ lam, decoWeight n θ lam) := by
  rw [Lfun_sum, sum_letters]
  symm
  rw [← Finset.sum_subset ((Finset.filter_subset (fun U => ∀ v, θ v ∈ U ↔ v ∈ U) θ.support.powerset).trans
    (Finset.powerset_mono.2 (Finset.subset_univ _)))]
  swap
  · intro U _ hU
    refine Finset.sum_eq_zero fun D hD => Finset.sum_eq_zero fun B hB => Finset.sum_eq_zero fun A hA => ?_
    rw [decoWeight_eq_zero (Finset.mem_powerset.1 hD) (Finset.mem_powerset.1 hB) (Finset.mem_powerset.1 hA),
      Lfun_zero]
    rintro ⟨hinv, hs, -⟩
    exact hU (Finset.mem_filter.2 ⟨Finset.mem_powerset.2 hs, hinv⟩)
  refine Finset.sum_congr rfl fun U hU => ?_
  obtain ⟨hUs, hinv⟩ := Finset.mem_filter.1 hU
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun D hD => ?_
  have hDU := Finset.mem_powerset.1 hD
  rw [Finset.sum_comm]
  symm
  rw [Finset.sum_comm]
  have hsub : (θ.support \ U).powerset.filter (IsClosure (restrictPermOf θ (θ.support \ U))) ⊆
      (univ \ U).powerset :=
    (Finset.filter_subset _ _).trans (Finset.powerset_mono.2 (Finset.sdiff_subset_sdiff (Finset.subset_univ _)
      le_rfl))
  rw [← Finset.sum_subset hsub]
  · refine Finset.sum_congr rfl fun A hA => ?_
    obtain ⟨hAs, hcl⟩ := Finset.mem_filter.1 hA
    rw [Finset.sum_congr rfl fun Bσ _ => thetaTerm_sdiff θ U Bσ D A,
      sum_powerset_sdiff U D hDU (fun B => thetaTerm n θ U B D A), nsmul_eq_mul, Finset.mul_sum]
    refine Finset.sum_congr rfl fun B hB => ?_
    rw [config_eq hn ⟨hinv, Finset.mem_powerset.1 hUs, hDU, Finset.mem_powerset.1 hB, Finset.mem_powerset.1 hAs,
      hcl⟩]
    push_cast; ring
  · intro A hA hAn
    refine Finset.sum_eq_zero fun B hB => ?_
    rw [decoWeight_eq_zero hDU (Finset.mem_powerset.1 hB) (Finset.mem_powerset.1 hA), Lfun_zero]
    rintro ⟨-, -, hAs, hcl⟩
    exact hAn (Finset.mem_filter.2 ⟨Finset.mem_powerset.2 hAs, hcl⟩)

end Config


end ClassificationGF



end AlonTarsiOrders
