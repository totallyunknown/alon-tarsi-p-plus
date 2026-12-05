/-
Copyright (c) 2026 Nils Juenemann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Nils Juenemann
-/
import AlonTarsiOrders.ClassificationReduce

/-!
# Closing partial injections to permutations (Theorem 5.5, Section 5.4)

A generic tool for the proof of Theorem 5.5. An arc set `P` on the vertex set `V` without loops and with in-degree
and out-degree at most one at every vertex (`IsPartialInj P`) is a disjoint union of cycles and paths. Closing every
path to a cycle by an arc from its end to its first vertex gives a permutation `θ`, and `P = θ|_A` is the
restriction of `θ` (`permArcsOn θ A`) to the set `A` of tails of `P`. Here `A ⊆ supp θ`, and each cycle of `θ` has
at most one vertex outside `A` (`IsClosure θ A`).

Main results:

* `isPartialInj_permArcsOn`: the restriction `θ|_A` to a set `A ⊆ supp θ` is a partial injection.
* `exists_closure`: every partial injection is the restriction `θ|_A` of a closure `(θ, A)`.
* `closure_unique`: the closure is unique.
* `sum_isPartialInj_eq_sum_closure`, `sum_isPartialInj_subset_eq_sum_closure`: a sum over partial injections
  (inside `F × F`) is a sum over closures `(θ, A)` (with `supp θ ⊆ F`).

The closing permutation is `closePerm`: it follows the arcs of `P`, maps the end of each path to the first vertex
of the path (`startP`, found by following `P` backwards, which terminates since the vertex set is finite), and
fixes all other vertices.
-/

namespace AlonTarsiOrders

open Finset Equiv

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- An arc set `P` without loops in which every vertex has in-degree and out-degree at most one. -/
def IsPartialInj (P : Finset (V × V)) : Prop :=
  (∀ e ∈ P, e.1 ≠ e.2) ∧ (∀ e ∈ P, ∀ e' ∈ P, e.1 = e'.1 → e = e') ∧
    (∀ e ∈ P, ∀ e' ∈ P, e.2 = e'.2 → e = e')

/-- `(θ, A)` is a closure: `A ⊆ supp θ`, and each cycle of `θ` has at most one vertex outside `A`. -/
def IsClosure (θ : Perm V) (A : Finset V) : Prop :=
  A ⊆ θ.support ∧ ∀ u ∈ θ.support, ∀ v ∈ θ.support, u ∉ A → v ∉ A → θ.SameCycle u v → u = v

/-- The restriction of a permutation to a subset of its support is a partial injection. -/
theorem isPartialInj_permArcsOn {θ : Perm V} {A : Finset V} (hA : A ⊆ θ.support) :
    IsPartialInj (permArcsOn θ A) := by
  refine ⟨fun e he => ?_, fun e he e' he' h => ?_, fun e he e' he' h => ?_⟩
  · obtain ⟨h1, h2⟩ := mem_permArcsOn.mp he
    rw [← h2]
    exact fun h => (Perm.mem_support.mp (hA h1)) h.symm
  · obtain ⟨_, h2⟩ := mem_permArcsOn.mp he
    obtain ⟨_, h2'⟩ := mem_permArcsOn.mp he'
    exact Prod.ext h (by rw [← h2, ← h2', h])
  · obtain ⟨_, h2⟩ := mem_permArcsOn.mp he
    obtain ⟨_, h2'⟩ := mem_permArcsOn.mp he'
    have : e.1 = e'.1 := θ.injective (by rw [h2, h2', h])
    exact Prod.ext this h

/-- Two closures with the same set `A` that agree on `A` agree on the support of the first one. -/
theorem IsClosure.apply_eq_of_eqOn {θ θ' : Perm V} {A : Finset V} (hθ : IsClosure θ A)
    (hθ' : IsClosure θ' A) (h : ∀ a ∈ A, θ a = θ' a) {v : V} (hv : v ∈ θ.support) : θ v = θ' v := by
  by_cases hvA : v ∈ A
  · exact h v hvA
  have hex : ∃ m : ℕ, (θ ^ m) (θ v) = v :=
    (Perm.sameCycle_apply_left.mpr (Perm.SameCycle.refl θ v)).exists_nat_pow_eq
  set m := Nat.find hex with hm
  have hmv : (θ ^ m) (θ v) = v := Nat.find_spec hex
  have hA : ∀ i < m, (θ ^ i) (θ v) ∈ A := by
    intro i hi
    by_contra hiA
    have hsc : θ.SameCycle ((θ ^ i) (θ v)) v := by
      rw [Perm.sameCycle_pow_left, Perm.sameCycle_apply_left]
    have hsupp : (θ ^ i) (θ v) ∈ θ.support := (hsc.mem_support_iff).mpr hv
    exact Nat.find_min hex hi (hθ.2 _ hsupp _ hv hiA hvA hsc)
  have hpow : ∀ i ≤ m, (θ' ^ i) (θ v) = (θ ^ i) (θ v) := by
    intro i
    induction i with
    | zero => intro _; simp
    | succ i ih =>
      intro hi
      rw [pow_succ', pow_succ', Perm.mul_apply, Perm.mul_apply, ih (by omega), h _ (hA i (by omega))]
  have hm0 : m ≠ 0 := by
    intro h0
    rw [h0, pow_zero, Perm.one_apply] at hmv
    exact Perm.mem_support.mp hv hmv
  have hsA : θ v ∈ A := by simpa using hA 0 (by omega)
  have hs' : θ v ∈ θ'.support := hθ'.1 hsA
  have hsc' : θ'.SameCycle (θ v) v := ⟨(m : ℤ), by rw [zpow_natCast, hpow m le_rfl, hmv]⟩
  have hv' : v ∈ θ'.support := hsc'.mem_support_iff.mp hs'
  set a := θ'⁻¹ (θ v) with ha
  have hθa : θ' a = θ v := by simp [ha]
  have haA : a ∉ A := by
    intro haA
    apply hvA
    have : θ a = θ v := by rw [h a haA, hθa]
    rw [← θ.injective this]
    exact haA
  have haS : a ∈ θ'.support := by rw [← Perm.apply_mem_support, hθa]; exact hs'
  have hsca : θ'.SameCycle a v := by rw [← Perm.sameCycle_apply_left, hθa]; exact hsc'
  have hav : a = v := hθ'.2 a haS v hv' haA hvA hsca
  rw [← hθa, hav]

/-- **Uniqueness of the closure.** Two closures with the same restriction coincide. -/
theorem closure_unique {θ θ' : Perm V} {A A' : Finset V} (hθ : IsClosure θ A)
    (hθ' : IsClosure θ' A') (h : permArcsOn θ A = permArcsOn θ' A') : θ = θ' ∧ A = A' := by
  have hAA : A = A' := by
    have h1 : (permArcsOn θ A).image Prod.fst = A := by
      simp [permArcsOn, Finset.image_image, Function.comp_def]
    have h2 : (permArcsOn θ' A').image Prod.fst = A' := by
      simp [permArcsOn, Finset.image_image, Function.comp_def]
    rw [← h1, ← h2, h]
  subst hAA
  have heq : ∀ a ∈ A, θ a = θ' a := by
    intro a ha
    have : (a, θ a) ∈ permArcsOn θ' A := h ▸ mem_permArcsOn.mpr ⟨ha, rfl⟩
    exact ((mem_permArcsOn.mp this).2).symm
  refine ⟨Equiv.ext fun v => ?_, rfl⟩
  by_cases hv : v ∈ θ.support
  · exact hθ.apply_eq_of_eqOn hθ' heq hv
  by_cases hv' : v ∈ θ'.support
  · exact (hθ'.apply_eq_of_eqOn hθ (fun a ha => (heq a ha).symm) hv').symm
  rw [Perm.notMem_support.mp hv, Perm.notMem_support.mp hv']

/-! ### Construction of the closure -/

section Construction

variable (P : Finset (V × V))

/-- The successor of `v` along `P`: the head of the arc of `P` leaving `v`, or `v` if there is none. -/
noncomputable def succP (v : V) : V :=
  if h : ∃ e ∈ P, e.1 = v then (Classical.choose h).2 else v

/-- The predecessor of `v` along `P`: the tail of the arc of `P` entering `v`, or `v` if there is none. -/
noncomputable def predP (v : V) : V :=
  if h : ∃ e ∈ P, e.2 = v then (Classical.choose h).1 else v

variable {P}

omit [Fintype V] in
theorem succP_mem {v : V} (hv : v ∈ P.image Prod.fst) : (v, succP P v) ∈ P := by
  have h : ∃ e ∈ P, e.1 = v := by simpa using hv
  simp only [succP, h, ↓reduceDIte]
  obtain ⟨h1, h2⟩ := Classical.choose_spec h
  have he : (v, (Classical.choose h).2) = Classical.choose h := Prod.ext h2.symm rfl
  rw [he]
  exact h1

omit [Fintype V] in
theorem predP_mem {v : V} (hv : v ∈ P.image Prod.snd) : (predP P v, v) ∈ P := by
  have h : ∃ e ∈ P, e.2 = v := by simpa using hv
  simp only [predP, h, ↓reduceDIte]
  obtain ⟨h1, h2⟩ := Classical.choose_spec h
  have he : ((Classical.choose h).1, v) = Classical.choose h := Prod.ext rfl h2.symm
  rw [he]
  exact h1

omit [Fintype V] in
theorem succP_eq (hP : IsPartialInj P) {v w : V} (h : (v, w) ∈ P) : succP P v = w := by
  have h' := succP_mem (Finset.mem_image_of_mem Prod.fst h)
  exact congrArg Prod.snd (hP.2.1 _ h' _ h rfl)

omit [Fintype V] in
theorem predP_eq (hP : IsPartialInj P) {u v : V} (h : (u, v) ∈ P) : predP P v = u := by
  have h' := predP_mem (Finset.mem_image_of_mem Prod.snd h)
  exact congrArg Prod.fst (hP.2.2 _ h' _ h rfl)

omit [Fintype V] in
theorem predP_mem_fst {v : V} (hv : v ∈ P.image Prod.snd) : predP P v ∈ P.image Prod.fst :=
  Finset.mem_image_of_mem Prod.fst (predP_mem hv)

omit [Fintype V] in
theorem succP_predP (hP : IsPartialInj P) {v : V} (hv : v ∈ P.image Prod.snd) :
    succP P (predP P v) = v :=
  succP_eq hP (predP_mem hv)

omit [Fintype V] in
theorem predP_injOn (hP : IsPartialInj P) {x y : V} (hx : x ∈ P.image Prod.snd)
    (hy : y ∈ P.image Prod.snd) (h : predP P x = predP P y) : x = y := by
  rw [← succP_predP hP hx, ← succP_predP hP hy, h]

omit [Fintype V] [DecidableEq V] in
/-- Cancellation of iterates of a map that is injective on a set containing the relevant iterates. -/
theorem iterate_cancel {f : V → V} {H : Set V} (hf : ∀ x ∈ H, ∀ y ∈ H, f x = f y → x = y) :
    ∀ (n : ℕ) (x y : V), (∀ k < n, f^[k] x ∈ H) → (∀ k < n, f^[k] y ∈ H) →
      f^[n] x = f^[n] y → x = y := by
  intro n
  induction n with
  | zero => intro x y _ _ h; simpa using h
  | succ n ih =>
    intro x y hx hy h
    rw [Function.iterate_succ_apply, Function.iterate_succ_apply] at h
    have h' := ih (f x) (f y) (fun k hk => by rw [← Function.iterate_succ_apply]; exact hx _ (by omega))
      (fun k hk => by rw [← Function.iterate_succ_apply]; exact hy _ (by omega)) h
    exact hf x (by simpa using hx 0 (by omega)) y (by simpa using hy 0 (by omega)) h'

/-- Following `P` backwards from a vertex without an out-arc ends after finitely many steps. -/
theorem exists_iterate_predP_notMem (hP : IsPartialInj P) {v : V} (hv : v ∉ P.image Prod.fst) :
    ∃ k, (predP P)^[k] v ∉ P.image Prod.snd := by
  by_contra hall
  push Not at hall
  have hinj : ∀ x ∈ (P.image Prod.snd : Set V), ∀ y ∈ (P.image Prod.snd : Set V),
      predP P x = predP P y → x = y := fun x hx y hy h => predP_injOn hP hx hy h
  obtain ⟨i, j, hij, heq⟩ := Finite.exists_ne_map_eq_of_infinite fun k : ℕ => (predP P)^[k] v
  have key : ∀ i j, i < j → (predP P)^[i] v = (predP P)^[j] v → False := by
    intro i j hij heq
    obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_lt hij
    rw [show i + d + 1 = i + (d + 1) by omega, Function.iterate_add_apply] at heq
    have h1 := iterate_cancel hinj i v _ (fun k _ => hall k)
      (fun k _ => by rw [← Function.iterate_add_apply]; exact hall _) heq
    apply hv
    rw [h1, Function.iterate_succ_apply']
    exact predP_mem_fst (hall d)
  rcases lt_or_gt_of_ne hij with h | h
  · exact key i j h heq
  · exact key j i h heq.symm

variable (P)

open Classical in
/-- The number of backward steps along `P` from `v` until a vertex without an in-arc (`0` if there is none). -/
noncomputable def depthP (v : V) : ℕ :=
  if h : ∃ k, (predP P)^[k] v ∉ P.image Prod.snd then Nat.find h else 0

/-- The first vertex of the path of `P` through `v`, reached by following `P` backwards. -/
noncomputable def startP (v : V) : V := (predP P)^[depthP P v] v

/-- The closing map: along the arcs of `P`, from the end of each path to its first vertex, identity
elsewhere. -/
noncomputable def closeFun (v : V) : V :=
  if v ∈ P.image Prod.fst then succP P v else if v ∈ P.image Prod.snd then startP P v else v

variable {P}

theorem startP_notMem (hP : IsPartialInj P) {v : V} (hv : v ∉ P.image Prod.fst) :
    startP P v ∉ P.image Prod.snd := by
  have h := exists_iterate_predP_notMem hP hv
  simp only [startP, depthP, h, ↓reduceDIte]
  exact Nat.find_spec h

theorem iterate_predP_mem_of_lt (hP : IsPartialInj P) {v : V} (hv : v ∉ P.image Prod.fst) {k : ℕ}
    (hk : k < depthP P v) : (predP P)^[k] v ∈ P.image Prod.snd := by
  have h := exists_iterate_predP_notMem hP hv
  simp only [depthP, h, ↓reduceDIte] at hk
  have := Nat.find_min h hk
  simpa using this

theorem depthP_pos (hP : IsPartialInj P) {v : V} (hv : v ∉ P.image Prod.fst)
    (hv' : v ∈ P.image Prod.snd) : 0 < depthP P v := by
  rcases Nat.eq_zero_or_pos (depthP P v) with h | h
  · have := startP_notMem hP hv
    rw [startP, h] at this
    exact absurd hv' this
  · exact h

theorem startP_mem_fst (hP : IsPartialInj P) {v : V} (hv : v ∉ P.image Prod.fst)
    (hv' : v ∈ P.image Prod.snd) : startP P v ∈ P.image Prod.fst := by
  have hd := depthP_pos hP hv hv'
  rw [startP, show depthP P v = (depthP P v - 1) + 1 by omega, Function.iterate_succ_apply']
  exact predP_mem_fst (iterate_predP_mem_of_lt hP hv (by omega))

/-- Two path ends with the same first vertex coincide (auxiliary form with ordered depths). -/
theorem eq_of_startP_eq_aux (hP : IsPartialInj P) {x y : V} (hx : x ∉ P.image Prod.fst)
    (hy : y ∉ P.image Prod.fst) (hd : depthP P x ≤ depthP P y) (h : startP P x = startP P y) :
    x = y := by
  have hinj : ∀ a ∈ (P.image Prod.snd : Set V), ∀ b ∈ (P.image Prod.snd : Set V),
      predP P a = predP P b → a = b := fun a ha b hb h => predP_injOn hP ha hb h
  obtain ⟨d, hd'⟩ := Nat.exists_eq_add_of_le hd
  rw [startP, startP, hd', Function.iterate_add_apply] at h
  have h1 := iterate_cancel hinj (depthP P x) x _ (fun k hk => iterate_predP_mem_of_lt hP hx hk)
    (fun k hk => by
      rw [← Function.iterate_add_apply]
      exact iterate_predP_mem_of_lt hP hy (by omega)) h
  rcases Nat.eq_zero_or_pos d with hd0 | hd0
  · rw [h1, hd0]; rfl
  · exfalso
    apply hx
    rw [h1, show d = (d - 1) + 1 by omega, Function.iterate_succ_apply']
    exact predP_mem_fst (iterate_predP_mem_of_lt hP hy (by omega))

theorem eq_of_startP_eq (hP : IsPartialInj P) {x y : V} (hx : x ∉ P.image Prod.fst)
    (hy : y ∉ P.image Prod.fst) (h : startP P x = startP P y) : x = y := by
  rcases le_total (depthP P x) (depthP P y) with hd | hd
  · exact eq_of_startP_eq_aux hP hx hy hd h
  · exact (eq_of_startP_eq_aux hP hy hx hd h.symm).symm

omit [Fintype V] in
theorem closeFun_of_fst {v : V} (hv : v ∈ P.image Prod.fst) : closeFun P v = succP P v := by
  simp [closeFun, hv]

omit [Fintype V] in
theorem closeFun_of_end {v : V} (hv : v ∉ P.image Prod.fst) (hv' : v ∈ P.image Prod.snd) :
    closeFun P v = startP P v := by
  simp [closeFun, hv, hv']

omit [Fintype V] in
theorem closeFun_of_not {v : V} (hv : v ∉ P.image Prod.fst) (hv' : v ∉ P.image Prod.snd) :
    closeFun P v = v := by
  simp [closeFun, hv, hv']

theorem closeFun_mem_snd_iff (hP : IsPartialInj P) {v : V} :
    closeFun P v ∈ P.image Prod.snd ↔ v ∈ P.image Prod.fst := by
  by_cases hv : v ∈ P.image Prod.fst
  · rw [closeFun_of_fst hv]
    exact iff_of_true (Finset.mem_image_of_mem Prod.snd (succP_mem hv)) hv
  by_cases hv' : v ∈ P.image Prod.snd
  · rw [closeFun_of_end hv hv']
    exact iff_of_false (startP_notMem hP hv) hv
  · rw [closeFun_of_not hv hv']
    exact iff_of_false hv' hv

theorem closeFun_injective (hP : IsPartialInj P) : Function.Injective (closeFun P) := by
  intro x y h
  have hxy : x ∈ P.image Prod.fst ↔ y ∈ P.image Prod.fst := by
    rw [← closeFun_mem_snd_iff hP, ← closeFun_mem_snd_iff hP, h]
  by_cases hx : x ∈ P.image Prod.fst
  · have hy := hxy.mp hx
    rw [closeFun_of_fst hx, closeFun_of_fst hy] at h
    have hx' := succP_mem hx
    rw [h] at hx'
    exact congrArg Prod.fst (hP.2.2 _ hx' _ (succP_mem hy) rfl)
  have hy : y ∉ P.image Prod.fst := fun hy => hx (hxy.mpr hy)
  by_cases hx' : x ∈ P.image Prod.snd
  · by_cases hy' : y ∈ P.image Prod.snd
    · rw [closeFun_of_end hx hx', closeFun_of_end hy hy'] at h
      exact eq_of_startP_eq hP hx hy h
    · rw [closeFun_of_end hx hx', closeFun_of_not hy hy'] at h
      exact absurd (h ▸ startP_mem_fst hP hx hx') hy
  · by_cases hy' : y ∈ P.image Prod.snd
    · rw [closeFun_of_not hx hx', closeFun_of_end hy hy'] at h
      exact absurd (h ▸ startP_mem_fst hP hy hy') hx
    · rwa [closeFun_of_not hx hx', closeFun_of_not hy hy'] at h

/-- The closure of a partial injection `P` as a permutation. -/
noncomputable def closePerm (hP : IsPartialInj P) : Perm V :=
  Equiv.ofBijective (closeFun P) (Finite.injective_iff_bijective.mp (closeFun_injective hP))

theorem closePerm_apply (hP : IsPartialInj P) (v : V) : closePerm hP v = closeFun P v := rfl

/-- The orbit of a path end `u` under the closure consists of the vertices `pred^[m] u`, `m ≤ depth u`. -/
theorem closePerm_pow_apply (hP : IsPartialInj P) {u : V} (hu : u ∉ P.image Prod.fst)
    (hu' : u ∈ P.image Prod.snd) (i : ℕ) :
    ∃ m ≤ depthP P u, (closePerm hP ^ i) u = (predP P)^[m] u := by
  induction i with
  | zero => exact ⟨0, Nat.zero_le _, by simp⟩
  | succ i ih =>
    obtain ⟨m, hm, hi⟩ := ih
    rw [pow_succ', Perm.mul_apply, hi, closePerm_apply]
    rcases Nat.eq_zero_or_pos m with h0 | h0
    · subst h0
      exact ⟨depthP P u, le_rfl, closeFun_of_end hu hu'⟩
    · have hmem := iterate_predP_mem_of_lt hP hu (k := m - 1) (by omega)
      refine ⟨m - 1, by omega, ?_⟩
      rw [show m = (m - 1) + 1 by omega, Function.iterate_succ_apply',
        closeFun_of_fst (predP_mem_fst hmem), succP_predP hP hmem, Nat.add_sub_cancel]

theorem isClosure_closePerm (hP : IsPartialInj P) : IsClosure (closePerm hP) (P.image Prod.fst) := by
  refine ⟨fun v hv => ?_, fun u hu v hv huA hvA hsc => ?_⟩
  · rw [Perm.mem_support, closePerm_apply, closeFun_of_fst hv]
    exact fun h => hP.1 _ (succP_mem hv) h.symm
  have hu' : u ∈ P.image Prod.snd := by
    by_contra h
    exact Perm.mem_support.mp hu (by rw [closePerm_apply, closeFun_of_not huA h])
  obtain ⟨i, hi⟩ := hsc.exists_nat_pow_eq
  obtain ⟨m, hmd, hm⟩ := closePerm_pow_apply hP huA hu' i
  rw [hi] at hm
  rcases Nat.eq_zero_or_pos m with h0 | h0
  · rw [hm, h0]; rfl
  · exfalso
    apply hvA
    rw [hm, show m = (m - 1) + 1 by omega, Function.iterate_succ_apply']
    exact predP_mem_fst (iterate_predP_mem_of_lt hP huA (by omega))

theorem permArcsOn_closePerm (hP : IsPartialInj P) : permArcsOn (closePerm hP) (P.image Prod.fst) = P := by
  ext e
  rw [mem_permArcsOn, closePerm_apply]
  constructor
  · rintro ⟨h1, h2⟩
    rw [closeFun_of_fst h1] at h2
    have := succP_mem h1
    rwa [h2] at this
  · intro he
    have h1 : e.1 ∈ P.image Prod.fst := Finset.mem_image_of_mem Prod.fst he
    exact ⟨h1, by rw [closeFun_of_fst h1]; exact succP_eq hP he⟩

end Construction

/-- **Existence of the closure.** Every partial injection is the restriction `θ|_A` of a closure `(θ, A)`. -/
theorem exists_closure {P : Finset (V × V)} (hP : IsPartialInj P) :
    ∃ (θ : Perm V) (A : Finset V), IsClosure θ A ∧ permArcsOn θ A = P :=
  ⟨closePerm hP, P.image Prod.fst, isClosure_closePerm hP, permArcsOn_closePerm hP⟩

/-- The support of a closure `(θ, A)` consists of `A` and the heads of the arcs of `θ|_A`. -/
theorem IsClosure.support_subset {θ : Perm V} {A : Finset V} (hθ : IsClosure θ A) :
    θ.support ⊆ A ∪ (permArcsOn θ A).image Prod.snd := by
  intro v hv
  by_cases hvA : v ∈ A
  · exact Finset.mem_union_left _ hvA
  set a := θ⁻¹ v with ha
  have hθa : θ a = v := by simp [ha]
  have haS : a ∈ θ.support := by rw [← Perm.apply_mem_support, hθa]; exact hv
  have haA : a ∈ A := by
    by_contra haA
    have hsc : θ.SameCycle a v := by rw [← hθa]; exact Perm.sameCycle_apply_right.mpr (.refl θ a)
    have hav := hθ.2 a haS v hv haA hvA hsc
    exact Perm.mem_support.mp haS (by rw [hθa, hav])
  refine Finset.mem_union_right _ (Finset.mem_image.mpr ⟨(a, v), ?_, rfl⟩)
  exact mem_permArcsOn.mpr ⟨haA, hθa⟩

/-! ### Reindexing sums over partial injections -/

open Classical in
/-- **Reindexing.** Let `S` be a set of arc sets and `Θ` a set of permutations such that the restriction
`θ|_A` of every closure with `θ ∈ Θ` lies in `S`, and every closure whose restriction is a partial injection
in `S` has `θ ∈ Θ`. Then a sum over the partial injections in `S` is a sum over the closures `(θ, A)`,
`θ ∈ Θ`. -/
theorem sum_filter_isPartialInj_eq {R : Type*} [AddCommMonoid R] (f : Finset (V × V) → R)
    (S : Finset (Finset (V × V))) (Θ : Finset (Perm V))
    (h1 : ∀ θ ∈ Θ, ∀ A, IsClosure θ A → permArcsOn θ A ∈ S)
    (h2 : ∀ θ A, IsClosure θ A → permArcsOn θ A ∈ S → θ ∈ Θ) :
    ∑ P ∈ S.filter IsPartialInj, f P =
      ∑ θ ∈ Θ, ∑ A ∈ θ.support.powerset.filter (IsClosure θ), f (permArcsOn θ A) := by
  rw [Finset.sum_sigma']
  symm
  refine Finset.sum_bij (fun x _ => permArcsOn x.1 x.2) ?_ ?_ ?_ ?_
  · intro x hx
    simp only [Finset.mem_sigma, Finset.mem_filter, Finset.mem_powerset] at hx
    exact Finset.mem_filter.mpr ⟨h1 _ hx.1 _ hx.2.2, isPartialInj_permArcsOn hx.2.1⟩
  · intro x hx y hy h
    simp only [Finset.mem_sigma, Finset.mem_filter, Finset.mem_powerset] at hx hy
    obtain ⟨h1, h2⟩ := closure_unique hx.2.2 hy.2.2 h
    exact Sigma.ext h1 (heq_of_eq h2)
  · intro P hP
    rw [Finset.mem_filter] at hP
    obtain ⟨θ, A, hc, rfl⟩ := exists_closure hP.2
    refine ⟨⟨θ, A⟩, ?_, rfl⟩
    simp only [Finset.mem_sigma, Finset.mem_filter, Finset.mem_powerset]
    exact ⟨h2 θ A hc hP.1, hc.1, hc⟩
  · intro x _
    rfl

open Classical in
/-- **Reindexing over all partial injections.** A sum over the partial injections `P` is a sum over the
closures `(θ, A)`, with `P = θ|_A`. -/
theorem sum_isPartialInj_eq_sum_closure {R : Type*} [AddCommMonoid R] (f : Finset (V × V) → R) :
    ∑ P ∈ (Finset.univ : Finset (V × V)).powerset.filter IsPartialInj, f P =
      ∑ θ : Perm V, ∑ A ∈ θ.support.powerset.filter (IsClosure θ), f (permArcsOn θ A) :=
  sum_filter_isPartialInj_eq f _ _ (fun _ _ _ _ => Finset.mem_powerset.mpr (Finset.subset_univ _))
    (fun _ _ _ _ => Finset.mem_univ _)

open Classical in
/-- **Reindexing on a vertex set `F`.** The partial injections `P ⊆ F × F` correspond to the closures
`(θ, A)` with `supp θ ⊆ F`. -/
theorem sum_isPartialInj_subset_eq_sum_closure {R : Type*} [AddCommMonoid R]
    (f : Finset (V × V) → R) (F : Finset V) :
    ∑ P ∈ (F ×ˢ F).powerset.filter IsPartialInj, f P =
      ∑ θ ∈ Finset.univ.filter (fun θ : Perm V => θ.support ⊆ F),
        ∑ A ∈ θ.support.powerset.filter (IsClosure θ), f (permArcsOn θ A) := by
  refine sum_filter_isPartialInj_eq f _ _ (fun θ hθ A hA => ?_) (fun θ A hA hP => ?_)
  · rw [Finset.mem_filter] at hθ
    refine Finset.mem_powerset.mpr fun e he => ?_
    obtain ⟨he1, he2⟩ := mem_permArcsOn.mp he
    have hs := hA.1 he1
    refine Finset.mem_product.mpr ⟨hθ.2 hs, ?_⟩
    rw [← he2]
    exact hθ.2 (Perm.apply_mem_support.mpr hs)
  · rw [Finset.mem_powerset] at hP
    refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun v hv => ?_⟩
    rcases Finset.mem_union.mp (hA.support_subset hv) with h | h
    · exact (Finset.mem_product.mp (hP ((mem_permArcsOn (e := (v, θ v))).mpr ⟨h, rfl⟩))).1
    · obtain ⟨e, he, rfl⟩ := Finset.mem_image.mp h
      exact (Finset.mem_product.mp (hP he)).2

end AlonTarsiOrders
