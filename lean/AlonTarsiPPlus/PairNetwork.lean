/-
Copyright (c) 2026 Nils Juenemann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Nils Juenemann
-/
import Mathlib

/-!
# Contraction networks of two antisymmetric matrices

Let `A`, `B` be antisymmetric `n × n` matrices over a commutative `K`-algebra `R`, `n ≠ 0` in `K`. A
*network* on a finite vertex set `S` consists of a list `ys` of edges `(x, y, k)`, labelled by the
matrix `W_k = (A B)^k A`, and a list `zs` of edges `(y, z)`, labelled by `B`; every vertex lies on
exactly one edge of each list or on none (`NetWF`). Its value is the complete contraction
`Σ_{i : S → Fin n} ∏_{(x,y,k)} (W_k)_{i x, i y} ∏_{(y,z)} B_{i y, i z}` (`netVal`).

`netVal_mem` shows that the value is a polynomial in the traces `tr((A B)^k)`, `k ≥ 1`. The proof
follows the cycles of the network: an edge `(x, y, k)` of `ys` and the edge `(y, z)` of `zs` either
close a cycle (`z = x`), which contributes `tr(W_k B) = tr((A B)^{k+1})`, or merge with the edge
`(z, w, k')` of `ys` into the edge `(x, w, k + k' + 1)`, because
`Σ_{a, b} (W_k)_{x a} B_{a b} (W_{k'})_{b w} = (W_{k + k' + 1})_{x w}`. Summing out a vertex is done
by `sum_update`. This is the step "a complete contraction is a product of traces of alternating
products" of the first fundamental theorem.
-/

namespace AlonTarsiPPlus

open Finset
open scoped Matrix

section Network

variable {K : Type*} [Field K] {R : Type*} [CommRing R] [Algebra K R] {n : ℕ}
variable (A B : Matrix (Fin n) (Fin n) R)

/-- `W_k = (A B)^k A`. -/
def netW (k : ℕ) : Matrix (Fin n) (Fin n) R := (A * B) ^ k * A

variable {S : Type*} [Fintype S] [DecidableEq S]

/-- The product of the `ys`-edge labels at the vertex assignment `i`. -/
def prodY (ys : List (S × S × ℕ)) (i : S → Fin n) : R :=
  (ys.map fun e => netW A B e.2.2 (i e.1) (i e.2.1)).prod

/-- The product of the `zs`-edge labels at the vertex assignment `i`. -/
def prodZ (zs : List (S × S)) (i : S → Fin n) : R :=
  (zs.map fun e => B (i e.1) (i e.2)).prod

/-- The value of a network. -/
def netVal (ys : List (S × S × ℕ)) (zs : List (S × S)) : R :=
  ∑ i : S → Fin n, prodY A B ys i * prodZ B zs i

/-- The endpoints of the `ys`-edges. -/
def endsY (ys : List (S × S × ℕ)) : List S := ys.flatMap fun e => [e.1, e.2.1]

/-- The endpoints of the `zs`-edges. -/
def endsZ (zs : List (S × S)) : List S := zs.flatMap fun e => [e.1, e.2]

/-- Well-formed network: every vertex lies on exactly one edge of each kind, or on none. -/
structure NetWF (ys : List (S × S × ℕ)) (zs : List (S × S)) : Prop where
  nodupY : (endsY ys).Nodup
  nodupZ : (endsZ zs).Nodup
  mem_iff : ∀ v, v ∈ endsY ys ↔ v ∈ endsZ zs

theorem prodY_cons (e : S × S × ℕ) (ys : List (S × S × ℕ)) (i : S → Fin n) :
    prodY A B (e :: ys) i = netW A B e.2.2 (i e.1) (i e.2.1) * prodY A B ys i := by
  simp [prodY]

theorem prodZ_cons (e : S × S) (zs : List (S × S)) (i : S → Fin n) :
    prodZ B (e :: zs) i = B (i e.1) (i e.2) * prodZ B zs i := by
  simp [prodZ]

theorem endsY_cons (e : S × S × ℕ) (ys : List (S × S × ℕ)) :
    endsY (e :: ys) = e.1 :: e.2.1 :: endsY ys := by
  simp [endsY]

theorem endsZ_cons (e : S × S) (zs : List (S × S)) :
    endsZ (e :: zs) = e.1 :: e.2 :: endsZ zs := by
  simp [endsZ]

theorem endsY_length (ys : List (S × S × ℕ)) : (endsY ys).length = 2 * ys.length := by
  induction ys with
  | nil => simp [endsY]
  | cons e ys ih => rw [endsY_cons]; simp [ih]; ring

variable {A B}

theorem netW_transpose (hA : Aᵀ = -A) (hB : Bᵀ = -B) (k : ℕ) :
    (netW A B k)ᵀ = -netW A B k := by
  have h1 : ∀ k : ℕ, A * (B * A) ^ k = (A * B) ^ k * A := by
    intro k
    induction k with
    | zero => simp
    | succ k ih =>
      rw [pow_succ, ← mul_assoc, ih, pow_succ]
      simp only [mul_assoc]
  rw [netW, Matrix.transpose_mul, Matrix.transpose_pow, Matrix.transpose_mul, hA, hB]
  simp only [neg_mul_neg, Matrix.neg_mul]
  rw [h1]

theorem netW_swap (hA : Aᵀ = -A) (hB : Bᵀ = -B) (k : ℕ) (a b : Fin n) :
    netW A B k b a = -netW A B k a b := by
  have := congrFun (congrFun (netW_transpose hA hB k) a) b
  simpa using this

theorem B_swap (hB : Bᵀ = -B) (a b : Fin n) : B b a = -B a b := by
  have := congrFun (congrFun hB a) b
  simpa using this

theorem netW_mul_mul (k k' : ℕ) : netW A B k * B * netW A B k' = netW A B (k + k' + 1) := by
  rw [netW, netW, netW, show k + k' + 1 = k + 1 + k' by ring, pow_add, pow_succ]
  simp only [Matrix.mul_assoc]

theorem trace_netW_mul (k : ℕ) : Matrix.trace (netW A B k * B) = Matrix.trace ((A * B) ^ (k + 1)) := by
  rw [netW, pow_succ, Matrix.mul_assoc]

/-- Summing out one vertex: `Σ_i Σ_t F (i[v ↦ t]) = n Σ_i F i`. -/
theorem sum_update {M : Type*} [AddCommMonoid M] (v : S) (F : (S → Fin n) → M) :
    ∑ i : S → Fin n, ∑ t : Fin n, F (Function.update i v t) = n • ∑ i, F i := by
  let e : (S → Fin n) × Fin n → (S → Fin n) × Fin n := fun p => (Function.update p.1 v p.2, p.1 v)
  have he : Function.Involutive e := by
    intro p
    simp [e]
  rw [← Fintype.sum_prod_type', ← Equiv.sum_comp he.toPerm]
  simp only [Function.Involutive.coe_toPerm, e]
  rw [Fintype.sum_prod_type]
  simp [Finset.sum_const, Finset.card_univ, Fintype.card_fin, Finset.smul_sum]

theorem prodY_update {ys : List (S × S × ℕ)} {v : S} (hv : v ∉ endsY ys) (i : S → Fin n)
    (t : Fin n) : prodY A B ys (Function.update i v t) = prodY A B ys i := by
  unfold prodY
  congr 1
  refine List.map_congr_left fun e he => ?_
  have h1 : e.1 ≠ v := fun h => hv (List.mem_flatMap.2 ⟨e, he, by simp [h]⟩)
  have h2 : e.2.1 ≠ v := fun h => hv (List.mem_flatMap.2 ⟨e, he, by simp [h]⟩)
  simp [Function.update_of_ne h1, Function.update_of_ne h2]

theorem prodZ_update {zs : List (S × S)} {v : S} (hv : v ∉ endsZ zs) (i : S → Fin n)
    (t : Fin n) : prodZ B zs (Function.update i v t) = prodZ B zs i := by
  unfold prodZ
  congr 1
  refine List.map_congr_left fun e he => ?_
  have h1 : e.1 ≠ v := fun h => hv (List.mem_flatMap.2 ⟨e, he, by simp [h]⟩)
  have h2 : e.2 ≠ v := fun h => hv (List.mem_flatMap.2 ⟨e, he, by simp [h]⟩)
  simp [Function.update_of_ne h1, Function.update_of_ne h2]

theorem netVal_perm_Y {ys ys' : List (S × S × ℕ)} (h : ys.Perm ys') (zs : List (S × S)) :
    netVal A B ys zs = netVal A B ys' zs := by
  unfold netVal prodY
  simp only [(h.map _).prod_eq]

theorem netVal_perm_Z (ys : List (S × S × ℕ)) {zs zs' : List (S × S)} (h : zs.Perm zs') :
    netVal A B ys zs = netVal A B ys zs' := by
  unfold netVal prodZ
  simp only [(h.map _).prod_eq]

theorem netVal_flip_Z (hB : Bᵀ = -B) (ys : List (S × S × ℕ)) (e : S × S) (zs : List (S × S)) :
    netVal A B ys ((e.2, e.1) :: zs) = -netVal A B ys (e :: zs) := by
  unfold netVal prodZ
  rw [← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  simp only [List.map_cons, List.prod_cons, B_swap hB (i e.1) (i e.2)]
  ring

/-- Bring the `zs`-edge at `y` to the front, oriented away from `y`. -/
theorem extractZ (hB : Bᵀ = -B) {y : S} {zs : List (S × S)} (hy : y ∈ endsZ zs) :
    ∃ (z : S) (zs'' : List (S × S)) (s : R), (s = 1 ∨ s = -1) ∧
      (endsZ ((y, z) :: zs'')).Perm (endsZ zs) ∧
      ∀ ys : List (S × S × ℕ), netVal A B ys zs = s * netVal A B ys ((y, z) :: zs'') := by
  obtain ⟨e, he, hye⟩ := List.mem_flatMap.1 hy
  have hp : zs.Perm (e :: zs.erase e) := List.perm_cons_erase he
  have hpe : (endsZ (e :: zs.erase e)).Perm (endsZ zs) := (List.Perm.flatMap_right _ hp).symm
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hye
  rcases hye with rfl | rfl
  · refine ⟨e.2, zs.erase e, 1, Or.inl rfl, hpe, fun ys => ?_⟩
    rw [one_mul, netVal_perm_Z ys hp]
  · refine ⟨e.1, zs.erase e, -1, Or.inr rfl, ?_, fun ys => ?_⟩
    · refine List.Perm.trans ?_ hpe
      rw [endsZ_cons, endsZ_cons]
      exact List.Perm.swap _ _ _
    · rw [netVal_perm_Z ys hp, show ((e.2, e.1) : S × S) = (e.2, e.1) from rfl,
        netVal_flip_Z hB ys e]
      ring

/-- Bring the `ys`-edge at `z` to the front, oriented away from `z`. -/
theorem extractY (hA : Aᵀ = -A) (hB : Bᵀ = -B) {z : S} {ys : List (S × S × ℕ)}
    (hz : z ∈ endsY ys) :
    ∃ (w : S) (k : ℕ) (ys'' : List (S × S × ℕ)) (s : R), (s = 1 ∨ s = -1) ∧
      (endsY ((z, w, k) :: ys'')).Perm (endsY ys) ∧
      ∀ (pre : S × S × ℕ) (zs : List (S × S)),
        netVal A B (pre :: ys) zs = s * netVal A B (pre :: (z, w, k) :: ys'') zs := by
  obtain ⟨e, he, hze⟩ := List.mem_flatMap.1 hz
  have hp : ys.Perm (e :: ys.erase e) := List.perm_cons_erase he
  have hpe : (endsY (e :: ys.erase e)).Perm (endsY ys) := (List.Perm.flatMap_right _ hp).symm
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hze
  rcases hze with rfl | rfl
  · refine ⟨e.2.1, e.2.2, ys.erase e, 1, Or.inl rfl, hpe, fun pre zs => ?_⟩
    rw [one_mul]
    exact netVal_perm_Y (hp.cons pre) zs
  · refine ⟨e.1, e.2.2, ys.erase e, -1, Or.inr rfl, ?_, fun pre zs => ?_⟩
    · refine List.Perm.trans ?_ hpe
      rw [endsY_cons, endsY_cons]
      exact List.Perm.swap _ _ _
    · rw [netVal_perm_Y (hp.cons pre) zs]
      unfold netVal prodY
      rw [neg_one_mul, ← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun i _ => ?_
      simp only [List.map_cons, List.prod_cons, netW_swap hA hB e.2.2 (i e.1) (i e.2.1)]
      ring

/-- **Contraction networks are polynomials in the traces** `tr((A B)^k)`, `k ≥ 1`. -/
theorem netVal_mem (hA : Aᵀ = -A) (hB : Bᵀ = -B) (hn : (n : K) ≠ 0) :
    ∀ (m : ℕ) (ys : List (S × S × ℕ)) (zs : List (S × S)), ys.length = m → NetWF ys zs →
      netVal A B ys zs ∈
        Algebra.adjoin K (Set.range fun k : ℕ => Matrix.trace ((A * B) ^ (k + 1))) := by
  intro m
  induction m using Nat.strong_induction_on with
  | _ m ih =>
  intro ys zs hlen hwf
  set Alg := Algebra.adjoin K (Set.range fun k : ℕ => Matrix.trace ((A * B) ^ (k + 1)))
  have hinv : ∀ x : R, (n • n • x) ∈ Alg → x ∈ Alg := by
    intro x hx
    have : x = ((n : K)⁻¹ * (n : K)⁻¹) • (n • n • x) := by
      rw [← Nat.cast_smul_eq_nsmul K, ← Nat.cast_smul_eq_nsmul K, smul_smul, smul_smul]
      rw [show ((n : K)⁻¹ * (n : K)⁻¹ * (n : K) * (n : K)) = 1 by field_simp, one_smul]
    rw [this]
    exact Subalgebra.smul_mem _ hx _
  rcases ys with _ | ⟨⟨x, y, k⟩, ys'⟩
  · -- no edges
    have hz : zs = [] := by
      rcases zs with _ | ⟨e, zs⟩
      · rfl
      · exfalso
        have := (hwf.mem_iff e.1).2 (by simp [endsZ])
        simp [endsY] at this
    subst hz
    have : netVal A B ([] : List (S × S × ℕ)) ([] : List (S × S)) = (Fintype.card (S → Fin n) : R) := by
      simp [netVal, prodY, prodZ]
    rw [this]
    exact Subalgebra.natCast_mem _ _
  · have hY := hwf.nodupY
    rw [endsY_cons] at hY
    have hxy : x ≠ y := by
      intro h; subst h; simp at hY
    have hyZ : y ∈ endsZ zs := (hwf.mem_iff y).1 (by simp [endsY_cons])
    obtain ⟨z, zs'', s, hs, hpz, hval⟩ := extractZ hB hyZ
    have hsmem : ∀ v : R, v ∈ Alg → s * v ∈ Alg := by
      intro v hv
      rcases hs with rfl | rfl
      · simpa using hv
      · simpa using Subalgebra.neg_mem _ hv
    rw [hval]
    refine hsmem _ ?_
    have hZ : (endsZ ((y, z) :: zs'')).Nodup := hpz.nodup_iff.2 hwf.nodupZ
    have hmem : ∀ v, v ∈ endsY ((x, y, k) :: ys') ↔ v ∈ endsZ ((y, z) :: zs'') := fun v =>
      (hwf.mem_iff v).trans hpz.mem_iff.symm
    rw [endsZ_cons] at hZ
    have hyz : y ≠ z := by intro h; subst h; simp at hZ
    have hyY' : y ∉ endsY ys' := by simp at hY; tauto
    have hxY' : x ∉ endsY ys' := by simp at hY; tauto
    have hyZ' : y ∉ endsZ zs'' := by simp at hZ; tauto
    have hzZ' : z ∉ endsZ zs'' := by simp at hZ; tauto
    by_cases hzx : z = x
    · -- the edges close a cycle of length two
      subst hzx
      have hlen' : ys'.length < m := by simp at hlen; omega
      have hwf' : NetWF ys' zs'' := by
        refine ⟨hY.of_cons.of_cons, hZ.of_cons.of_cons, fun v => ?_⟩
        constructor
        · intro hv
          have hv1 : v ≠ z := fun h => hxY' (h ▸ hv)
          have hv2 : v ≠ y := fun h => hyY' (h ▸ hv)
          have := (hmem v).1 (by rw [endsY_cons]; simp [hv])
          rw [endsZ_cons] at this
          simpa [hv1, hv2] using this
        · intro hv
          have hv1 : v ≠ z := fun h => hzZ' (h ▸ hv)
          have hv2 : v ≠ y := fun h => hyZ' (h ▸ hv)
          have := (hmem v).2 (by rw [endsZ_cons]; simp [hv])
          rw [endsY_cons] at this
          simpa [hv1, hv2] using this
      have IH := ih _ hlen' ys' zs'' rfl hwf'
      refine hinv _ ?_
      have key : n • n • netVal A B ((z, y, k) :: ys') ((y, z) :: zs'') =
          Matrix.trace ((A * B) ^ (k + 1)) * netVal A B ys' zs'' := by
        rw [← trace_netW_mul]
        unfold netVal
        rw [← sum_update y, ← sum_update z, Finset.mul_sum]
        refine Finset.sum_congr rfl fun i _ => ?_
        have h1 : ∀ a b : Fin n,
            prodY A B ((z, y, k) :: ys') (Function.update (Function.update i z a) y b) *
              prodZ B ((y, z) :: zs'') (Function.update (Function.update i z a) y b) =
            (netW A B k a b * B b a) * (prodY A B ys' i * prodZ B zs'' i) := by
          intro a b
          rw [prodY_cons, prodZ_cons, prodY_update hyY', prodY_update hxY', prodZ_update hyZ',
            prodZ_update hzZ']
          simp only [Function.update_self, Function.update_of_ne hxy]
          ring
        simp only [h1, ← Finset.sum_mul, Matrix.trace, Matrix.diag, Matrix.mul_apply]
      rw [key]
      exact Subalgebra.mul_mem _ (Algebra.subset_adjoin ⟨k, rfl⟩) IH
    · -- the edges merge with the `ys`-edge at `z`
      have hzY : z ∈ endsY ((x, y, k) :: ys') := (hmem z).2 (by rw [endsZ_cons]; simp)
      rw [endsY_cons] at hzY
      have hzY' : z ∈ endsY ys' := by
        simp only [List.mem_cons] at hzY
        rcases hzY with h | h | h
        · exact absurd h hzx
        · exact absurd h.symm hyz
        · exact h
      obtain ⟨w, k', ys'', s', hs', hpy, hvalY⟩ := extractY hA hB hzY'
      rw [hvalY]
      have hsmem' : ∀ v : R, v ∈ Alg → s' * v ∈ Alg := by
        intro v hv
        rcases hs' with rfl | rfl
        · simpa using hv
        · simpa using Subalgebra.neg_mem _ hv
      refine hsmem' _ ?_
      have hY2 : (x :: y :: z :: w :: endsY ys'').Nodup := by
        have := ((hpy.cons y).cons x).nodup_iff.2 hY
        rwa [endsY_cons] at this
      have hlen2 : ys'.length = ys''.length + 1 := by
        have := hpy.length_eq
        rw [endsY_length, endsY_length] at this
        simp at this
        omega
      have hmem2 : ∀ v, v ∈ x :: y :: z :: w :: endsY ys'' ↔ v ∈ y :: z :: endsZ zs'' := by
        intro v
        have h1 := hmem v
        rw [endsY_cons, endsZ_cons] at h1
        rw [← h1]
        simp only [List.mem_cons]
        have h2 := hpy.mem_iff (a := v)
        rw [endsY_cons] at h2
        simp only [List.mem_cons] at h2
        rw [← h2]
      simp only [List.nodup_cons, List.mem_cons, not_or] at hY2
      obtain ⟨⟨hxy', hxz, hxw, hxY''⟩, ⟨hyz', hyw, hyY''⟩, ⟨hzw, hzY''⟩, hwY'', hY''⟩ := hY2
      have hwf' : NetWF ((x, w, k + k' + 1) :: ys'') zs'' := by
        refine ⟨?_, hZ.of_cons.of_cons, fun v => ?_⟩
        · rw [endsY_cons]
          simp only [List.nodup_cons, List.mem_cons, not_or]
          exact ⟨⟨hxw, hxY''⟩, hwY'', hY''⟩
        · rw [endsY_cons]
          have h1 := hmem2 v
          simp only [List.mem_cons] at h1 ⊢
          constructor
          · intro hv
            have hvy : v ≠ y := by
              rintro rfl
              rcases hv with h | h | h
              · exact hxy' h.symm
              · exact hyw h
              · exact hyY'' h
            have hvz : v ≠ z := by
              rintro rfl
              rcases hv with h | h | h
              · exact hxz h.symm
              · exact hzw h
              · exact hzY'' h
            have hv' : v = x ∨ v = y ∨ v = z ∨ v = w ∨ v ∈ endsY ys'' := by
              rcases hv with h | h | h
              · exact Or.inl h
              · exact Or.inr (Or.inr (Or.inr (Or.inl h)))
              · exact Or.inr (Or.inr (Or.inr (Or.inr h)))
            rcases h1.1 hv' with h | h | h
            · exact absurd h hvy
            · exact absurd h hvz
            · exact h
          · intro hv
            have hvy : v ≠ y := by rintro rfl; exact hyZ' hv
            have hvz : v ≠ z := by rintro rfl; exact hzZ' hv
            rcases h1.2 (Or.inr (Or.inr hv)) with h | h | h | h | h
            · exact Or.inl h
            · exact absurd h hvy
            · exact absurd h hvz
            · exact Or.inr (Or.inl h)
            · exact Or.inr (Or.inr h)
      have hlen' : ((x, w, k + k' + 1) :: ys'').length < m := by
        simp at hlen ⊢; omega
      have IH := ih _ hlen' _ zs'' rfl hwf'
      refine hinv _ ?_
      have key : n • n • netVal A B ((x, y, k) :: (z, w, k') :: ys'') ((y, z) :: zs'') =
          netVal A B ((x, w, k + k' + 1) :: ys'') zs'' := by
        unfold netVal
        rw [← sum_update z, ← sum_update y]
        refine Finset.sum_congr rfl fun i _ => ?_
        have h1 : ∀ a b : Fin n,
            prodY A B ((x, y, k) :: (z, w, k') :: ys'') (Function.update (Function.update i y a) z b) *
              prodZ B ((y, z) :: zs'') (Function.update (Function.update i y a) z b) =
            (netW A B k (i x) a * B a b * netW A B k' b (i w)) * (prodY A B ys'' i * prodZ B zs'' i) := by
          intro a b
          rw [prodY_cons, prodY_cons, prodZ_cons, prodY_update hzY'', prodY_update hyY'',
            prodZ_update hzZ', prodZ_update hyZ']
          simp only [Function.update_self, Function.update_of_ne hxz, Function.update_of_ne hxy',
            Function.update_of_ne hyz', Function.update_of_ne (Ne.symm hzw),
            Function.update_of_ne (Ne.symm hyw)]
          ring
        simp only [h1]
        rw [prodY_cons, ← netW_mul_mul (A := A) (B := B) k k']
        simp only [Matrix.mul_apply, Finset.sum_mul]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun b _ => Finset.sum_congr rfl fun a _ => by ring
      rw [key]
      exact IH

end Network

end AlonTarsiPPlus
