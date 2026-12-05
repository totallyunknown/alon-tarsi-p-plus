/-
Copyright (c) 2026 Nils Juenemann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Nils Juenemann
-/
import Mathlib
import AlonTarsiOrders.CircuitPolynomial
import AlonTarsiOrders.Unipotent

/-!
# The determinant formula for `j_n` and the forced roots (Lemmas 2.2, 2.3, 2.4)

This file proves Lemma 2.2 (determinant formula), Lemma 2.3 (forced roots) and the link of
Lemma 2.4 between `U_n`, `D_n` and the ladder polynomial `g_n`, from Section 2 of the paper "The
Alon-Tarsi conjecture at orders 26, 94 and 118".

Let `E` be the arc set of `K_n^*` (`StarArc n`), `x_e` (`e ∈ E`) indeterminates over `ℤ`, and `X` the
`n × n` matrix with `X_uu = 0` and `X_uv = x_(u,v)` (`arcMatrix n`). For `F ⊆ E` let `x^F` be the
squarefree monomial `∏_{e ∈ F} x_e` (exponent vector `arcExponent F`) and `j(F; t)` the circuit
partition polynomial of the subdigraph of `K_n^*` with arc set `F` (`subStar n F`).

## Proof of Lemma 2.2

The paper works in `ℚ[x]/(x_e^2)` with `log` and `exp`. Here the proof is combinatorial:

1. `det(I - X) = ∑_σ sgn(σ) (-1)^|σ| x^σ` over all permutations `σ` of the vertices, where `x^σ` is
   the product over the arcs `(u, σ u)`, `σ u ≠ u` (`det_one_sub_arcMatrix`, equation (2.2)). Hence
   `[x^F] det(I - X)^a` is the signed count of the `a`-tuples `(π_1, ..., π_a)` whose arc sets
   partition `F` (`coeff_det_pow_eq_sum`, `IsArcPartition`).
2. `(-a)^c(T) = (-1)^|F| sgn(T) a^c(T)`, and `a^c(T)` counts the colourings of the arcs with `a`
   colours that are constant on the closed trails of `T` (`card_filter_invariant`). For a colouring
   with two arcs of the same colour and the same tail, exchanging their successors in `T` is a
   sign-reversing involution (`Multidigraph.sum_sign_eq_zero_of_not_proper`). For a proper
   colouring `κ` the pairs `(κ, T)` correspond to the partitioning tuples: `π_c` maps the tail of
   each arc of colour `c` to its head, and `sgn(T) = ∏_c sgn(π_c)` because `T` is conjugate to the
   restriction of `(c, u) ↦ (c, π_c u)` to the pairs `(κ e, tail e)` (`toTuple`,
   `sum_arcPartitions`).

## Main results

* `coeff_det_pow`: Lemma 2.2 for every arc set, `[x^F] det(I - X)^a = j(F; -a)`;
  `coeff_det_pow_univ`: `[x^E] det(I - X)^a = j_n(-a)`.
* `circuitPolyStar_eval_neg_eq_zero`: Lemma 2.3, `j_n(-a) = 0` for `0 ≤ a ≤ n - 2`.
* `ladderPoly n` (`g_n`), `circuitPolyStar_eq_mul_ladderPoly`: `j_n = t (t + 1) ... (t + n - 2) g_n`;
  `natDegree_ladderPoly`: `deg g_n = binom(n - 1, 2)`.
* `circuitPolyStar_eval_one_sub`: `j_n(1 - n) = c_{n-1}(J - I)`, the signed count of the Latin
  squares with constant diagonal (`diagSignedCount n`); `diagSignedCount_eq_ladderPoly`:
  `c_{n-1}(J - I) = (-1)^(n-1) (n - 1)! g_n(1 - n)`.
* `unipotentSignedCount_eq_ladderPoly`: Lemma 2.4 (2), `U_n = (-1)^(n-1) g_n(1 - n)`.
* `signedLatinCount_eq_ladderPoly`: Lemma 2.4 (3), `D_n = n! (n - 1)! (-1)^(n-1) g_n(1 - n)` for even
  `n`.
* For Lemma 5.1: `circuitPoly_eval_neg_add` (`j(E₀; -(a + b)) = ∑_{F ⊆ E₀} j(F; -a) j(E₀ \ F; -b)`),
  `circuitPoly_comp_sub`, `derivative_circuitPolyStar_eval_neg`
  (`j_n'(-k) = ∑_F [x^F] det(I - X)^k ec(K_n^* - F)`) and
  `derivative_circuitPolyStar_eval_neg_eq_sum` (the same as a sum over `k`-tuples of arc-disjoint
  partial derangements), with `ec(H)` = `eulerCircuitCount H`.
-/

namespace AlonTarsiOrders

open Finset Polynomial Equiv
open scoped Nat

/-! ### Colourings constant on the cycles of a permutation -/

section Colourings

variable {α β : Type*} [Fintype α]

/-- A map constant along `T` is constant on the cycles of `T`. -/
theorem eq_of_sameCycle {T : Perm α} {κ : α → β} (hκ : ∀ x, κ (T x) = κ x) {x y : α}
    (h : T.SameCycle x y) : κ x = κ y := by
  obtain ⟨i, -, rfl⟩ := h.exists_pow_eq'
  clear h
  induction i with
  | zero => rfl
  | succ i ih => rw [pow_succ', Perm.mul_apply, hκ, ih]

/-- The number of colourings `κ : α → β` constant along `T` is `|β| ^ c(T)`. -/
theorem card_filter_invariant [DecidableEq α] [Fintype β] [DecidableEq β] (T : Perm α) :
    #(univ.filter fun κ : α → β => ∀ x, κ (T x) = κ x) = Fintype.card β ^ numCycles T := by
  classical
  let e : {κ : α → β // ∀ x, κ (T x) = κ x} ≃ (Quotient (Perm.SameCycle.setoid T) → β) :=
    { toFun := fun κ => Quotient.lift κ.1 fun _ _ h => eq_of_sameCycle κ.2 h
      invFun := fun f => ⟨fun x => f (Quotient.mk _ x), fun x =>
        congrArg f (Quotient.sound (Perm.sameCycle_apply_left.2 (Perm.SameCycle.refl T x)))⟩
      left_inv := fun κ => rfl
      right_inv := fun f => funext fun q => Quotient.inductionOn q fun _ => rfl }
  rw [← Fintype.card_subtype, ← Nat.card_eq_fintype_card, Nat.card_congr e, Nat.card_fun,
    Nat.card_eq_fintype_card, numCycles]

end Colourings

/-! ### Permutations of a product preserving the first coordinate -/

section Fibre

variable {γ β : Type*}

/-- The inverse of a permutation preserving the first coordinate preserves it. -/
theorem inv_fst_of_fst {Q : Perm (γ × β)} (hQ : ∀ p, (Q p).1 = p.1) (p : γ × β) :
    (Q⁻¹ p).1 = p.1 := by
  conv_rhs => rw [← Q.apply_symm_apply p]
  exact (hQ _).symm

/-- The restriction of a permutation of `γ × β` preserving the first coordinate to the fibre over
`c`. -/
def fibrePerm (Q : Perm (γ × β)) (hQ : ∀ p, (Q p).1 = p.1) (c : γ) : Perm β where
  toFun b := (Q (c, b)).2
  invFun b := (Q⁻¹ (c, b)).2
  left_inv b := by
    have h1 : Q (c, b) = (c, (Q (c, b)).2) := Prod.ext (hQ _) rfl
    simp only
    rw [← h1]
    simp
  right_inv b := by
    have h1 : Q⁻¹ (c, b) = (c, (Q⁻¹ (c, b)).2) := Prod.ext (inv_fst_of_fst hQ _) rfl
    simp only
    rw [← h1]
    simp

/-- A permutation preserving the first coordinate is the product of its fibre permutations. -/
theorem prodCongrRight_fibrePerm (Q : Perm (γ × β)) (hQ : ∀ p, (Q p).1 = p.1) :
    prodCongrRight (fibrePerm Q hQ) = Q := by
  ext p
  · exact (hQ p).symm
  · rfl

end Fibre

/-! ### Proper colourings and the cancellation of improper ones -/

namespace Multidigraph

variable {V E C : Type*} [Fintype E] [DecidableEq E] [DecidableEq V] (G : Multidigraph V E)

/-- A colouring of the arcs is proper if distinct arcs of the same colour have distinct tails. -/
def IsProperColouring (κ : E → C) : Prop :=
  ∀ e f, κ e = κ f → G.tail e = G.tail f → e = f

/-- For an improper colouring `κ`, the signs of the transition systems along which `κ` is constant
cancel: exchanging the successors of two arcs `e₁ ≠ e₂` of the same colour and with the same tail
(`T ↦ (e₁ e₂) T`) is a sign-reversing involution. -/
theorem sum_sign_eq_zero_of_not_proper [DecidableEq C] (κ : E → C) (hκ : ¬ G.IsProperColouring κ) :
    ∑ T ∈ G.transitionSystems.filter (fun T => ∀ e, κ (T e) = κ e), (Perm.sign T : ℤ) = 0 := by
  simp only [IsProperColouring, not_forall] at hκ
  obtain ⟨e₁, e₂, hc, ht, hne⟩ := hκ
  have hκs : ∀ x, κ (swap e₁ e₂ x) = κ x := fun x => by
    rcases eq_or_ne x e₁ with rfl | h1
    · rw [swap_apply_left, hc]
    rcases eq_or_ne x e₂ with rfl | h2
    · rw [swap_apply_right, hc]
    · rw [swap_apply_of_ne_of_ne h1 h2]
  have hts : ∀ x, G.tail (swap e₁ e₂ x) = G.tail x := fun x => by
    rcases eq_or_ne x e₁ with rfl | h1
    · rw [swap_apply_left, ht]
    rcases eq_or_ne x e₂ with rfl | h2
    · rw [swap_apply_right, ht]
    · rw [swap_apply_of_ne_of_ne h1 h2]
  refine sum_involution (fun T _ => swap e₁ e₂ * T) (fun T _ => ?_) (fun T _ _ h => ?_)
    (fun T hT => ?_) (fun T _ => swap_mul_self_mul e₁ e₂ T)
  · rw [Perm.sign_mul, Perm.sign_swap hne]
    simp
  · have := congrArg (fun S : Perm E => S (T⁻¹ e₁)) h
    simp at this
    exact hne this.symm
  · simp only [mem_filter, mem_transitionSystems, Perm.mul_apply] at hT ⊢
    exact ⟨fun e => by rw [hts, hT.1 e], fun e => by rw [hκs, hT.2 e]⟩

end Multidigraph

/-! ### Subdigraphs of `K_n^*` and tuples of permutations partitioning their arcs -/

/-- The arcs of `K_n^*`: ordered pairs of distinct vertices. -/
abbrev StarArc (n : ℕ) := {p : Fin n × Fin n // p.1 ≠ p.2}

/-- The subdigraph of `K_n^*` with arc set `F`. -/
def subStar (n : ℕ) (F : Finset (StarArc n)) : Multidigraph (Fin n) F where
  tail e := e.1.1.1
  head e := e.1.1.2

variable {n a : ℕ}

/-- A tuple `π = (π_1, ..., π_a)` of permutations of the vertices partitions the arc set `F` if every
arc `(u, v)` of `F` is of the form `(u, π_c u)` for exactly one `c`, and every other arc for none.
Equivalently, the arc sets of the partial derangements `π_c` (their non-trivial cycles) are
pairwise disjoint with union `F`. -/
def IsArcPartition (F : Finset (StarArc n)) (π : Fin a → Perm (Fin n)) : Prop :=
  ∀ e : StarArc n, #(univ.filter fun c => π c e.1.1 = e.1.2) = if e ∈ F then 1 else 0

/-- Being a partitioning tuple is decidable. -/
instance (F : Finset (StarArc n)) : DecidablePred (IsArcPartition (a := a) F) :=
  fun _ => Fintype.decidableForallFintype

section ArcPartition

variable {F : Finset (StarArc n)} {π : Fin a → Perm (Fin n)}

/-- A moved point of some `π_c` gives an arc of `F`. -/
theorem IsArcPartition.mem (hπ : IsArcPartition F π) {c : Fin a} {u : Fin n} (h : π c u ≠ u) :
    (⟨(u, π c u), Ne.symm h⟩ : StarArc n) ∈ F := by
  by_contra hF
  have := hπ ⟨(u, π c u), Ne.symm h⟩
  rw [ite_eq_right_of_eq_false _ _ (eq_false hF), card_eq_zero, filter_eq_empty_iff] at this
  exact this (mem_univ c) rfl

/-- Every arc of `F` is covered by some `π_c`. -/
theorem IsArcPartition.exists (hπ : IsArcPartition F π) {e : StarArc n} (he : e ∈ F) :
    ∃ c, π c e.1.1 = e.1.2 := by
  have := hπ e
  rw [ite_eq_left_of_eq_true _ _ (eq_true he), card_eq_one] at this
  obtain ⟨c, hc⟩ := this
  have hc' : c ∈ ({c} : Finset (Fin a)) := mem_singleton_self c
  rw [← hc, mem_filter] at hc'
  exact ⟨c, hc'.2⟩

/-- Every arc of `F` is covered by only one `π_c`. -/
theorem IsArcPartition.unique (hπ : IsArcPartition F π) {e : StarArc n} (he : e ∈ F) {c c' : Fin a}
    (h : π c e.1.1 = e.1.2) (h' : π c' e.1.1 = e.1.2) : c = c' := by
  have := hπ e
  rw [ite_eq_left_of_eq_true _ _ (eq_true he)] at this
  exact card_le_one.1 this.le c (mem_filter.2 ⟨mem_univ _, h⟩) c' (mem_filter.2 ⟨mem_univ _, h'⟩)

end ArcPartition

/-! ### From a proper colouring and a transition system to a tuple of permutations -/

section Tuple

variable {F : Finset (StarArc n)}

/-- The tail of an arc of `subStar n F`. -/
@[simp]
theorem subStar_tail (e : F) : (subStar n F).tail e = e.1.1.1 := rfl

/-- The head of an arc of `subStar n F`. -/
@[simp]
theorem subStar_head (e : F) : (subStar n F).head e = e.1.1.2 := rfl

/-- The pair (colour, tail) of an arc. For a proper colouring it determines the arc. -/
def colourTail (κ : F → Fin a) (e : F) : Fin a × Fin n := (κ e, e.1.1.1)

/-- For a proper colouring, colour and tail determine the arc. -/
theorem colourTail_injective {κ : F → Fin a} (hκ : (subStar n F).IsProperColouring κ) :
    Function.Injective (colourTail κ) := fun e f h =>
  hκ e f (congrArg Prod.fst h) (congrArg Prod.snd h)

variable {κ : F → Fin a} (hκ : (subStar n F).IsProperColouring κ) (T : Perm F)

/-- The permutation of `Fin a × Fin n` that maps `(κ e, tail e)` to `(κ (T e), tail (T e))` and fixes
the pairs that are not of this form. -/
noncomputable def extendedPerm : Perm (Fin a × Fin n) :=
  @Perm.extendDomain _ _ T _ (Classical.decPred _)
    (ofInjective (colourTail κ) (colourTail_injective hκ))

/-- The extended permutation on the pairs `(κ e, tail e)`. -/
theorem extendedPerm_colourTail (e : F) :
    extendedPerm hκ T (colourTail κ e) = colourTail κ (T e) := by
  have := @Perm.extendDomain_apply_image _ _ T _ (Classical.decPred _)
    (ofInjective (colourTail κ) (colourTail_injective hκ)) e
  simp only [ofInjective_apply] at this
  exact this

/-- The extended permutation fixes the pairs that are not of the form `(κ e, tail e)`. -/
theorem extendedPerm_of_notMem {p : Fin a × Fin n} (h : p ∉ Set.range (colourTail κ)) :
    extendedPerm hκ T p = p :=
  @Perm.extendDomain_apply_not_subtype _ _ T _ (Classical.decPred _)
    (ofInjective (colourTail κ) (colourTail_injective hκ)) _ h

variable {T} (hT : ∀ e, κ (T e) = κ e)

include hT in
/-- If `κ` is constant along `T`, the extended permutation preserves the colour. -/
theorem extendedPerm_fst (p : Fin a × Fin n) : (extendedPerm hκ T p).1 = p.1 := by
  by_cases h : p ∈ Set.range (colourTail κ)
  · obtain ⟨e, rfl⟩ := h
    rw [extendedPerm_colourTail]
    exact hT e
  · rw [extendedPerm_of_notMem hκ T h]

/-- The tuple of permutations `π_c` of the vertices determined by a proper colouring `κ` and a
transition system `T` constant on the colours: `π_c` maps the tail of each arc `e` of colour `c` to
the tail of `T e` (the head of `e`), and fixes the vertices without an arc of colour `c` leaving. -/
noncomputable def toTuple : Fin a → Perm (Fin n) :=
  fibrePerm (extendedPerm hκ T) (extendedPerm_fst hκ hT)

/-- `π_c u` is the second coordinate of the image of `(c, u)`. -/
theorem toTuple_apply (c : Fin a) (u : Fin n) :
    toTuple hκ hT c u = (extendedPerm hκ T (c, u)).2 := rfl

/-- `π_(κ e)` maps the tail of `e` to the tail of `T e`. -/
theorem toTuple_colour_tail (e : F) : toTuple hκ hT (κ e) e.1.1.1 = (T e).1.1.1 :=
  congrArg Prod.snd (extendedPerm_colourTail hκ T e)

/-- `π_c` fixes the vertices without an arc of colour `c` leaving them. -/
theorem toTuple_of_not {c : Fin a} {u : Fin n} (h : ∀ e : F, ¬(κ e = c ∧ e.1.1.1 = u)) :
    toTuple hκ hT c u = u := by
  rw [toTuple_apply, extendedPerm_of_notMem]
  rintro ⟨e, he⟩
  exact h e (Prod.ext_iff.1 he)

/-- The product of the signs of the `π_c` is the sign of `T`. -/
theorem prod_sign_toTuple : ∏ c, (Perm.sign (toTuple hκ hT c) : ℤ) = Perm.sign T := by
  classical
  have h := Perm.sign_prodCongrRight (toTuple hκ hT)
  have h2 : Perm.sign (extendedPerm hκ T) = Perm.sign T :=
    @Perm.sign_extendDomain _ _ _ _ _ _ T _ (Classical.decPred _) _
  rw [toTuple, prodCongrRight_fibrePerm, h2] at h
  rw [h, Units.coe_prod]
  rfl

variable (hTS : T ∈ (subStar n F).transitionSystems)

include hTS in
/-- `π_c u = v` for an arc `(u, v)` iff it is an arc of `F` of colour `c`. -/
theorem toTuple_apply_eq_iff (e₀ : StarArc n) (c : Fin a) :
    toTuple hκ hT c e₀.1.1 = e₀.1.2 ↔ ∃ h : e₀ ∈ F, κ ⟨e₀, h⟩ = c := by
  rw [Multidigraph.mem_transitionSystems] at hTS
  constructor
  · intro h
    by_cases hex : ∃ e : F, κ e = c ∧ e.1.1.1 = e₀.1.1
    · obtain ⟨e, rfl, hu⟩ := hex
      rw [← hu, toTuple_colour_tail] at h
      have h2 := hTS e
      simp only [subStar_tail, subStar_head] at h2
      have he : e.1 = e₀ := Subtype.ext (Prod.ext hu (h2.symm.trans h))
      subst he
      exact ⟨e.2, rfl⟩
    · rw [toTuple_of_not hκ hT (fun e he => hex ⟨e, he⟩)] at h
      exact absurd h e₀.2
  · rintro ⟨h, rfl⟩
    rw [toTuple_colour_tail]
    exact hTS ⟨e₀, h⟩

include hTS in
/-- The tuple partitions the arcs of `F`. -/
theorem isArcPartition_toTuple : IsArcPartition F (toTuple hκ hT) := by
  intro e₀
  simp_rw [toTuple_apply_eq_iff hκ hT hTS]
  by_cases h : e₀ ∈ F
  · rw [ite_eq_left_of_eq_true _ _ (eq_true h), card_eq_one]
    refine ⟨κ ⟨e₀, h⟩, ?_⟩
    ext c
    simp [h, eq_comm]
  · rw [ite_eq_right_of_eq_false _ _ (eq_false h), card_eq_zero, filter_eq_empty_iff]
    rintro c - ⟨h', -⟩
    exact h h'

end Tuple

/-! ### From a tuple of permutations to a proper colouring and a transition system -/

section FromTuple

variable {F : Finset (StarArc n)} {π : Fin a → Perm (Fin n)} (hπ : IsArcPartition F π)

/-- The colour of an arc of `F`: the index `c` with `π_c (tail e) = head e`. -/
noncomputable def colourOf (e : F) : Fin a := (hπ.exists e.2).choose

/-- The defining property of `colourOf`. -/
theorem colourOf_spec (e : F) : π (colourOf hπ e) e.1.1.1 = e.1.1.2 :=
  (hπ.exists e.2).choose_spec

omit hπ in
/-- If `π_c` maps the tail of an arc to its head, it moves the head. -/
theorem apply_head_ne {c : Fin a} {e : StarArc n} (h : π c e.1.1 = e.1.2) : π c e.1.2 ≠ e.1.2 := by
  intro h'
  exact e.2 ((π c).injective (h.trans h'.symm))

/-- The successor of an arc `e` of colour `c`: the arc `(head e, π_c (head e))`. -/
noncomputable def succArc (e : F) : F :=
  ⟨⟨(e.1.1.2, π (colourOf hπ e) e.1.1.2), Ne.symm (apply_head_ne (colourOf_spec hπ e))⟩,
    hπ.mem (apply_head_ne (colourOf_spec hπ e))⟩

/-- An arc and its successor have the same colour. -/
theorem colourOf_succArc (e : F) : colourOf hπ (succArc hπ e) = colourOf hπ e :=
  hπ.unique (succArc hπ e).2 (colourOf_spec hπ (succArc hπ e)) rfl

/-- The colouring by `colourOf` is proper. -/
theorem colourOf_isProper : (subStar n F).IsProperColouring (colourOf hπ) := by
  intro e f hc ht
  simp only [subStar_tail] at ht
  have hh : e.1.1.2 = f.1.1.2 := by
    rw [← colourOf_spec hπ e, ← colourOf_spec hπ f, hc, ht]
  exact Subtype.ext (Subtype.ext (Prod.ext ht hh))

/-- Distinct arcs have distinct successors. -/
theorem succArc_injective : Function.Injective (succArc hπ) := by
  intro e f h
  have h1 : e.1.1.2 = f.1.1.2 := congrArg (fun x : F => x.1.1.1) h
  have hc : colourOf hπ e = colourOf hπ f := by
    rw [← colourOf_succArc hπ e, ← colourOf_succArc hπ f, h]
  have ht : e.1.1.1 = f.1.1.1 := by
    apply (π (colourOf hπ e)).injective
    rw [colourOf_spec hπ e, hc, colourOf_spec hπ f, h1]
  exact Subtype.ext (Subtype.ext (Prod.ext ht h1))

/-- The transition system determined by the tuple: each arc is followed by its successor of the
same colour. -/
noncomputable def succPerm : Perm F :=
  Equiv.ofBijective (succArc hπ) (Finite.injective_iff_bijective.1 (succArc_injective hπ))

/-- `succPerm` is a transition system. -/
theorem succPerm_mem : succPerm hπ ∈ (subStar n F).transitionSystems := by
  rw [Multidigraph.mem_transitionSystems]
  intro e
  rfl

/-- The colouring by `colourOf` is constant along `succPerm`. -/
theorem colourOf_succPerm (e : F) : colourOf hπ (succPerm hπ e) = colourOf hπ e :=
  colourOf_succArc hπ e

/-- The tuple is recovered from its colouring and transition system. -/
theorem toTuple_colourOf :
    toTuple (colourOf_isProper hπ) (colourOf_succPerm hπ) = π := by
  funext c
  refine Equiv.ext fun u => ?_
  by_cases hex : ∃ e : F, colourOf hπ e = c ∧ e.1.1.1 = u
  · obtain ⟨e, rfl, rfl⟩ := hex
    rw [toTuple_colour_tail, colourOf_spec]
    rfl
  · rw [toTuple_of_not _ _ fun e he => hex ⟨e, he⟩]
    by_contra hne
    have hmem := hπ.mem (Ne.symm hne)
    refine hex ⟨⟨_, hmem⟩, ?_, rfl⟩
    exact hπ.unique hmem (colourOf_spec hπ ⟨_, hmem⟩) rfl

end FromTuple

/-! ### The combinatorial identity -/

/-- The tuples of `a` permutations of the vertices partitioning the arc set `F`. -/
def arcPartitions (F : Finset (StarArc n)) (a : ℕ) : Finset (Fin a → Perm (Fin n)) :=
  univ.filter (IsArcPartition F)

/-- **Combinatorial core of Lemma 2.2.** The signed count of the `a`-tuples of permutations
partitioning the arc set `F` of `K_n^*` is `(-1)^|F| j(F; -a)`.

Writing `(-a)^c(T) = (-1)^|F| sgn(T) a^c(T)` and `a^c(T)` as the number of colourings of the closed
trails of `T` with `a` colours, `(-1)^|F| j(F; -a)` is the sum of `sgn(T)` over the pairs (arc
colouring `κ`, transition system `T` constant on colours). For an improper `κ` (two arcs of the same
colour with the same tail) these cancel (`Multidigraph.sum_sign_eq_zero_of_not_proper`); the pairs
with proper `κ` correspond bijectively to the partitioning tuples, with `sgn(T) = ∏ sgn(π_c)`. -/
theorem sum_arcPartitions (F : Finset (StarArc n)) (a : ℕ) :
    ∑ π ∈ arcPartitions F a, ∏ c, (Perm.sign (π c) : ℤ) =
      (-1) ^ #F * (subStar n F).circuitPoly.eval (-(a : ℤ)) := by
  classical
  set G := subStar n F
  -- Step 1: `(-1)^|F| j(F; -a) = ∑_T sgn(T) a^c(T)`.
  have h1 : (-1) ^ #F * G.circuitPoly.eval (-(a : ℤ)) =
      ∑ T ∈ G.transitionSystems, (Perm.sign T : ℤ) * (a : ℤ) ^ numCycles T := by
    rw [Multidigraph.circuitPoly, eval_finsetSum, mul_sum]
    refine sum_congr rfl fun T _ => ?_
    rw [eval_pow, eval_X, sign_eq_neg_one_pow_numCycles, Fintype.card_coe, neg_pow, pow_add]
    ring_nf
  -- Step 2: expand `a^c(T)` as a sum over colourings and exchange the sums.
  have h2 : ∑ T ∈ G.transitionSystems, (Perm.sign T : ℤ) * (a : ℤ) ^ numCycles T =
      ∑ κ : F → Fin a, ∑ T ∈ G.transitionSystems.filter (fun T => ∀ e, κ (T e) = κ e),
        (Perm.sign T : ℤ) := by
    have : ∀ T : Perm F, (a : ℤ) ^ numCycles T =
        #(univ.filter fun κ : F → Fin a => ∀ e, κ (T e) = κ e) := fun T => by
      rw [card_filter_invariant, Fintype.card_fin, Nat.cast_pow]
    simp_rw [this, mul_comm (Perm.sign _ : ℤ), ← nsmul_eq_mul, ← sum_const]
    refine sum_comm' fun T κ => ?_
    simp only [mem_filter, mem_univ, true_and]
    tauto
  -- Step 3: only proper colourings contribute.
  have h3 : ∑ κ : F → Fin a, ∑ T ∈ G.transitionSystems.filter (fun T => ∀ e, κ (T e) = κ e),
        (Perm.sign T : ℤ) =
      ∑ x ∈ (univ.filter (G.IsProperColouring (C := Fin a))).sigma
        (fun κ => G.transitionSystems.filter (fun T => ∀ e, κ (T e) = κ e)),
        (Perm.sign x.2 : ℤ) := by
    rw [sum_sigma, sum_filter_of_ne]
    intro κ _ hne
    by_contra hκ
    exact hne (G.sum_sign_eq_zero_of_not_proper κ hκ)
  rw [h1, h2, h3]
  -- Step 4: the bijection with the partitioning tuples.
  symm
  refine sum_bij (fun x hx => toTuple (mem_filter.1 (mem_sigma.1 hx).1).2
      (mem_filter.1 (mem_sigma.1 hx).2).2) (fun x hx => ?_) (fun x hx y hy hxy => ?_)
      (fun π hπ => ?_) (fun x hx => ?_)
  · exact mem_filter.2 ⟨mem_univ _, isArcPartition_toTuple _ _ (mem_filter.1 (mem_sigma.1 hx).2).1⟩
  · obtain ⟨κ, T⟩ := x
    obtain ⟨κ', T'⟩ := y
    simp only [mem_sigma, mem_filter, mem_univ, true_and] at hx hy
    have hP := isArcPartition_toTuple hx.1 hx.2.2 hx.2.1
    have hT := (Multidigraph.mem_transitionSystems _).1 hx.2.1
    have hT' := (Multidigraph.mem_transitionSystems _).1 hy.2.1
    have hκκ : κ = κ' := by
      funext e
      refine hP.unique e.2 ((toTuple_colour_tail hx.1 hx.2.2 e).trans (hT e)) ?_
      have h' := (toTuple_colour_tail hy.1 hy.2.2 e).trans (hT' e)
      have hxy' := congrArg (fun π : Fin a → Perm (Fin n) => π (κ' e) e.1.1.1) hxy
      simp only at hxy'
      exact hxy'.trans h'
    subst hκκ
    have hTT : T = T' := by
      ext1 e
      refine hx.1 _ _ ((hx.2.2 e).trans (hy.2.2 e).symm) ?_
      exact (hT e).trans (hT' e).symm
    subst hTT
    rfl
  · have hπ' : IsArcPartition F π := (mem_filter.1 hπ).2
    refine ⟨⟨colourOf hπ', succPerm hπ'⟩, ?_, toTuple_colourOf hπ'⟩
    simp only [mem_sigma, mem_filter, mem_univ, true_and]
    exact ⟨colourOf_isProper hπ', succPerm_mem hπ', colourOf_succPerm hπ'⟩
  · exact (prod_sign_toTuple _ _).symm

/-! ### The determinant `det(I - X)` (equation (2.2)) and its powers -/

/-- The matrix `X` of the arc variables of `K_n^*`: `X_uu = 0` and `X_uv = x_(u,v)` for `u ≠ v`. -/
noncomputable def arcMatrix (n : ℕ) : Matrix (Fin n) (Fin n) (MvPolynomial (StarArc n) ℤ) :=
  Matrix.of fun u v => if h : u = v then 0 else MvPolynomial.X ⟨(u, v), h⟩

/-- The exponent vector of the squarefree monomial `x^F = ∏_{e ∈ F} x_e`. -/
noncomputable def arcExponent (F : Finset (StarArc n)) : StarArc n →₀ ℕ :=
  ∑ e ∈ F, Finsupp.single e 1

/-- `x^F` is the monomial with exponent vector `arcExponent F`. -/
theorem monomial_arcExponent (F : Finset (StarArc n)) :
    MvPolynomial.monomial (arcExponent F) (1 : ℤ) = ∏ e ∈ F, MvPolynomial.X e := by
  rw [arcExponent, MvPolynomial.monomial_sum_one]
  rfl

/-- The exponent of `x_e` in `x^F`. -/
theorem arcExponent_apply (F : Finset (StarArc n)) (e : StarArc n) :
    arcExponent F e = if e ∈ F then 1 else 0 := by
  classical
  simp [arcExponent, Finsupp.finsetSum_apply, Finsupp.single_apply]

/-- The arc set `{(u, σ u) : σ u ≠ u}` of a permutation, i.e. of the partial derangement given by its
non-trivial cycles. -/
def derangementArcs (σ : Perm (Fin n)) : Finset (StarArc n) :=
  univ.filter fun e => σ e.1.1 = e.1.2

/-- Membership in the arc set of a permutation. -/
@[simp]
theorem mem_derangementArcs {σ : Perm (Fin n)} {e : StarArc n} : e ∈ derangementArcs σ ↔ σ e.1.1 = e.1.2 := by
  simp [derangementArcs]

/-- The term of a permutation `σ` in the expansion of `det(I - X)`. -/
theorem prod_one_sub_arcMatrix (σ : Perm (Fin n)) :
    ∏ i, (1 - arcMatrix n) i (σ i) =
      MvPolynomial.monomial (arcExponent (derangementArcs σ)) ((-1 : ℤ) ^ #(derangementArcs σ)) := by
  classical
  have hf : ∀ i, (1 - arcMatrix n) i (σ i) =
      if h : i = σ i then 1 else -MvPolynomial.X ⟨(i, σ i), h⟩ := fun i => by
    generalize σ i = j
    by_cases h : i = j
    · subst h
      simp [arcMatrix]
    · simp [arcMatrix, h, Matrix.one_apply_ne h]
  simp_rw [hf]
  rw [← prod_filter_of_ne (p := fun i => σ i ≠ i) (fun i _ hi h => hi (dite_eq_left_of_eq_true (eq_true h.symm)))]
  have : ∏ i ∈ univ.filter (fun i => σ i ≠ i),
      (if h : i = σ i then (1 : MvPolynomial (StarArc n) ℤ) else -MvPolynomial.X ⟨(i, σ i), h⟩) =
      ∏ e ∈ derangementArcs σ, -MvPolynomial.X e := by
    symm
    refine prod_bij (fun e _ => e.1.1) (fun e he => ?_) (fun e he f hf h => ?_)
      (fun i hi => ?_) (fun e he => ?_)
    · rw [mem_derangementArcs] at he
      rw [mem_filter, he]
      exact ⟨mem_univ _, Ne.symm e.2⟩
    · rw [mem_derangementArcs] at he hf
      exact Subtype.ext (Prod.ext h (by rw [← he, ← hf, h]))
    · simp only [mem_filter, mem_univ, true_and] at hi
      exact ⟨⟨(i, σ i), Ne.symm hi⟩, mem_derangementArcs.2 rfl, rfl⟩
    · obtain ⟨⟨u, v⟩, huv⟩ := e
      rw [mem_derangementArcs] at he
      simp only at he huv ⊢
      subst he
      split_ifs with h
      · exact absurd h huv
      · rfl
  rw [this, prod_neg, arcExponent, MvPolynomial.monomial_sum_index]
  congr 1
  simp

/-- Equation (2.2): `det(I - X) = ∑_σ sgn(σ) (-1)^|σ| x^σ`, the sum over all permutations `σ` of the
vertices, where `x^σ` is the product of the variables of the arcs `(u, σ u)`, `σ u ≠ u`. Since
`sgn(σ) (-1)^|σ| = (-1)^c(σ)` for the number `c(σ)` of non-trivial cycles, this is the sum of
`(-1)^c(σ) x^σ` over the partial derangements. -/
theorem det_one_sub_arcMatrix :
    (1 - arcMatrix n).det = ∑ σ : Perm (Fin n),
      MvPolynomial.monomial (arcExponent (derangementArcs σ))
        ((Perm.sign σ : ℤ) * (-1) ^ #(derangementArcs σ)) := by
  rw [← Matrix.det_transpose, Matrix.det_apply]
  refine sum_congr rfl fun σ _ => ?_
  simp only [Matrix.transpose_apply]
  rw [prod_one_sub_arcMatrix, Units.smul_def, MvPolynomial.smul_monomial, smul_eq_mul]

/-- The expansion of `det(I - X)^a` over `a`-tuples of permutations. -/
theorem det_pow (a : ℕ) :
    (1 - arcMatrix n).det ^ a = ∑ π : Fin a → Perm (Fin n),
      MvPolynomial.monomial (∑ c, arcExponent (derangementArcs (π c)))
        (∏ c, (Perm.sign (π c) : ℤ) * (-1) ^ #(derangementArcs (π c))) := by
  classical
  rw [det_one_sub_arcMatrix, ← Fin.prod_const, Fintype.prod_sum]
  refine sum_congr rfl fun π _ => ?_
  rw [MvPolynomial.monomial_sum_prod]

/-- A tuple partitions `F` iff the product of its monomials is `x^F`. -/
theorem sum_arcExponent_eq_iff (F : Finset (StarArc n)) (π : Fin a → Perm (Fin n)) :
    ∑ c, arcExponent (derangementArcs (π c)) = arcExponent F ↔ IsArcPartition F π := by
  classical
  rw [Finsupp.ext_iff]
  refine forall_congr' fun e => ?_
  rw [Finsupp.finsetSum_apply, arcExponent_apply]
  simp_rw [arcExponent_apply, mem_derangementArcs]
  rw [sum_boole]
  simp only [Nat.cast_id]

/-- For a partitioning tuple the arc sets have `|F|` elements in total. -/
theorem sum_card_derangementArcs {F : Finset (StarArc n)} {π : Fin a → Perm (Fin n)}
    (hπ : IsArcPartition F π) : ∑ c, #(derangementArcs (π c)) = #F := by
  classical
  calc ∑ c, #(derangementArcs (π c))
      = ∑ c, ∑ e : StarArc n, if π c e.1.1 = e.1.2 then 1 else 0 := by simp_rw [derangementArcs, card_filter]
    _ = ∑ e : StarArc n, ∑ c, if π c e.1.1 = e.1.2 then 1 else 0 := sum_comm
    _ = ∑ e : StarArc n, if e ∈ F then 1 else 0 := by
        refine sum_congr rfl fun e _ => ?_
        rw [← card_filter]
        exact hπ e
    _ = #F := by simp

/-- The coefficient of `x^F` in `det(I - X)^a` is the signed count of the `a`-tuples of partial
derangements partitioning `F`, each counted with `∏_c sgn(π_c) (-1)^|π_c|`. -/
theorem coeff_det_pow_eq_sum (F : Finset (StarArc n)) (a : ℕ) :
    ((1 - arcMatrix n).det ^ a).coeff (arcExponent F) =
      (-1) ^ #F * ∑ π ∈ arcPartitions F a, ∏ c, (Perm.sign (π c) : ℤ) := by
  classical
  rw [det_pow, MvPolynomial.coeff_sum, mul_sum]
  simp_rw [MvPolynomial.coeff_monomial]
  rw [← sum_filter]
  refine sum_congr ?_ fun π hπ => ?_
  · ext π
    simp [arcPartitions, sum_arcExponent_eq_iff]
  · rw [arcPartitions, mem_filter] at hπ
    rw [prod_mul_distrib, prod_pow_eq_pow_sum, sum_card_derangementArcs hπ.2, mul_comm]

/-- **Lemma 2.2** (coefficient form, for every arc set `F` of `K_n^*`). For every integer `a ≥ 0` the
coefficient of `x^F = ∏_{e ∈ F} x_e` in `det(I - X)^a` is `j(F; -a)`, the circuit partition
polynomial of the subdigraph with arc set `F` at `-a`. -/
theorem coeff_det_pow (F : Finset (StarArc n)) (a : ℕ) :
    ((1 - arcMatrix n).det ^ a).coeff (arcExponent F) =
      (subStar n F).circuitPoly.eval (-(a : ℤ)) := by
  rw [coeff_det_pow_eq_sum, sum_arcPartitions, ← mul_assoc, ← pow_add, ← two_mul, pow_mul,
    neg_one_sq, one_pow, one_mul]

/-- The subdigraph of `K_n^*` with all arcs is `K_n^*`. -/
theorem circuitPoly_subStar_univ (n : ℕ) :
    (subStar n univ).circuitPoly = circuitPolyStar n :=
  (Multidigraph.circuitPoly_congr (G := subStar n univ) (G' := completeStar n) (f := id)
    Function.injective_id (Equiv.subtypeUnivEquiv mem_univ) (fun _ => rfl) (fun _ => rfl)).symm

/-- **Lemma 2.2.** For every integer `a ≥ 0` the coefficient of the product `x^E` of all arc
variables of `K_n^*` in `det(I - X)^a` is `j_n(-a)`. -/
theorem coeff_det_pow_univ (n a : ℕ) :
    ((1 - arcMatrix n).det ^ a).coeff (arcExponent (univ : Finset (StarArc n))) =
      (circuitPolyStar n).eval (-(a : ℤ)) := by
  rw [coeff_det_pow, circuitPoly_subStar_univ]

/-! ### Partitions of all arcs of `K_n^*` -/

section Complete

variable {π : Fin a → Perm (Fin n)} (hπ : IsArcPartition (univ : Finset (StarArc n)) π)

/-- The index `c` of the permutation covering the arc `(u, v)`. -/
noncomputable def outColour (u : Fin n) (v : {v // v ≠ u}) : Fin a :=
  (hπ.exists (e := ⟨(u, v.1), Ne.symm v.2⟩) (mem_univ _)).choose

/-- The defining property of `outColour`. -/
theorem outColour_spec (u : Fin n) (v : {v // v ≠ u}) : π (outColour hπ u v) u = v.1 :=
  (hπ.exists (e := ⟨(u, v.1), Ne.symm v.2⟩) (mem_univ _)).choose_spec

/-- Distinct arcs leaving `u` are covered by distinct permutations. -/
theorem outColour_injective (u : Fin n) : Function.Injective (outColour hπ u) := fun v w h =>
  Subtype.ext ((outColour_spec hπ u v).symm.trans (h ▸ outColour_spec hπ u w))

/-- There are `n - 1` vertices different from `u`. -/
theorem card_subtype_ne_eq (u : Fin n) : Fintype.card {v // v ≠ u} = n - 1 := by
  rw [Fintype.card_subtype_compl, Fintype.card_fin, Fintype.card_unique]

include hπ in
/-- The `n - 1` arcs leaving a vertex need `n - 1` distinct permutations. -/
theorem sub_one_le_of_isArcPartition_univ (u : Fin n) : n - 1 ≤ a := by
  have := Fintype.card_le_of_injective _ (outColour_injective hπ u)
  rwa [card_subtype_ne_eq, Fintype.card_fin] at this

include hπ in
/-- For `a = n - 1` every `π_c` is a derangement. -/
theorem apply_ne_of_isArcPartition_univ (ha : a = n - 1) (c : Fin a) (u : Fin n) : π c u ≠ u := by
  have hbij := (Fintype.bijective_iff_injective_and_card (outColour hπ u)).2
    ⟨outColour_injective hπ u, by rw [card_subtype_ne_eq, Fintype.card_fin, ha]⟩
  obtain ⟨v, hv⟩ := hbij.2 c
  rw [← hv, outColour_spec]
  exact v.2

end Complete

/-! ### Lemma 2.3: forced roots, the ladder polynomial `g_n` and `j_n(1 - n)` -/

/-- **Lemma 2.3** (forced roots). `j_n(-a) = 0` for `0 ≤ a ≤ n - 2`: a partition of the arcs of `K_n^*`
into `a` partial derangements needs `a ≥ n - 1`, since the `n - 1` arcs leaving a vertex lie in
distinct partial derangements. -/
theorem circuitPolyStar_eval_neg_eq_zero {a : ℕ} (ha : a + 2 ≤ n) :
    (circuitPolyStar n).eval (-(a : ℤ)) = 0 := by
  have h := sum_arcPartitions (univ : Finset (StarArc n)) a
  have hempty : arcPartitions (univ : Finset (StarArc n)) a = ∅ := by
    rw [eq_empty_iff_forall_notMem]
    intro π hπ
    have := sub_one_le_of_isArcPartition_univ (mem_filter.1 hπ).2 ⟨0, by omega⟩
    omega
  rw [hempty, sum_empty, circuitPoly_subStar_univ] at h
  exact (mul_eq_zero.1 h.symm).resolve_left (pow_ne_zero _ (by norm_num))

/-- If `p(-i) = 0` for `0 ≤ i < k`, then `t (t + 1) ... (t + k - 1)` divides `p` in `ℤ[t]`. -/
theorem ascPochhammer_dvd_of_eval_neg {p : ℤ[X]} {k : ℕ}
    (h : ∀ i < k, p.eval (-(i : ℤ)) = 0) : ascPochhammer ℤ k ∣ p := by
  induction k generalizing p with
  | zero => simp
  | succ k ih =>
    obtain ⟨q, rfl⟩ := ih fun i hi => h i (by omega)
    rw [ascPochhammer_succ_right]
    refine mul_dvd_mul_left _ ?_
    have hk := h k (by omega)
    rw [eval_mul] at hk
    have hne : (ascPochhammer ℤ k).eval (-(k : ℤ)) ≠ 0 := by
      rw [Ne, ascPochhammer_eval_eq_zero_iff]
      rintro ⟨i, hi, hik⟩
      rw [neg_neg] at hik
      exact absurd (Nat.cast_injective hik) (by omega)
    have hq : q.IsRoot (-(k : ℤ)) := (mul_eq_zero.1 hk).resolve_left hne
    have : (X + (k : ℤ[X])) = X - C (-(k : ℤ)) := by simp
    rw [this]
    exact dvd_iff_isRoot.2 hq

/-- `t (t + 1) ... (t + n - 2)` divides `j_n` in `ℤ[t]`. -/
theorem ascPochhammer_dvd_circuitPolyStar (n : ℕ) :
    ascPochhammer ℤ (n - 1) ∣ circuitPolyStar n :=
  ascPochhammer_dvd_of_eval_neg fun i hi => circuitPolyStar_eval_neg_eq_zero (by omega)

/-- The ladder polynomial `g_n = j_n / (t (t + 1) ... (t + n - 2))`. -/
noncomputable def ladderPoly (n : ℕ) : ℤ[X] :=
  circuitPolyStar n /ₘ ascPochhammer ℤ (n - 1)

/-- **Lemma 2.3.** `j_n(t) = t (t + 1) ... (t + n - 2) g_n(t)`. -/
theorem circuitPolyStar_eq_mul_ladderPoly (n : ℕ) :
    circuitPolyStar n = ascPochhammer ℤ (n - 1) * ladderPoly n := by
  have h := modByMonic_add_div (circuitPolyStar n) (ascPochhammer ℤ (n - 1))
  rw [(modByMonic_eq_zero_iff_dvd (monic_ascPochhammer ℤ (n - 1))).2
    (ascPochhammer_dvd_circuitPolyStar n), zero_add] at h
  exact h.symm

/-- `j_n ≠ 0`, since `j_n(1) = ((n - 1)!)^n`. -/
theorem circuitPolyStar_ne_zero (n : ℕ) : circuitPolyStar n ≠ 0 := by
  intro h
  have := circuitPolyStar_eval_one n
  rw [h, eval_zero] at this
  exact (pow_ne_zero n (Nat.cast_ne_zero.2 (Nat.factorial_ne_zero (n - 1)))) this.symm

/-- **Lemma 2.3.** `deg g_n = binom(n - 1, 2)`. -/
theorem natDegree_ladderPoly (n : ℕ) : (ladderPoly n).natDegree = (n - 1).choose 2 := by
  have hg : ladderPoly n ≠ 0 := by
    intro h
    apply circuitPolyStar_ne_zero n
    rw [circuitPolyStar_eq_mul_ladderPoly, h, mul_zero]
  have h := congrArg natDegree (circuitPolyStar_eq_mul_ladderPoly n)
  rw [(monic_ascPochhammer ℤ (n - 1)).natDegree_mul' hg, ascPochhammer_natDegree,
    natDegree_circuitPolyStar] at h
  rcases n with _ | m
  · simpa using h.symm
  · have h1 := Nat.triangle_succ m
    rw [Nat.add_sub_cancel] at h1
    rw [Nat.add_sub_cancel, Nat.choose_two_right]
    rw [Nat.add_sub_cancel] at h
    omega

/-- `(1 - n) (2 - n) ... (-1) = (-1)^(n - 1) (n - 1)!`. -/
theorem ascPochhammer_eval_neg_self (k : ℕ) :
    (ascPochhammer ℤ k).eval (-(k : ℤ)) = (-1) ^ k * k ! := by
  rw [ascPochhammer_eval_neg_eq_descPochhammer, descPochhammer_eval_eq_descFactorial,
    Nat.descFactorial_self]

/-! ### Latin squares with constant diagonal and partitions into `n - 1` derangements -/

section Latin

open LatinSquare DeterminantFormula

variable {m : ℕ}

/-- The permutations `σ_1, ..., σ_m` (row ↦ column of the symbol) of the non-zero symbols of a Latin
square of order `m + 1`. -/
noncomputable def symbolTuple {L : Fin (m + 1) → Fin (m + 1) → Fin (m + 1)} (hL : IsLatin L) :
    Fin m → Perm (Fin (m + 1)) :=
  fun c => symbolRowPerm hL c.succ

/-- For a Latin square with the symbol `0` on the diagonal, the permutations of the other symbols
partition the arcs of `K_n^*`. -/
theorem isArcPartition_symbolTuple {L : Fin (m + 1) → Fin (m + 1) → Fin (m + 1)} (hL : IsLatin L)
    (hd : ∀ i, L i i = 0) : IsArcPartition (univ : Finset (StarArc (m + 1))) (symbolTuple hL) := by
  intro e
  rw [ite_eq_left_of_eq_true _ _ (eq_true (mem_univ e))]
  have hne : L e.1.1 e.1.2 ≠ 0 := fun h => e.2 (hL.row_inj e.1.1 (h.trans (hd e.1.1).symm)).symm
  obtain ⟨c₀, hc₀⟩ := Fin.exists_succ_eq.2 hne
  rw [card_eq_one]
  refine ⟨c₀, ?_⟩
  ext c
  rw [mem_filter, mem_singleton]
  simp only [mem_univ, true_and, symbolTuple]
  rw [ldf_symbolRowPerm_eq_iff, ← hc₀, Fin.succ_inj, eq_comm]

variable {π : Fin m → Perm (Fin (m + 1))} (hπ : IsArcPartition (univ : Finset (StarArc (m + 1))) π)

/-- The square with `0` on the diagonal and the symbol `c + 1` in the cells `(u, π_c u)`. -/
noncomputable def tupleSquare : Fin (m + 1) → Fin (m + 1) → Fin (m + 1) :=
  fun u v => if h : v = u then 0 else (outColour hπ u ⟨v, h⟩).succ

/-- The diagonal of `tupleSquare` is `0`. -/
theorem tupleSquare_self (u : Fin (m + 1)) : tupleSquare hπ u u = 0 := by
  simp [tupleSquare]

/-- `0` occurs in `tupleSquare` only on the diagonal. -/
theorem tupleSquare_eq_zero_iff (u v : Fin (m + 1)) : tupleSquare hπ u v = 0 ↔ v = u := by
  unfold tupleSquare
  split_ifs with h
  · simp [h]
  · simp [h, Fin.succ_ne_zero]

/-- The symbol `c + 1` sits in the cells `(u, π_c u)`. -/
theorem tupleSquare_eq_succ_iff (u v : Fin (m + 1)) (c : Fin m) :
    tupleSquare hπ u v = c.succ ↔ π c u = v := by
  unfold tupleSquare
  constructor
  · intro h
    split_ifs at h with hvu
    · exact absurd h.symm (Fin.succ_ne_zero c)
    · rw [← Fin.succ_inj.1 h]
      exact outColour_spec hπ u ⟨v, hvu⟩
  · intro h
    have hvu : v ≠ u := h ▸ apply_ne_of_isArcPartition_univ hπ (by simp) c u
    rw [dite_eq_right hvu, Fin.succ_inj]
    exact hπ.unique (e := ⟨(u, v), Ne.symm hvu⟩) (mem_univ _) (outColour_spec hπ u ⟨v, hvu⟩) h

/-- Off the diagonal, `tupleSquare` has a non-zero symbol. -/
theorem tupleSquare_exists (u v : Fin (m + 1)) (h : v ≠ u) :
    ∃ c, tupleSquare hπ u v = Fin.succ c := by
  unfold tupleSquare
  exact ⟨_, dite_eq_right h⟩

/-- `tupleSquare` is a Latin square. -/
theorem isLatin_tupleSquare : IsLatin (tupleSquare hπ) where
  row_inj u v w h := by
    by_cases hv : v = u
    · subst hv
      rw [tupleSquare_self, eq_comm, tupleSquare_eq_zero_iff] at h
      exact h.symm
    · obtain ⟨c, hc⟩ := tupleSquare_exists hπ u v hv
      rw [hc, eq_comm, tupleSquare_eq_succ_iff] at h
      rw [tupleSquare_eq_succ_iff] at hc
      exact hc.symm.trans h
  col_inj v u w h := by
    simp only at h
    by_cases hu : v = u
    · subst hu
      rw [tupleSquare_self, eq_comm, tupleSquare_eq_zero_iff] at h
      exact h
    · obtain ⟨c, hc⟩ := tupleSquare_exists hπ u v hu
      rw [hc, eq_comm, tupleSquare_eq_succ_iff] at h
      rw [tupleSquare_eq_succ_iff] at hc
      exact (π c).injective (hc.trans h.symm)

/-- The symbol permutations of `tupleSquare` are the `π_c`. -/
theorem symbolTuple_tupleSquare : symbolTuple (isLatin_tupleSquare hπ) = π := by
  funext c
  refine Equiv.ext fun u => ?_
  rw [symbolTuple, ldf_symbolRowPerm_eq_iff, tupleSquare_eq_succ_iff]

/-- The signed count of the Latin squares with `0` on the diagonal is the signed count of the
partitions of the arcs of `K_n^*` into `n - 1` derangements. -/
theorem diagSignedCount_eq_sum_arcPartitions (m : ℕ) :
    diagSignedCount (m + 1) =
      ∑ π ∈ arcPartitions (univ : Finset (StarArc (m + 1))) m, ∏ c, (Perm.sign (π c) : ℤ) := by
  classical
  rw [diagSignedCount]
  refine sum_bij (fun L _ => symbolTuple L.2.1) (fun L _ => ?_) (fun L₁ _ L₂ _ h => ?_)
    (fun π hπ => ?_) (fun L _ => ?_)
  · exact mem_filter.2 ⟨mem_univ _, isArcPartition_symbolTuple L.2.1 L.2.2⟩
  · apply Subtype.ext
    funext u v
    by_cases hv : u = v
    · subst hv
      rw [L₁.2.2, L₂.2.2]
    · have hne : L₁.1 u v ≠ 0 := fun h => hv (L₁.2.1.row_inj _ (h.trans (L₁.2.2 u).symm)).symm
      obtain ⟨c, hc⟩ := Fin.exists_succ_eq.2 hne
      have h1 : symbolRowPerm L₁.2.1 c.succ u = v := (ldf_symbolRowPerm_eq_iff _ _ _ _).2 hc.symm
      have h2 : symbolRowPerm L₂.2.1 c.succ u = v := by
        have := congrArg (fun π : Fin m → Perm (Fin (m + 1)) => π c u) h
        exact this.symm.trans h1
      rw [← hc, ← (ldf_symbolRowPerm_eq_iff _ _ _ _).1 h2]
  · have hπ' := (mem_filter.1 hπ).2
    exact ⟨⟨tupleSquare hπ', isLatin_tupleSquare hπ', tupleSquare_self hπ'⟩, mem_univ _,
      symbolTuple_tupleSquare hπ'⟩
  · rw [symbolSign, Fin.prod_univ_succ, (symbolRowPerm_zero_eq_one_iff L.2.1).2 L.2.2]
    simp [symbolTuple]

end Latin

/-- **Lemma 2.3.** `j_n(1 - n) = c_{n-1}(J - I)`, the signed count of the Latin squares with the
symbol `0` on the diagonal (equivalently, of the ordered decompositions of `J - I` into `n - 1`
permutation matrices). -/
theorem circuitPolyStar_eval_one_sub (n : ℕ) [NeZero n] :
    (circuitPolyStar n).eval (1 - n : ℤ) = diagSignedCount n := by
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, (Nat.succ_pred_eq_of_ne_zero (NeZero.ne n)).symm⟩
  rw [diagSignedCount_eq_sum_arcPartitions, sum_arcPartitions, circuitPoly_subStar_univ, card_univ,
    card_arcs_completeStar, Nat.add_sub_cancel, mul_comm (m + 1) m,
    (Nat.even_mul_succ_self m).neg_one_pow, one_mul]
  congr 1
  push_cast
  ring

/-- **Lemma 2.3.** `c_{n-1}(J - I) = (-1)^(n - 1) (n - 1)! g_n(1 - n)`. -/
theorem diagSignedCount_eq_ladderPoly (n : ℕ) [NeZero n] :
    diagSignedCount n = (-1) ^ (n - 1) * (n - 1)! * (ladderPoly n).eval (1 - n : ℤ) := by
  rw [← circuitPolyStar_eval_one_sub, circuitPolyStar_eq_mul_ladderPoly, eval_mul]
  have h : (1 - n : ℤ) = -((n - 1 : ℕ) : ℤ) := by
    have := NeZero.pos n
    rw [Nat.cast_sub (by omega), Nat.cast_one]
    ring
  rw [h, ascPochhammer_eval_neg_self]

/-- **Lemma 2.4 (2).** `U_n = (-1)^(n - 1) g_n(1 - n)`. -/
theorem unipotentSignedCount_eq_ladderPoly (n : ℕ) [NeZero n] :
    unipotentSignedCount n = (-1) ^ (n - 1) * (ladderPoly n).eval (1 - n : ℤ) := by
  have h := diagSignedCount_eq_ladderPoly n
  rw [diagSignedCount_eq] at h
  have hf : ((n - 1)! : ℤ) ≠ 0 := Nat.cast_ne_zero.2 (Nat.factorial_ne_zero _)
  apply mul_left_cancel₀ hf
  rw [h]
  ring

/-- **Lemma 2.4 (3)** with Lemma 2.3. For even `n ≥ 2`,
`D_n = n! (n - 1)! (-1)^(n - 1) g_n(1 - n)`. -/
theorem signedLatinCount_eq_ladderPoly (n : ℕ) [NeZero n] (hn : Even n) :
    DeterminantFormula.signedLatinCount n =
      n ! * (n - 1)! * (-1) ^ (n - 1) * (ladderPoly n).eval (1 - n : ℤ) := by
  rw [signedLatinCount_eq_unipotent n hn, unipotentSignedCount_eq_ladderPoly]
  ring

/-! ### Splitting tuples: a convolution identity and the derivative of `j_n` (for Lemma 5.1) -/

/-- The number of permutations of a tuple covering an arc. -/
def arcCount (π : Fin a → Perm (Fin n)) (e : StarArc n) : ℕ :=
  #(univ.filter fun c => π c e.1.1 = e.1.2)

/-- The covering count of a concatenated tuple is the sum of the counts. -/
theorem arcCount_append {b : ℕ} (π₁ : Fin a → Perm (Fin n)) (π₂ : Fin b → Perm (Fin n))
    (e : StarArc n) : arcCount (Fin.append π₁ π₂) e = arcCount π₁ e + arcCount π₂ e := by
  simp only [arcCount, card_filter]
  rw [Fin.sum_univ_add]
  simp only [Fin.append_left, Fin.append_right]

/-- An `(a + b)`-tuple partitions `E₀` iff its first `a` permutations partition some `F ⊆ E₀` and its
last `b` permutations partition `E₀ \ F`. -/
theorem sum_arcPartitions_add (E₀ : Finset (StarArc n)) (a b : ℕ) :
    ∑ π ∈ arcPartitions E₀ (a + b), ∏ c, (Perm.sign (π c) : ℤ) =
      ∑ F ∈ E₀.powerset, (∑ π ∈ arcPartitions F a, ∏ c, (Perm.sign (π c) : ℤ)) *
        ∑ π ∈ arcPartitions (E₀ \ F) b, ∏ c, (Perm.sign (π c) : ℤ) := by
  classical
  simp_rw [sum_mul_sum, ← sum_product', sum_sigma']
  symm
  refine sum_bij (fun x _ => Fin.append x.2.1 x.2.2) (fun x hx => ?_) (fun x hx y hy h => ?_)
    (fun π hπ => ?_) (fun x _ => ?_)
  · obtain ⟨F, π₁, π₂⟩ := x
    simp only [mem_sigma, mem_powerset, mem_product, arcPartitions, mem_filter, mem_univ,
      true_and] at hx ⊢
    intro e
    have h := arcCount_append π₁ π₂ e
    simp only [arcCount] at h
    rw [h, hx.2.1 e, hx.2.2 e]
    by_cases he : e ∈ F
    · simp [he, hx.1 he]
    · by_cases he' : e ∈ E₀ <;> simp [he, he']
  · obtain ⟨F, π₁, π₂⟩ := x
    obtain ⟨F', π₁', π₂'⟩ := y
    simp only [mem_sigma, mem_powerset, mem_product, arcPartitions, mem_filter, mem_univ,
      true_and] at hx hy
    have h1 : π₁ = π₁' := funext fun i => by
      have := congrFun h (Fin.castAdd b i)
      simpa only [Fin.append_left] using this
    have h2 : π₂ = π₂' := funext fun i => by
      have := congrFun h (Fin.natAdd a i)
      simpa only [Fin.append_right] using this
    subst h1 h2
    have hF : F = F' := by
      ext e
      have h3 := hx.2.1 e
      have h4 := hy.2.1 e
      by_cases he : e ∈ F <;> by_cases he' : e ∈ F' <;> simp_all
    subst hF
    rfl
  · have hπ' : IsArcPartition E₀ π := (mem_filter.1 hπ).2
    set π₁ : Fin a → Perm (Fin n) := fun i => π (Fin.castAdd b i)
    set π₂ : Fin b → Perm (Fin n) := fun i => π (Fin.natAdd a i)
    have hsum : ∀ e, arcCount π₁ e + arcCount π₂ e = if e ∈ E₀ then 1 else 0 := fun e => by
      rw [← arcCount_append, Fin.append_castAdd_natAdd]
      exact hπ' e
    refine ⟨⟨E₀.filter fun e => arcCount π₁ e = 1, π₁, π₂⟩, ?_, Fin.append_castAdd_natAdd⟩
    simp only [mem_sigma, mem_powerset, mem_product, arcPartitions, mem_filter, mem_univ,
      true_and]
    refine ⟨filter_subset _ _, fun e => ?_, fun e => ?_⟩
    · have h := hsum e
      change arcCount π₁ e = _
      by_cases he : e ∈ E₀ <;> simp only [he, mem_filter, true_and, false_and, ite_true,
        ite_false] at h ⊢ <;> (try split_ifs) <;> omega
    · have h := hsum e
      change arcCount π₂ e = _
      by_cases he : e ∈ E₀ <;> simp only [he, mem_sdiff, mem_filter, true_and, false_and,
        ite_true, ite_false] at h ⊢ <;> (try split_ifs) <;> omega
  · rw [Fin.prod_univ_add]
    simp only [Fin.append_left, Fin.append_right]

/-- Convolution identity: `j(E₀; -(a + b)) = ∑_{F ⊆ E₀} j(F; -a) j(E₀ \ F; -b)` for integers
`a, b ≥ 0`. -/
theorem circuitPoly_eval_neg_add (E₀ : Finset (StarArc n)) (a b : ℕ) :
    (subStar n E₀).circuitPoly.eval (-((a + b : ℕ) : ℤ)) =
      ∑ F ∈ E₀.powerset, (subStar n F).circuitPoly.eval (-(a : ℤ)) *
        (subStar n (E₀ \ F)).circuitPoly.eval (-(b : ℤ)) := by
  have h := sum_arcPartitions_add E₀ a b
  simp_rw [sum_arcPartitions] at h
  have hsign : ((-1 : ℤ) ^ #E₀) * (-1) ^ #E₀ = 1 := by
    rw [← pow_add, ← two_mul, pow_mul, neg_one_sq, one_pow]
  calc (subStar n E₀).circuitPoly.eval (-((a + b : ℕ) : ℤ))
      = (-1) ^ #E₀ * ((-1) ^ #E₀ * (subStar n E₀).circuitPoly.eval (-((a + b : ℕ) : ℤ))) := by
        rw [← mul_assoc, hsign, one_mul]
    _ = _ := by
        rw [h, mul_sum]
        refine sum_congr rfl fun F hF => ?_
        rw [mem_powerset] at hF
        have hc : #E₀ = #F + #(E₀ \ F) := by
          have := card_le_card hF
          rw [card_sdiff_of_subset hF]
          omega
        rw [hc, pow_add]
        have h1 : ((-1 : ℤ) ^ #F) * (-1) ^ #F = 1 := by
          rw [← pow_add, ← two_mul, pow_mul, neg_one_sq, one_pow]
        have h2 : ((-1 : ℤ) ^ #(E₀ \ F)) * (-1) ^ #(E₀ \ F) = 1 := by
          rw [← pow_add, ← two_mul, pow_mul, neg_one_sq, one_pow]
        linear_combination (subStar n F).circuitPoly.eval (-(a : ℤ)) *
          (subStar n (E₀ \ F)).circuitPoly.eval (-(b : ℤ)) *
          ((-1) ^ #(E₀ \ F) * (-1) ^ #(E₀ \ F) * h1 + h2)

/-- Convolution identity as polynomials in `t`:
`j(E₀; t - a) = ∑_{F ⊆ E₀} j(F; -a) j(E₀ \ F; t)`. -/
theorem circuitPoly_comp_sub (E₀ : Finset (StarArc n)) (a : ℕ) :
    (subStar n E₀).circuitPoly.comp (X - C (a : ℤ)) =
      ∑ F ∈ E₀.powerset, C ((subStar n F).circuitPoly.eval (-(a : ℤ))) *
        (subStar n (E₀ \ F)).circuitPoly := by
  refine eq_of_infinite_eval_eq _ _ (Set.Infinite.mono ?_ (Set.infinite_range_of_injective
    (f := fun b : ℕ => -(b : ℤ)) fun b c h => by simpa using h))
  rintro _ ⟨b, rfl⟩
  simp only [Set.mem_ofPred_eq, eval_comp, eval_sub, eval_X, eval_C, eval_finsetSum, eval_mul]
  rw [show -(b : ℤ) - a = -((a + b : ℕ) : ℤ) by push_cast; ring, circuitPoly_eval_neg_add]

/-- The number `ec(H)` of Eulerian circuits of a subdigraph `H` of `K_n^*` (as cyclic arc
sequences), i.e. of its transition systems with a single closed trail. -/
noncomputable def eulerCircuitCount (H : Finset (StarArc n)) : ℕ :=
  #((subStar n H).transitionSystems.filter fun T => numCycles T = 1)

/-- The derivative of `j(H)` at `0` is `ec(H)`. -/
theorem derivative_circuitPoly_eval_zero (H : Finset (StarArc n)) :
    (derivative (subStar n H).circuitPoly).eval 0 = eulerCircuitCount H := by
  rw [← coeff_zero_eq_eval_zero, coeff_derivative, Multidigraph.coeff_circuitPoly]
  simp [eulerCircuitCount]

/-- `j(E₀)'(-a) = ∑_{F ⊆ E₀} j(F; -a) ec(E₀ \ F)`. -/
theorem derivative_circuitPoly_eval_neg (E₀ : Finset (StarArc n)) (a : ℕ) :
    (derivative (subStar n E₀).circuitPoly).eval (-(a : ℤ)) =
      ∑ F ∈ E₀.powerset, (subStar n F).circuitPoly.eval (-(a : ℤ)) * eulerCircuitCount (E₀ \ F) := by
  have h := congrArg (fun p => (derivative p).eval 0) (circuitPoly_comp_sub E₀ a)
  simp only [derivative_comp, derivative_sub, derivative_X, derivative_C, sub_zero, one_mul,
    eval_comp, eval_sub, eval_X, eval_C, zero_sub, derivative_sum, derivative_C_mul,
    eval_finsetSum, eval_mul] at h
  rw [h]
  simp_rw [derivative_circuitPoly_eval_zero]

/-- **Derivative form of Lemma 2.2** (used in Lemma 5.1). For every integer `k ≥ 0`,
`j_n'(-k) = ∑_F [x^F] det(I - X)^k · ec(K_n^* - F)`, the sum over all arc sets `F` of `K_n^*`. -/
theorem derivative_circuitPolyStar_eval_neg (n k : ℕ) :
    (derivative (circuitPolyStar n)).eval (-(k : ℤ)) =
      ∑ F : Finset (StarArc n), ((1 - arcMatrix n).det ^ k).coeff (arcExponent F) *
        eulerCircuitCount Fᶜ := by
  rw [← circuitPoly_subStar_univ, derivative_circuitPoly_eval_neg, powerset_univ]
  refine sum_congr rfl fun F _ => ?_
  rw [coeff_det_pow, compl_eq_univ_sdiff]

/-- **Derivative form of Lemma 2.2, expanded** (the form used in Lemma 5.1).
`j_n'(-k) = ∑_{(σ_1, ..., σ_k)} ∏_i (-1)^c(σ_i) · ec(K_n^* - F)`, the sum over the `k`-tuples of
pairwise arc-disjoint partial derangements with union `F`; here a partial derangement is the
permutation `π_c`, and `sgn(π_c) (-1)^|π_c| = (-1)^c(π_c)` with `|π_c|` its number of arcs. -/
theorem derivative_circuitPolyStar_eval_neg_eq_sum (n k : ℕ) :
    (derivative (circuitPolyStar n)).eval (-(k : ℤ)) =
      ∑ F : Finset (StarArc n), ∑ π ∈ arcPartitions F k,
        (∏ c, (Perm.sign (π c) : ℤ) * (-1) ^ #(derangementArcs (π c))) * eulerCircuitCount Fᶜ := by
  rw [derivative_circuitPolyStar_eval_neg]
  refine sum_congr rfl fun F _ => ?_
  rw [coeff_det_pow_eq_sum, mul_sum, sum_mul]
  refine sum_congr rfl fun π hπ => ?_
  rw [arcPartitions, mem_filter] at hπ
  rw [prod_mul_distrib, prod_pow_eq_pow_sum, sum_card_derangementArcs hπ.2]
  ring

end AlonTarsiOrders
