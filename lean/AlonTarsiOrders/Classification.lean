/-
Copyright (c) 2026 Nils Juenemann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Nils Juenemann
-/
import AlonTarsiOrders.ClassificationLetters

/-!
# Theorem 5.5: the closed form of the ladder value `g_n(-2)`

This file states Theorem 5.5 of the paper in combinatorial form, independent of the circuit partition polynomial:
for `n ≥ 4`,
`S_n = ∑_{(σ,τ) arc-disjoint} (-1)^{c(σ)+c(τ)} ∏_v λ(d_v) det(n I - L_{σ ∪ τ}) = n! [z^n] e^{n(n-1)z/(n-3)} H(z)`,
`AlonTarsiOrders.pairSum_eq_ladderS` (`pairSum n = ladderS n`). Lemma 5.1 (proved elsewhere) gives
`g_n(-2) = ((n-2)!)^n / (2 n^2 (n-4)!) · S_n`, and `AlonTarsiOrders.ladderTwo` carries this prefactor.

## Status

Complete: `pairSum_eq_ladderS` and `leibnizSum_eq_coeff` are proved without `sorry` (axioms `propext`,
`Classical.choice`, `Quot.sound`). The consequences (Theorem 5.5 as `TheoremFiveSix`, Theorem 1.1 and the order 26
without hypotheses) are in `AlonTarsiOrders.OrderTwentySix`. Files, in import order:
* `ClassificationExpansion`: `pairSum`, and `pairSum_eq_configSum`, the expansion of `S_n` through the forest
  expansion (Lemma 5.3) instead of the Leibniz formula (not used below, kept for reference).
* `ClassificationLeibniz`: `pairSum_eq_leibnizSum`, the Leibniz expansion (first step of the route used here).
* `ClassificationWeights`: `lambdaSumW_arcSet` (Lemma 5.4 with vertex weights, list form), `markFactor`, vanishing
  lemmas `lambdaSumW_eq_zero_of_out`, `lambdaSumW_eq_zero_of_in`.
* `ClassificationReduce`: `leibnizSum` (definition), `lambdaSumW_eq_zero_of_two_ends` (two path ends give `0`,
  sign-reversing involution), `leibnizSum_eq_reduced` (common arcs are `π|_D ∪ E_F`, `E_F` between fixed points of
  `π`).
* `ClassificationRestrict`: `lambdaSumW_permArcsOn`, Lemma 5.4 for restrictions `θ|_A` of a permutation (number of
  complete cycles `c`, number of starts `q`, vertex set `A ∪ θ(A)`), without lists.
* `ClassificationClosure` (generic): partial injections are exactly the restrictions `θ|_A` with at most one vertex
  of each cycle outside `A` (`exists_closure`, `closure_unique`), and the reindexing lemmas
  `sum_isPartialInj_eq_sum_closure`, `sum_isPartialInj_subset_eq_sum_closure`.
* `ClassificationStructure`: `leibnizSum_eq_closure`: `E_F = ρ|_{A'}` for a closure `(ρ, A')` on the fixed points of
  `π`; both layers are restrictions of `θ = π ρ`.
* `ClassificationLocal`: `leibnizSum_eq_local`, the explicit sum
  `S_n = ∑_{π, B_σ, D, ρ, A'} (-1)^{|D| + |A'|} sign π (-1)^{c_σ + q_σ + c_τ + q_τ} ∑_{μ_σ, μ_τ} ∏_v ψ_v`
  with marks `μ ∈ markSet W q` and local factors `ψ_v = leibPsi` (values: `leibPsi_fixed_free`, `..._mark`,
  `..._two_marks`, `..._fixed_both`, `leibPsi_moved_both`, `..._one`, `..._one_mark`).
* `ClassificationSplit` (generic): `sum_disjoint_pairs_eq`, pairs `(π, ρ)` with disjoint supports as pairs `(θ, U)`,
  `θ = π ρ`, `U = supp π` a `θ`-invariant subset of `supp θ` (`π = restrictPermOf θ U`,
  `ρ = restrictPermOf θ (supp θ \ U)`, `restrictPermOf_mul_of_support_subset`, `restrictPermOf_mul_compl`).
* `ClassificationTheta`: `leibnizSum_eq_theta`, the local form indexed by `θ = π ρ` and the `θ`-invariant set
  `U = supp π` (`π = restrictPermOf θ U`, `B_σ, D ⊆ U`, closures `A'` of `restrictPermOf θ (supp θ \ U)`).
* `ClassificationSeries`: `ladderSeries_eq_leibnizSeries`, `ladderS_eq_leibniz`: the series `(1-2y)/(1+x) 𝒟` of
  `ladderS` (an equivalent form of the bounded part) equals the series `(1-2y)/(1+x)^3 𝒟'` of Theorem 5.5 of the
  paper, `𝒟' = (1 + M + M' + C)^2 + J`.
* `ClassificationEGF` (generic, namespace `AlonTarsiOrders.ClassificationEGF`): exponential formula for permutations
  (`permSum_succ`, `derivative_egf_permSum`, `sum_perm_eq_permSum`), uniqueness for `F' = G F`
  (`eq_of_derivative_eq_mul`), binomial convolution (`sum_powerset_eq_coeff_egf_mul`, `egf_sum_powerset`,
  `egf_mul`), `egf_pow`, derangement sums (`sum_support_eq_univ_one`, `sum_support_eq_univ_neg_one_pow`).
* `ClassificationTransfer` (generic): closed words and traces of matrix powers (`trace_pow_succ_eq_sum`,
  `sum_forall_mem_eq_trace`, `trace_fromBlocks_pow`), factorisation of sums of products over the cycles of a
  permutation (`sum_prod_cycleSets_eq_prod_sum`), reading a cycle as a word (`sum_supported_cycleSet_eq`), and
  `prod_cycleSets_eq_permWeight`.
* `ClassificationPowers`: the ring `LA = ℚ[s, t]/(s², t²)` (one nilpotent per layer, `mkA`), the transfer matrices
  `MU` (cycles of `π`), `Mr` (cycles of `ρ`) and their column masks, closed forms of their powers, and the cycle
  weight `cycW` (`trace_combination_eq`).
* `ClassificationGF`: the three derivative identities for `E₀ = (1-2y)/(1+x)^3`, `Γ = m + h + p` and `J` (in the
  fraction field of `ℚ⟦X⟧`), the solution of `F' = G F` in `LA⟦X⟧` (`egf_permSum_eq`), and `Lfun_permSum`:
  `L(permSum cycleWeight n) = n! [z^n] e^{n(n-1)z/(n-3)} leibnizSeries n`.
* `ClassificationCycles`: decorations `λ : V → Fin 3 ⊕ Fin 2` and `sum_decoWeight_eq`:
  `∑_λ decoWeight θ λ = ∏_C cycleWeight n #C`.
* `ClassificationMarks`: marks as nilpotent variables (`sum_markSet_eq`, `sum_markSet_leibPsi`).
* `ClassificationLetters`: one configuration `(U, B, D, A')` is one decoration (`config_eq`, the factor `2^{|D|}`
  counts the choices of `B_σ` on `D`), other decorations have weight `0` (`decoWeight_eq_zero`), and
  `theta_sum_eq`: the inner sum of `leibnizSum_eq_theta` is `L(∑_λ decoWeight θ λ)`.

## Route

The paper and the formalisation both expand the determinant by the Leibniz formula (Section 5.3 of the paper): for
arc-disjoint `σ, τ`, `n I - L_{σ ∪ τ}` has diagonal entries `n - d_v` and off-diagonal entries
`[σ v = w] + [τ v = w]`, so `det = ∑_π sign π ∏_v M_{v, π v}`. A permutation `π` has no trees, and the
classification reduces to cycles and at most one path per layer. In the paper, equation (5.1) is the two-layer form
of Lemma 5.4, equation (5.2) the resulting sum with local factors `ψ_v`, and Section 5.4 lists the components word
by word. Lean evaluates the same sum through closed forms of powers of transfer matrices (`ClassificationPowers`)
instead of a word-by-word list, and decouples the vertex weights by an extra sum over a set `K` of vertices
(`h_v(s, t) = p_v ℓ_v(s) ℓ_v(t) + κ_v s t`) where the paper uses linearity in `h_v`. The resulting generating
function is the one of Theorem 5.5 (`ladderS_eq_leibniz`, `ladderSeries_eq_leibnizSeries`).

### The Leibniz sum (`leibnizSum`, proved equal to `S_n`)

`S_n = ∑_{E, π, B_σ, K} (-1)^{|E|} sign π ∏_v c_v Λ_W(P_σ) Λ_W(P_τ)`, `P_σ = E ∪ π|_{B_σ}`,
`P_τ = E ∪ π|_{S_π \ B_σ}`, where `E` runs over the sets of common arcs (inclusion-exclusion for arc-disjointness),
`B_σ ⊆ S_π` chooses for each vertex moved by `π` whether its `π`-arc is an arc of `σ` or of `τ`, and `K` comes from
decoupling the vertex weights `h_v(s, t) = λ(s+t)(n-s-t)` (`π v = v`) and `λ(s+t)` (`π v ≠ v`). Notation:
`a = 1/(n-2)`, `α = 1/(n-3)`, `β = 1/((n-2)(n-3))`, so `α = a + β = (n-2) β`; `x = α z`, `y = β z`.

### Local weights (proved: `leibnizSum_eq_local`, `leibPsi_*`)

By `lambdaSumW_arcSet`, `Λ_W(P) = (-1)^{c(P)+q(P)} ∏_{v ∈ V(P)} w₁ v · B(q)`; for `q = 0`, `B` is a sum over
"no mark" or a mark on one vertex outside `V(P)`. Each vertex has, per layer, a status `A` (in `V(P)`), `N` (not in
`V(P)`, unmarked) or `Mk` (marked), with layer factor `w₁`, `w₀ + w₁`, `-w₁`. Summing over `K` vertex by vertex gives
`ψ_v = ∑_{k} c_v(k) f^σ_v(k) f^τ_v(k)`:
* `π v = v`: `(N,N) ↦ n + 2a(n-1) + α`, `(Mk,N) ↦ -(a(n-1) + α)`, `(Mk,Mk) ↦ α`, `(A,A) ↦ α`;
* `π v ≠ v`: `(A,A) ↦ β`, `(A,N) ↦ α`, `(A,Mk) ↦ -β` (and symmetrically in the two layers).

### Classification

Write `S_π` for the support of `π` and `F = V \ S_π`.
1. (Proved: `leibnizSum_eq_reduced`, `leibnizSum_eq_closure`.) An arc of `E` with an end in `S_π` is a `π`-arc; otherwise some `P` has two arcs leaving or entering a vertex
   and `Λ_W = 0`. So `E = π|_D ∪ E_F` with `D ⊆ S_π` (the "common" `π`-arcs, labelled `B`) and `E_F` an arc set on
   `F` with in- and out-degree at most one (else `Λ_W = 0`). For `v ∈ D` both choices `v ∈ B_σ`, `v ∉ B_σ` give the
   same `P_σ, P_τ`: a factor `2`, and `(-1)` from `(-1)^{|E|}`.
2. Each cycle of `π` carries a cyclic word over `{σ, τ, B}`. A layer has at most one path in total (`B(q) = 0` for
   `q ≥ 2`), and a layer with a path has no mark. Surviving cycle words: pure `σ^l`, pure `τ^l`, pure `B^l`,
   `σ^c B^b` and `τ^c B^b` (`b, c ≥ 1`: a cycle of one layer whose `B`-block is the path of the other), and
   `σ^a B^b τ^c B^d` (`a, c ≥ 1`, `b, d ≥ 0`: one path in each layer). `E_F` consists of cycles and at most one
   path (a path of both layers).
3. Weights with `z` per vertex (`sign π` gives `(-1)^{l-1}` per cycle of length `l`):
   * free: isolated `v ∈ F`: `(n + 2a(n-1) + α) z`; pure `σ`, pure `τ` cycles and cycles of `E_F`: `(-x)^l`;
     pure `B` cycles: `-(2y)^l`. Exponential formula: `e^{n(n-1)z/(n-3)} (1-2y)/(1+x)^3`, using
     `n + 2a(n-1) + 4α + 2β = n(n-1)/(n-3)`.
   * one mark of a layer on an isolated vertex: `m = -nx + (n-1) y`; on a pure cycle of the other layer:
     `h = ∑_{l ≥ 2} y (-x)^{l-1} = -xy/(1+x)` (the mark replaces `α` by `-β`; `l!` labelled versions);
   * `σ^c B^b` (path of `τ`): `p = ∑_{b,c ≥ 1} y (2y)^b (-x)^{c-1} = 2y^2/((1+x)(1-2y))`;
   * structures using both layers: both marks on one isolated vertex `x`; `σ^a B^b τ^c B^d`:
     `-y^2/((1+x)^2(1-2y)^2)`; a path of `E_F` with `k ≥ 1` arcs: `∑_k x (-x)^k = -x^2/(1+x)`; together `J`.
   * `𝒟' = (1 + m + h + p)^2 + J` (each layer: nothing, a mark, or a path, plus the structures using both); in the
     notation of Theorem 5.5 of the paper `m = M`, `h = M'`, `p = C`.

### Proof of `leibnizSum_eq_coeff`

By `leibnizSum_eq_theta` and `theta_sum_eq`, `S_n = ∑_θ L(∑_λ decoWeight θ λ)`; by `sum_decoWeight_eq` and
`prod_cycleSets_eq_permWeight` this is `L(permSum cycleWeight n)`, and `Lfun_permSum` evaluates it. The cycle weights
(`cycleWeight`): a fixed point of `θ` gives `n + 2a(n-1) + α + (s + t) m₁ + s t α`; a cycle of length `l ≥ 2` gives
`-tr MU^l + 2 tr MUs^l + 2 tr MUt^l - 4 tr MUB^l + tr Mr^l`, the inclusion-exclusion over the signs of complete
cycles (`κ_C`). The classification of the module docstring above is not formalised word by word: it is contained
in the closed forms of the matrix powers.
-/

namespace AlonTarsiOrders

open Finset Equiv PowerSeries

variable {n : ℕ}

/-- `S_n` equals the Leibniz sum (`pairSum_eq_leibnizSum`). -/
theorem pairSum_eq_leibnizSum' (hn : 3 ≤ n) : pairSum n = leibnizSum n :=
  pairSum_eq_leibnizSum hn

/-- **Evaluation of the Leibniz sum.** For `n ≥ 4`,
`leibnizSum n = n! [z^n] e^{n(n-1)z/(n-3)} (1-2y)/(1+x)^3 𝒟'(z)`, `𝒟' = leibnizD`: the sum over `θ` and decorations
factorises over the cycles of `θ` (`theta_sum_eq`, `sum_decoWeight_eq`), and the exponential formula gives the
series (`Lfun_permSum`). -/
theorem leibnizSum_eq_coeff (hn : 4 ≤ n) :
    leibnizSum n = (n.factorial : ℚ) *
      coeff n (rescale ((n : ℚ) * ((n : ℚ) - 1) / ((n : ℚ) - 3)) (exp ℚ) * leibnizSeries n) := by
  rw [← ClassificationGF.Lfun_permSum n hn, leibnizSum_eq_theta, ClassificationEGF.permSum,
    ClassificationGF.Lfun_sum]
  refine Finset.sum_congr rfl fun θ _ => ?_
  rw [← prod_cycleSets_eq_permWeight, ← ClassificationGF.sum_decoWeight_eq n hn θ]
  exact ClassificationGF.theta_sum_eq hn θ

/-- **Theorem 5.5 (combinatorial form).** For `n ≥ 4`, the sum
`S_n = ∑_{(σ,τ) arc-disjoint} (-1)^{c(σ)+c(τ)} ∏_v λ(d_v) det(n I - L_{σ ∪ τ})` over pairs of arc-disjoint partial
derangements of `Fin n` equals `n! [z^n] e^{n(n-1)z/(n-3)} (1-2y)/(1+x) 𝒟(z)` (`ladderS n`). By `ladderS_eq_leibniz`
this is `n! [z^n] e^{n(n-1)z/(n-3)} (1-2y)/(1+x)^3 𝒟'(z)` with `𝒟' = (1 + M + M' + C)^2 + J`, the form stated in the
paper. -/
theorem pairSum_eq_ladderS (hn : 4 ≤ n) : pairSum n = ladderS n := by
  rw [pairSum_eq_leibnizSum (by omega), ladderS_eq_leibniz hn]
  exact leibnizSum_eq_coeff hn

end AlonTarsiOrders
