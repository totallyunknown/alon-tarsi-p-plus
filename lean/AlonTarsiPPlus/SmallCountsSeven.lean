/-
Copyright (c) 2026 Nils Juenemann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Nils Juenemann
-/
import AlonTarsiPPlus.SmallCounts

/-!
# The ladder congruence and the small counts for `m = 7`

`A(N) = A_6(N, 1)`, `D_n` is `DeterminantFormula.signedLatinCount n` and `U_n` is
`AlonTarsiOrders.unipotentSignedCount n`.

* `small_counts`: `A(0) = 1`, `A(N) = 0` for `1 ≤ N ≤ 7`, and `8! A(8) = -7 D_8`.
* `ladder_congruence` ([AT26, Corollary 7.3] with `m = 7`): for a prime `p > 7` and `n = p + 7`, `p ∣ A(n)`,
  `D_n / p^3 ≡ (6!/7) A(n)/p` and `U_n / p ≡ A(n) / (49 · 6! · p)` modulo `p`.
-/

namespace AlonTarsiPPlus

open Finset Polynomial Equiv AlonTarsiOrders DeterminantFormula
open scoped Nat

/-- **Part I, Proposition 2.2.** `A(0) = 1`, `A(N) = 0` for `1 ≤ N ≤ 7`, and `8! A(8) = -7 D_8`, where `A(N) = A_6(N, 1)`. -/
theorem small_counts :
    (fullLayerPoly 6 0).eval 1 = 1 ∧ (∀ N, 1 ≤ N → N ≤ 7 → (fullLayerPoly 6 N).eval 1 = 0) ∧
      (fullLayerPoly 6 8).eval 1 * (8 ! : ℤ) = -7 * signedLatinCount 8 := by
  refine ⟨by rw [fullLayerPoly_zero, eval_one], fun N h1 h7 => fullLayer_eval_one_eq_zero (by norm_num) h1 h7, ?_⟩
  have h := fullLayer_latin (k := 6) (by decide)
  push_cast at h
  linear_combination h

/-! ### Part I, Proposition 2.1: the ladder congruence for `m = 7` -/

/-- **Part I, Proposition 2.1** ([AT26, Corollary 7.3] with `m = 7`). Let `p > 7` be prime and `n = p + 7`. Then
`p ∣ A(n)`, `p ∣ U_n`, `p ^ 3 ∣ D_n`, and modulo `p`
`D_n / p ^ 3 ≡ (6! / 7) · A(n) / p` and `U_n / p ≡ A(n) / (49 · 6! · p)`; the quotients are exact. -/
theorem ladder_congruence {p n : ℕ} [hp : Fact p.Prime] [NeZero n] (hp7 : 7 < p) (hn : n = p + 7) :
    (p : ℤ) ∣ (fullLayerPoly 6 n).eval 1 ∧ (p : ℤ) ∣ unipotentSignedCount n ∧
      (p : ℤ) ^ 3 ∣ signedLatinCount n ∧
      ((signedLatinCount n / (p : ℤ) ^ 3 : ℤ) : ZMod p) =
        (6 ! : ZMod p) / 7 * (((fullLayerPoly 6 n).eval 1 / p : ℤ) : ZMod p) ∧
      ((unipotentSignedCount n / p : ℤ) : ZMod p) =
        (((fullLayerPoly 6 n).eval 1 / p : ℤ) : ZMod p) / (49 * 6 !) := by
  obtain ⟨h1, h2, h3, h4, h5⟩ := fullLayer_corollary_zmod (m := 7) (p := p) (n := n) (by decide) (by norm_num)
    hp7 hn
  refine ⟨h1, h2, h3, ?_, ?_⟩
  · rw [h5]
    norm_num
  · rw [h4]
    norm_num

end AlonTarsiPPlus
