/-
Copyright (c) 2026 Nils Juenemann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Nils Juenemann
-/
import AlonTarsiOrders.Classification
import AlonTarsiOrders.MainTheorems

/-!
# Theorem 5.5, Theorem 1.1 and the order 26 without hypotheses

`theoremFiveSix` proves the proposition `TheoremFiveSix` (Theorem 5.5 of the paper; the Lean name keeps the earlier
numbering): Lemma 5.1 for `k = 2` (`ladderPoly_eval_neg_two`) writes `g_n(-2)` as `((n-2)!)^n / (2 n^2 (n-4)!)`
times the pair sum `S_n`, and `pairSum_eq_ladderS` identifies `S_n` with the closed form `ladderS n` (an equivalent
form of the series of the paper, see `ladderS_eq_leibniz`). Theorem 1.1 and Corollary 1.2 then hold
unconditionally (`alonTarsi_add_three_uncond`, `alonTarsi_26`).
-/

namespace AlonTarsiOrders

open Finset Equiv DeterminantFormula
open scoped Nat

/-- **Theorem 5.5.** For every `n ≥ 4`, `g_n(-2) = ((n-2)!)^n / (2 n^2 (n-4)!) · S_n` with
`S_n = n! [z^n] e^{n(n-1)z/(n-3)} (1-2y)/(1+x) 𝒟(z)` (`ladderS n`), which equals the form
`n! [z^n] e^{n(n-1)z/(n-3)} (1-2y)/(1+x)^3 𝒟'(z)`, `𝒟' = (1 + M + M' + C)^2 + J`, of the paper by
`ladderS_eq_leibniz`. -/
theorem theoremFiveSix : TheoremFiveSix := by
  intro n hn
  rw [ladderPoly_eval_neg_two hn, ladderTwo, ← pairSum_eq_ladderS hn, pairSum]
  congr 1
  refine sum_congr rfl fun σ _ => sum_congr rfl fun τ _ => ?_
  simp only [ArcDisjoint, ladderLam, supportDeg, permArcs]
  congr 1

/-- **Theorem 1.1.** For a prime `p ≥ 5` and `n = p + 3` with `4 K_6(p) ≢ 5 (mod p)`: `D_n = p ^ 3 W` with
`W ≡ -72 (4 K_6(p) - 5) (mod p)`, `p ^ 3` divides `D_n` exactly, and the Alon-Tarsi conjecture holds for `n`:
`D_n ≠ 0` and `L_n^re - L_n^ro ≠ 0`. -/
theorem alonTarsi_add_three_uncond (p : ℕ) [Fact p.Prime] (hp5 : 5 ≤ p) {n : ℕ} [NeZero n] (hn : n = p + 3)
    (hK : 4 * kurepaSum 6 p ≠ 5) :
    (∃ W : ℤ, signedLatinCount n = (p : ℤ) ^ 3 * W ∧ (W : ZMod p) = -72 * (4 * kurepaSum 6 p - 5)) ∧
      (p : ℤ) ^ 3 ∣ signedLatinCount n ∧ ¬ (p : ℤ) ^ 4 ∣ signedLatinCount n ∧ signedLatinCount n ≠ 0 ∧
      alonTarsiNumber n ≠ 0 :=
  alonTarsi_add_three p theoremFiveSix hp5 hn hK

/-- **Corollary 1.2.** The Alon-Tarsi conjecture holds for `n = 26`: `D_26 ≠ 0`, `L_26^re - L_26^ro ≠ 0`,
`23 ^ 3` divides `D_26` exactly, and `D_26 / 23 ^ 3 ≡ 1 (mod 23)`. -/
theorem alonTarsi_26 :
    signedLatinCount 26 ≠ 0 ∧ alonTarsiNumber 26 ≠ 0 ∧ (23 : ℤ) ^ 3 ∣ signedLatinCount 26 ∧
      ¬ (23 : ℤ) ^ 4 ∣ signedLatinCount 26 ∧ signedLatinCount 26 / 23 ^ 3 ≡ 1 [ZMOD 23] := by
  obtain ⟨h3, h4, h7, h5, h6⟩ := alonTarsi_twentySix theoremFiveSix
  exact ⟨h5, h6, h3, h4, h7⟩

end AlonTarsiOrders
