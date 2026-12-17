/-
Copyright (c) 2026 Mizar. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mizar
-/

module

public import PseudoPrime.PrimeTestBounds.MillerRabin.FixedShortCellCriterion
public import PseudoPrime.PrimeTestBounds.MillerRabin.FixedShortRatCutoff

/-! # Rational cell comparisons with precomputed row adjustments -/

@[expose] public section

namespace PseudoPrime.PrimeTestBounds.MillerRabin

/-- For the given multiplier, the normalized integer score with a
fixed adjustment d and denominator w gives a sufficient real budget.
The same implication applies at every prime cutoff. -/
def RowBudget (u : ShortRow) (r : ℕ) (d : ℤ) (w : ℕ) : Prop :=
  ∀ {m : ℕ} {D : ℝ}, D < ((directScore u r m : ℝ) + d) / w → u.LowBound r m D

/-- Apply both precomputed row budgets at a rational cell. The two
strict rational checks use an upper bound on log 3 and the exact
triple conductor cost. Only the left endpoint needs a Taylor check. -/
theorem LowInterval.of_scores {u v : ShortRow} {m w z : ℕ} {d e x y : ℤ} (h1 : RowBudget u 1 d w)
    (h3 : RowBudget v 3 e z) (hx : directScore u 1 m = x) (hy : directScore v 3 m = y) (a b : ℚ)
    (j : ℕ) (ha : 0 < a)
    (hc :
      Analysis.rationalLogIntervalCheck (1 + a / (5569 / 1000)) j 16 0
          ((2713 / 10000 - m / a ^ 2) * a / (361 / 125)) =
        true)
    (hs : (b + 10986122888 / 10000000000) / 2 < ((x : ℚ) + d) / w ∧ 2 * b < ((y : ℚ) + e) / z) :
    LowInterval a b := by
  refine LowInterval.of_rows (Rat.cast_pos.mpr ha) (fixedShort_at_rat ha j hc) (h1 ?_) (h3 ?_)
  · have h := (Rat.cast_lt (K := ℝ)).mpr hs.1
    push_cast at h
    rw [hx]
    linarith only [h, Real.log_three_lt_d9]
  have h := (Rat.cast_lt (K := ℝ)).mpr hs.2
  push_cast at h
  rw [hy]
  exact h

end PseudoPrime.PrimeTestBounds.MillerRabin
