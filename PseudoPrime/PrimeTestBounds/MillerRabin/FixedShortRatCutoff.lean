/-
Copyright (c) 2026 Mizar. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mizar
-/

module

public import PseudoPrime.PrimeTestBounds.MillerRabin.FixedShortCutoff

/-! # Rational verification of individual prime cutoffs -/

@[expose] public section

namespace PseudoPrime.PrimeTestBounds.MillerRabin

/-- A Taylor upper bound for the logarithm at a positive rational
left endpoint certifies the integer cutoff there. Choosing the coefficient
as m divided by the square of a avoids any additional rounding. -/
theorem fixedShort_at_rat {a : ℚ} {m : ℕ} (ha : 0 < a) (j : ℕ)
    (h :
      Analysis.rationalLogIntervalCheck (1 + a / (5569 / 1000)) j 16 0
          ((2713 / 10000 - m / a ^ 2) * a / (361 / 125)) =
        true) :
    (m : ℝ) ≤ fixedShortCutoff a := by
  have hc := fixedShortCoeff_from (c := m / a ^ 2) ha le_rfl j h
  rw [Rat.cast_div, Rat.cast_natCast, Rat.cast_pow] at hc
  have hp := sq_pos_of_pos (Rat.cast_pos.mpr ha : (0 : ℝ) < a)
  apply le_trans _ (le_max_right _ _)
  rw [mul_comm]
  exact (div_le_iff₀ hp).mp (hc.trans (le_max_right _ _))

end PseudoPrime.PrimeTestBounds.MillerRabin
