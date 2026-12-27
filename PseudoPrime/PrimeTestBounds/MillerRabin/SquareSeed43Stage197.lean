/-
Copyright (c) 2026 Mizar. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mizar
-/

module

import PseudoPrime.PrimeTestBounds.MillerRabin.WeightedPrimePowerCount

public import PseudoPrime.PrimeTestBounds.MillerRabin.SquareSeed43Stage133

/-! # Weighted square-divisor supply and factor bounds -/

@[expose] public section

namespace PseudoPrime.PrimeTestBounds.MillerRabin

/-- The square of an integer at least 19640 has logarithm strictly above the
third-stage budget 197/10, by a rational lower bound for `log 19640`. -/
theorem square_factor_budget_197 {p : ℕ} (hbig : 19640 ≤ p) :
    (197 : ℝ) / 10 < Real.log ((p ^ 2 : ℕ) : ℝ) := by
  have h19640 :=
    (Analysis.rationalLogIntervalCheck_sound
        (show Analysis.rationalLogIntervalCheck 19640 15 32 (986 / 100) 11 = true from by
          decide +kernel)).1
  norm_num only [Rat.cast_ofNat, Rat.cast_div] at h19640
  have hl := Real.log_le_log (by norm_num only : (0 : ℝ) < 19640) (Nat.cast_le.mpr hbig)
  rw [Nat.cast_pow, Real.log_pow]
  norm_num only [Nat.cast_ofNat]
  linarith only [h19640, hl]

end PseudoPrime.PrimeTestBounds.MillerRabin
