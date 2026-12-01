/-
Copyright (c) 2026 Mizar. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mizar
-/

module
public import PseudoPrime.PrimeTestBounds.MillerRabin.GaussianHighProfileBound

/-! # Shifted finite comparison for the K186 kernel -/

public section

namespace PseudoPrime.PrimeTestBounds.MillerRabin

/-- At nonnegative height the certified Abel gain exceeds the conductor cost of
translating the input logarithm by 1.31 by at least seven two-thousandths. -/
theorem k186_shift_margin {z : ℝ} (hz : 0 ≤ z) :
    (7 / 2000 : ℝ) ≤
      493 / 500 -
        131 / 100 *
          (3 / 8 +
            2 * (Real.exp (-(11 / 4 : ℝ) * z) * HighGaussianKernel.k186.realProfile.eval z)) := by
  have hf := (le_abs_self _).trans (high_gaussian_profile_abs_le .k186 hz)
  norm_num only [HighGaussianKernel.pole, Rat.cast_div, Rat.cast_ofNat] at hf
  linarith only [hf]

end PseudoPrime.PrimeTestBounds.MillerRabin
