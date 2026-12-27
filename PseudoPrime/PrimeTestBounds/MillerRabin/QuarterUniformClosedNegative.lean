/-
Copyright (c) 2026 Mizar. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mizar
-/

module

public import PseudoPrime.Analysis.LogTaylorBounds

import PseudoPrime.Analysis.ExponentialFixedPointBounds
import PseudoPrime.AnalyticNumberTheory.Arithmetic.TruncatedEulerCertificates3

/-! # Uniform triple closed budget with negative Gamma saving -/

@[expose] public section

namespace PseudoPrime.PrimeTestBounds.MillerRabin

/-- At radius at least 180, the logarithmic scale satisfies the threshold required
by the signed even-Gamma estimate. A rational log certificate bounds the endpoint. -/
theorem quarter_shift_log_ge_twelve {r : ℝ} (hr : 180 ≤ r) : 12 ≤ Real.log (r ^ 2) + 21 / 8 := by
  have hc : Analysis.rationalLogIntervalCheck 32400 15 32 (75 / 8) 11 = true := by decide +kernel
  have hl := (Analysis.rationalLogIntervalCheck_sound hc).1
  norm_num only [Rat.cast_ofNat, Rat.cast_div] at hl
  have hr2 : (32400 : ℝ) ≤ r ^ 2 := by nlinarith only [hr]
  have hm := Real.log_le_log (show (0 : ℝ) < 32400 by norm_num only) hr2
  linarith only [hl, hm]

end PseudoPrime.PrimeTestBounds.MillerRabin
