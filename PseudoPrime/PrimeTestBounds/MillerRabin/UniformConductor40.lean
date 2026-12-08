/-
Copyright (c) 2026 Mizar. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mizar
-/

module

public import PseudoPrime.PrimeTestBounds.MillerRabin.UniformConductorBounds
import PseudoPrime.AnalyticNumberTheory.Arithmetic.TruncatedEulerCertificates3

/-! # Conductor coefficient at uniform Korselt cutoff 40 -/

namespace PseudoPrime.PrimeTestBounds.MillerRabin

/-- The kernel-checked rational logarithm and power bounds certify the
conductor coefficient at 40 with the adopted upper bound 0.134268. -/
public theorem uniform_conductor_upper40 :
    (((27 / 25 : ℝ) ^ 5 / 120) * Real.exp (-((27 / 25 : ℝ) * (21 / 8))) *
        (40 : ℝ) ^ (-(27 / 25 : ℝ)) *
        ((21 / 8 : ℝ) + Real.log 40) ^ 5) ≤
      134268 / 1000000 := by
  have hc : Analysis.rationalLogIntervalCheck 40 6 32 0 (184443973 / 50000000) = true := by
    decide +kernel
  have hp :
    AnalyticNumberTheory.Arithmetic.rationalPowerIntervalCheck 40 0 (465281 / 25000000) 27 25 =
      true := by
    decide +kernel
  have hl := Analysis.rationalLogIntervalCheck_sound hc
  have hw := (AnalyticNumberTheory.Arithmetic.rationalPowerIntervalCheck_sound hp).2
  norm_num only [Rat.cast_div, Rat.cast_ofNat, Nat.cast_ofNat] at hl hw
  exact uniform_conductor_of_bounds (by norm_num only) hl.2 hw (by norm_num only)

end PseudoPrime.PrimeTestBounds.MillerRabin
