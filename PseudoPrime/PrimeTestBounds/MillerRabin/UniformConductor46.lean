/-
Copyright (c) 2026 Mizar. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mizar
-/

module

public import PseudoPrime.PrimeTestBounds.MillerRabin.UniformConductorBounds
import PseudoPrime.AnalyticNumberTheory.Arithmetic.TruncatedEulerCertificates3

/-! # Conductor coefficient at uniform Korselt cutoff 46 -/

namespace PseudoPrime.PrimeTestBounds.MillerRabin

/-- The rational logarithm and power enclosures give the adopted conductor
coefficient upper bound 0.128813 at cutoff 46. -/
public theorem uniform_conductor_upper46 :
    (((27 / 25 : ℝ) ^ 5 / 120) * Real.exp (-((27 / 25 : ℝ) * (21 / 8))) *
        (46 : ℝ) ^ (-(27 / 25 : ℝ)) *
        ((21 / 8 : ℝ) + Real.log 46) ^ 5) ≤
      128813 / 1000000 := by
  have hl :=
    (Analysis.rationalLogIntervalCheck_sound
        (show Analysis.rationalLogIntervalCheck 46 6 32 0 (382864140 / 100000000) = true by
          decide +kernel)).2
  have hw :=
    (AnalyticNumberTheory.Arithmetic.rationalPowerIntervalCheck_sound
        (show
          AnalyticNumberTheory.Arithmetic.rationalPowerIntervalCheck 46 0 (1600375 / 100000000) 27
              25 =
            true
          by decide +kernel)).2
  norm_num only [Rat.cast_div, Rat.cast_ofNat, Nat.cast_ofNat] at hl hw
  exact uniform_conductor_of_bounds (by norm_num only) hl hw (by norm_num only)

end PseudoPrime.PrimeTestBounds.MillerRabin
