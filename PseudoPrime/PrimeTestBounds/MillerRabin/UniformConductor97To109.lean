/-
Copyright (c) 2026 Mizar. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mizar
-/

module

public import PseudoPrime.PrimeTestBounds.MillerRabin.UniformConductorBounds
import PseudoPrime.AnalyticNumberTheory.Arithmetic.TruncatedEulerCertificates3

/-! # Conductor coefficients for cutoffs 97 and 109 -/

namespace PseudoPrime.PrimeTestBounds.MillerRabin

/-- The rational log and power enclosures bound the conductor coefficient
at cutoff 97 by 0.099444. -/
public theorem uniform_conductor_upper97 :
    (((27 / 25 : ℝ) ^ 5 / 120) * Real.exp (-((27 / 25 : ℝ) * (21 / 8))) *
        (97 : ℝ) ^ (-(27 / 25 : ℝ)) *
        ((21 / 8 : ℝ) + Real.log 97) ^ 5) ≤
      99444 / 1000000 := by
  have hl :=
    (Analysis.rationalLogIntervalCheck_sound
        (show Analysis.rationalLogIntervalCheck 97 7 48 0 (457471101 / 100000000) = true by
          decide +kernel)).2
  have hw :=
    (AnalyticNumberTheory.Arithmetic.rationalPowerIntervalCheck_sound
        (show
          AnalyticNumberTheory.Arithmetic.rationalPowerIntervalCheck 97 0 (7149679 / 1000000000) 27
              25 =
            true
          by decide +kernel)).2
  norm_num only [Rat.cast_div, Rat.cast_ofNat, Nat.cast_ofNat] at hl hw
  exact uniform_conductor_of_bounds (by norm_num only) hl hw (by norm_num only)

/-- The rational log and power enclosures bound the conductor coefficient
at cutoff 109 by 0.095009. -/
public theorem uniform_conductor_upper109 :
    (((27 / 25 : ℝ) ^ 5 / 120) * Real.exp (-((27 / 25 : ℝ) * (21 / 8))) *
        (109 : ℝ) ^ (-(27 / 25 : ℝ)) *
        ((21 / 8 : ℝ) + Real.log 109) ^ 5) ≤
      95009 / 1000000 := by
  have hl :=
    (Analysis.rationalLogIntervalCheck_sound
        (show Analysis.rationalLogIntervalCheck 109 7 48 0 (469134792 / 100000000) = true by
          decide +kernel)).2
  have hw :=
    (AnalyticNumberTheory.Arithmetic.rationalPowerIntervalCheck_sound
        (show
          AnalyticNumberTheory.Arithmetic.rationalPowerIntervalCheck 109 0 (6303466 / 1000000000) 27
              25 =
            true
          by decide +kernel)).2
  norm_num only [Rat.cast_div, Rat.cast_ofNat, Nat.cast_ofNat] at hl hw
  exact uniform_conductor_of_bounds (by norm_num only) hl hw (by norm_num only)

end PseudoPrime.PrimeTestBounds.MillerRabin
