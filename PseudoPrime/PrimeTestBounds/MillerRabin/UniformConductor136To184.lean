/-
Copyright (c) 2026 Mizar. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mizar
-/

module

public import PseudoPrime.PrimeTestBounds.MillerRabin.UniformConductorBounds
import PseudoPrime.AnalyticNumberTheory.Arithmetic.TruncatedEulerCertificates3

/-! # Conductor coefficients for cutoffs 136, 141 and 184 -/

namespace PseudoPrime.PrimeTestBounds.MillerRabin

/-- The checked conductor coefficient at cutoff 136 is at most 0.086831. -/
public theorem uniform_conductor_upper136 :
    (((27 / 25 : ℝ) ^ 5 / 120) * Real.exp (-((27 / 25 : ℝ) * (21 / 8))) *
        (136 : ℝ) ^ (-(27 / 25 : ℝ)) *
        ((21 / 8 : ℝ) + Real.log 136) ^ 5) ≤
      86831 / 1000000 := by
  have hl :=
    (Analysis.rationalLogIntervalCheck_sound
        (show Analysis.rationalLogIntervalCheck 136 7 48 0 (491265492 / 100000000) = true by
          decide +kernel)).2
  have hw :=
    (AnalyticNumberTheory.Arithmetic.rationalPowerIntervalCheck_sound
        (show
          AnalyticNumberTheory.Arithmetic.rationalPowerIntervalCheck 136 0 (4963386 / 1000000000) 27
              25 =
            true
          by decide +kernel)).2
  norm_num only [Rat.cast_div, Rat.cast_ofNat, Nat.cast_ofNat] at hl hw
  exact uniform_conductor_of_bounds (by norm_num only) hl hw (by norm_num only)

/-- The checked conductor coefficient at cutoff 141 is at most 0.08553. -/
public theorem uniform_conductor_upper141 :
    (((27 / 25 : ℝ) ^ 5 / 120) * Real.exp (-((27 / 25 : ℝ) * (21 / 8))) *
        (141 : ℝ) ^ (-(27 / 25 : ℝ)) *
        ((21 / 8 : ℝ) + Real.log 141) ^ 5) ≤
      85530 / 1000000 := by
  have hl :=
    (Analysis.rationalLogIntervalCheck_sound
        (show Analysis.rationalLogIntervalCheck 141 7 48 0 (494875993 / 100000000) = true by
          decide +kernel)).2
  have hw :=
    (AnalyticNumberTheory.Arithmetic.rationalPowerIntervalCheck_sound
        (show
          AnalyticNumberTheory.Arithmetic.rationalPowerIntervalCheck 141 0 (4773571 / 1000000000) 27
              25 =
            true
          by decide +kernel)).2
  norm_num only [Rat.cast_div, Rat.cast_ofNat, Nat.cast_ofNat] at hl hw
  exact uniform_conductor_of_bounds (by norm_num only) hl hw (by norm_num only)

/-- The checked conductor coefficient at cutoff 184 is at most 0.076256. -/
public theorem uniform_conductor_upper184 :
    (((27 / 25 : ℝ) ^ 5 / 120) * Real.exp (-((27 / 25 : ℝ) * (21 / 8))) *
        (184 : ℝ) ^ (-(27 / 25 : ℝ)) *
        ((21 / 8 : ℝ) + Real.log 184) ^ 5) ≤
      76256 / 1000000 := by
  have hl :=
    (Analysis.rationalLogIntervalCheck_sound
        (show Analysis.rationalLogIntervalCheck 184 8 48 0 (521493579 / 100000000) = true by
          decide +kernel)).2
  have hw :=
    (AnalyticNumberTheory.Arithmetic.rationalPowerIntervalCheck_sound
        (show
          AnalyticNumberTheory.Arithmetic.rationalPowerIntervalCheck 184 0 (3580938 / 1000000000) 27
              25 =
            true
          by decide +kernel)).2
  norm_num only [Rat.cast_div, Rat.cast_ofNat, Nat.cast_ofNat] at hl hw
  exact uniform_conductor_of_bounds (by norm_num only) hl hw (by norm_num only)

end PseudoPrime.PrimeTestBounds.MillerRabin
