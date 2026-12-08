/-
Copyright (c) 2026 Mizar. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mizar
-/

module

public import PseudoPrime.PrimeTestBounds.MillerRabin.UniformConductorBounds
import PseudoPrime.AnalyticNumberTheory.Arithmetic.TruncatedEulerCertificates3

/-! # Conductor coefficients for cutoffs 56 through 96 -/

namespace PseudoPrime.PrimeTestBounds.MillerRabin

/-- A rational enclosure bounds the conductor coefficient at cutoff 56
by 0.12103. -/
public theorem uniform_conductor_upper56 :
    (((27 / 25 : ℝ) ^ 5 / 120) * Real.exp (-((27 / 25 : ℝ) * (21 / 8))) *
        (56 : ℝ) ^ (-(27 / 25 : ℝ)) *
        ((21 / 8 : ℝ) + Real.log 56) ^ 5) ≤
      121030 / 1000000 := by
  have hl :=
    (Analysis.rationalLogIntervalCheck_sound
        (show Analysis.rationalLogIntervalCheck 56 7 48 0 (402535173 / 100000000) = true by
          decide +kernel)).2
  have hw :=
    (AnalyticNumberTheory.Arithmetic.rationalPowerIntervalCheck_sound
        (show
          AnalyticNumberTheory.Arithmetic.rationalPowerIntervalCheck 56 0 (12940676 / 1000000000) 27
              25 =
            true
          by decide +kernel)).2
  norm_num only [Rat.cast_div, Rat.cast_ofNat, Nat.cast_ofNat] at hl hw
  exact uniform_conductor_of_bounds (by norm_num only) hl hw (by norm_num only)

/-- A rational enclosure bounds the conductor coefficient at cutoff 59
by 0.118957. -/
public theorem uniform_conductor_upper59 :
    (((27 / 25 : ℝ) ^ 5 / 120) * Real.exp (-((27 / 25 : ℝ) * (21 / 8))) *
        (59 : ℝ) ^ (-(27 / 25 : ℝ)) *
        ((21 / 8 : ℝ) + Real.log 59) ^ 5) ≤
      118957 / 1000000 := by
  have hl :=
    (Analysis.rationalLogIntervalCheck_sound
        (show Analysis.rationalLogIntervalCheck 59 7 48 0 (407753748 / 100000000) = true by
          decide +kernel)).2
  have hw :=
    (AnalyticNumberTheory.Arithmetic.rationalPowerIntervalCheck_sound
        (show
          AnalyticNumberTheory.Arithmetic.rationalPowerIntervalCheck 59 0 (12231504 / 1000000000) 27
              25 =
            true
          by decide +kernel)).2
  norm_num only [Rat.cast_div, Rat.cast_ofNat, Nat.cast_ofNat] at hl hw
  exact uniform_conductor_of_bounds (by norm_num only) hl hw (by norm_num only)

/-- A rational enclosure bounds the conductor coefficient at cutoff 66
by 0.114506. -/
public theorem uniform_conductor_upper66 :
    (((27 / 25 : ℝ) ^ 5 / 120) * Real.exp (-((27 / 25 : ℝ) * (21 / 8))) *
        (66 : ℝ) ^ (-(27 / 25 : ℝ)) *
        ((21 / 8 : ℝ) + Real.log 66) ^ 5) ≤
      114506 / 1000000 := by
  have hl :=
    (Analysis.rationalLogIntervalCheck_sound
        (show Analysis.rationalLogIntervalCheck 66 7 48 0 (418965478 / 100000000) = true by
          decide +kernel)).2
  have hw :=
    (AnalyticNumberTheory.Arithmetic.rationalPowerIntervalCheck_sound
        (show
          AnalyticNumberTheory.Arithmetic.rationalPowerIntervalCheck 66 0 (10836588 / 1000000000) 27
              25 =
            true
          by decide +kernel)).2
  norm_num only [Rat.cast_div, Rat.cast_ofNat, Nat.cast_ofNat] at hl hw
  exact uniform_conductor_of_bounds (by norm_num only) hl hw (by norm_num only)

/-- A rational enclosure bounds the conductor coefficient at cutoff 72
by 0.111062. -/
public theorem uniform_conductor_upper72 :
    (((27 / 25 : ℝ) ^ 5 / 120) * Real.exp (-((27 / 25 : ℝ) * (21 / 8))) *
        (72 : ℝ) ^ (-(27 / 25 : ℝ)) *
        ((21 / 8 : ℝ) + Real.log 72) ^ 5) ≤
      111062 / 1000000 := by
  have hl :=
    (Analysis.rationalLogIntervalCheck_sound
        (show Analysis.rationalLogIntervalCheck 72 7 48 0 (427666615 / 100000000) = true by
          decide +kernel)).2
  have hw :=
    (AnalyticNumberTheory.Arithmetic.rationalPowerIntervalCheck_sound
        (show
          AnalyticNumberTheory.Arithmetic.rationalPowerIntervalCheck 72 0 (9864633 / 1000000000) 27
              25 =
            true
          by decide +kernel)).2
  norm_num only [Rat.cast_div, Rat.cast_ofNat, Nat.cast_ofNat] at hl hw
  exact uniform_conductor_of_bounds (by norm_num only) hl hw (by norm_num only)

/-- A rational enclosure bounds the conductor coefficient at cutoff 82
by 0.105951. -/
public theorem uniform_conductor_upper82 :
    (((27 / 25 : ℝ) ^ 5 / 120) * Real.exp (-((27 / 25 : ℝ) * (21 / 8))) *
        (82 : ℝ) ^ (-(27 / 25 : ℝ)) *
        ((21 / 8 : ℝ) + Real.log 82) ^ 5) ≤
      105951 / 1000000 := by
  have hl :=
    (Analysis.rationalLogIntervalCheck_sound
        (show Analysis.rationalLogIntervalCheck 82 7 48 0 (440671928 / 100000000) = true by
          decide +kernel)).2
  have hw :=
    (AnalyticNumberTheory.Arithmetic.rationalPowerIntervalCheck_sound
        (show
          AnalyticNumberTheory.Arithmetic.rationalPowerIntervalCheck 82 0 (8571978 / 1000000000) 27
              25 =
            true
          by decide +kernel)).2
  norm_num only [Rat.cast_div, Rat.cast_ofNat, Nat.cast_ofNat] at hl hw
  exact uniform_conductor_of_bounds (by norm_num only) hl hw (by norm_num only)

/-- A rational enclosure bounds the conductor coefficient at cutoff 96
by 0.099841. -/
public theorem uniform_conductor_upper96 :
    (((27 / 25 : ℝ) ^ 5 / 120) * Real.exp (-((27 / 25 : ℝ) * (21 / 8))) *
        (96 : ℝ) ^ (-(27 / 25 : ℝ)) *
        ((21 / 8 : ℝ) + Real.log 96) ^ 5) ≤
      99841 / 1000000 := by
  have hl :=
    (Analysis.rationalLogIntervalCheck_sound
        (show Analysis.rationalLogIntervalCheck 96 7 48 0 (456434823 / 100000000) = true by
          decide +kernel)).2
  have hw :=
    (AnalyticNumberTheory.Arithmetic.rationalPowerIntervalCheck_sound
        (show
          AnalyticNumberTheory.Arithmetic.rationalPowerIntervalCheck 96 0 (7230147 / 1000000000) 27
              25 =
            true
          by decide +kernel)).2
  norm_num only [Rat.cast_div, Rat.cast_ofNat, Nat.cast_ofNat] at hl hw
  exact uniform_conductor_of_bounds (by norm_num only) hl hw (by norm_num only)

end PseudoPrime.PrimeTestBounds.MillerRabin
