/-
Copyright (c) 2026 Mizar. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mizar
-/

module

public import PseudoPrime.PrimeTestBounds.MillerRabin.UniformConductorBounds
import PseudoPrime.AnalyticNumberTheory.Arithmetic.TruncatedEulerCertificates3

/-! # Conductor coefficients for cutoffs 243 through 411 -/

namespace PseudoPrime.PrimeTestBounds.MillerRabin

/-- The checked conductor coefficient at cutoff 243 is at most 0.067224. -/
public theorem uniform_conductor_upper243 :
    (((27 / 25 : ℝ) ^ 5 / 120) * Real.exp (-((27 / 25 : ℝ) * (21 / 8))) *
        (243 : ℝ) ^ (-(27 / 25 : ℝ)) *
        ((21 / 8 : ℝ) + Real.log 243) ^ 5) ≤
      67224 / 1000000 := by
  have hl :=
    (Analysis.rationalLogIntervalCheck_sound
        (show Analysis.rationalLogIntervalCheck 243 8 48 0 (549306148 / 100000000) = true by
          decide +kernel)).2
  have hw :=
    (AnalyticNumberTheory.Arithmetic.rationalPowerIntervalCheck_sound
        (show
          AnalyticNumberTheory.Arithmetic.rationalPowerIntervalCheck 243 0 (2651828 / 1000000000) 27
              25 =
            true
          by decide +kernel)).2
  norm_num only [Rat.cast_div, Rat.cast_ofNat, Nat.cast_ofNat] at hl hw
  exact uniform_conductor_of_bounds (by norm_num only) hl hw (by norm_num only)

/-- The checked conductor coefficient at cutoff 292 is at most 0.061653. -/
public theorem uniform_conductor_upper292 :
    (((27 / 25 : ℝ) ^ 5 / 120) * Real.exp (-((27 / 25 : ℝ) * (21 / 8))) *
        (292 : ℝ) ^ (-(27 / 25 : ℝ)) *
        ((21 / 8 : ℝ) + Real.log 292) ^ 5) ≤
      61653 / 1000000 := by
  have hl :=
    (Analysis.rationalLogIntervalCheck_sound
        (show Analysis.rationalLogIntervalCheck 292 8 48 0 (567675384 / 100000000) = true by
          decide +kernel)).2
  have hw :=
    (AnalyticNumberTheory.Arithmetic.rationalPowerIntervalCheck_sound
        (show
          AnalyticNumberTheory.Arithmetic.rationalPowerIntervalCheck 292 0 (2174636 / 1000000000) 27
              25 =
            true
          by decide +kernel)).2
  norm_num only [Rat.cast_div, Rat.cast_ofNat, Nat.cast_ofNat] at hl hw
  exact uniform_conductor_of_bounds (by norm_num only) hl hw (by norm_num only)

/-- The checked conductor coefficient at cutoff 328 is at most 0.058294. -/
public theorem uniform_conductor_upper328 :
    (((27 / 25 : ℝ) ^ 5 / 120) * Real.exp (-((27 / 25 : ℝ) * (21 / 8))) *
        (328 : ℝ) ^ (-(27 / 25 : ℝ)) *
        ((21 / 8 : ℝ) + Real.log 328) ^ 5) ≤
      58294 / 1000000 := by
  have hl :=
    (Analysis.rationalLogIntervalCheck_sound
        (show Analysis.rationalLogIntervalCheck 328 8 48 0 (579301364 / 100000000) = true by
          decide +kernel)).2
  have hw :=
    (AnalyticNumberTheory.Arithmetic.rationalPowerIntervalCheck_sound
        (show
          AnalyticNumberTheory.Arithmetic.rationalPowerIntervalCheck 328 0 (1918034 / 1000000000) 27
              25 =
            true
          by decide +kernel)).2
  norm_num only [Rat.cast_div, Rat.cast_ofNat, Nat.cast_ofNat] at hl hw
  exact uniform_conductor_of_bounds (by norm_num only) hl hw (by norm_num only)

/-- The checked conductor coefficient at cutoff 350 is at most 0.056475. -/
public theorem uniform_conductor_upper350 :
    (((27 / 25 : ℝ) ^ 5 / 120) * Real.exp (-((27 / 25 : ℝ) * (21 / 8))) *
        (350 : ℝ) ^ (-(27 / 25 : ℝ)) *
        ((21 / 8 : ℝ) + Real.log 350) ^ 5) ≤
      56475 / 1000000 := by
  have hl :=
    (Analysis.rationalLogIntervalCheck_sound
        (show Analysis.rationalLogIntervalCheck 350 8 48 0 (585793319 / 100000000) = true by
          decide +kernel)).2
  have hw :=
    (AnalyticNumberTheory.Arithmetic.rationalPowerIntervalCheck_sound
        (show
          AnalyticNumberTheory.Arithmetic.rationalPowerIntervalCheck 350 0 (1788161 / 1000000000) 27
              25 =
            true
          by decide +kernel)).2
  norm_num only [Rat.cast_div, Rat.cast_ofNat, Nat.cast_ofNat] at hl hw
  exact uniform_conductor_of_bounds (by norm_num only) hl hw (by norm_num only)

/-- The checked conductor coefficient at cutoff 378 is at most 0.054371. -/
public theorem uniform_conductor_upper378 :
    (((27 / 25 : ℝ) ^ 5 / 120) * Real.exp (-((27 / 25 : ℝ) * (21 / 8))) *
        (378 : ℝ) ^ (-(27 / 25 : ℝ)) *
        ((21 / 8 : ℝ) + Real.log 378) ^ 5) ≤
      54371 / 1000000 := by
  have hl :=
    (Analysis.rationalLogIntervalCheck_sound
        (show Analysis.rationalLogIntervalCheck 378 9 48 0 (593489423 / 100000000) = true by
          decide +kernel)).2
  have hw :=
    (AnalyticNumberTheory.Arithmetic.rationalPowerIntervalCheck_sound
        (show
          AnalyticNumberTheory.Arithmetic.rationalPowerIntervalCheck 378 0 (1645542 / 1000000000) 27
              25 =
            true
          by decide +kernel)).2
  norm_num only [Rat.cast_div, Rat.cast_ofNat, Nat.cast_ofNat] at hl hw
  exact uniform_conductor_of_bounds (by norm_num only) hl hw (by norm_num only)

/-- The checked conductor coefficient at cutoff 411 is at most 0.052148. -/
public theorem uniform_conductor_upper411 :
    (((27 / 25 : ℝ) ^ 5 / 120) * Real.exp (-((27 / 25 : ℝ) * (21 / 8))) *
        (411 : ℝ) ^ (-(27 / 25 : ℝ)) *
        ((21 / 8 : ℝ) + Real.log 411) ^ 5) ≤
      52148 / 1000000 := by
  have hl :=
    (Analysis.rationalLogIntervalCheck_sound
        (show Analysis.rationalLogIntervalCheck 411 9 48 0 (601859325 / 100000000) = true by
          decide +kernel)).2
  have hw :=
    (AnalyticNumberTheory.Arithmetic.rationalPowerIntervalCheck_sound
        (show
          AnalyticNumberTheory.Arithmetic.rationalPowerIntervalCheck 411 0 (1503318 / 1000000000) 27
              25 =
            true
          by decide +kernel)).2
  norm_num only [Rat.cast_div, Rat.cast_ofNat, Nat.cast_ofNat] at hl hw
  exact uniform_conductor_of_bounds (by norm_num only) hl hw (by norm_num only)

/-- The conductor coefficient for cutoff 499 has this certified upper bound. -/
public theorem uniform_conductor_upper499 :
    (((27 / 25 : ℝ) ^ 5 / 120) * Real.exp (-((27 / 25 : ℝ) * (21 / 8))) *
        (499 : ℝ) ^ (-(27 / 25 : ℝ)) *
        ((21 / 8 : ℝ) + Real.log 499) ^ 5) ≤
      47254 / 1000000 := by
  have hl :=
    (Analysis.rationalLogIntervalCheck_sound
        (show Analysis.rationalLogIntervalCheck 499 10 48 0 (621260612 / 100000000) = true by
          decide +kernel)).2
  have hw :=
    (AnalyticNumberTheory.Arithmetic.rationalPowerIntervalCheck_sound
        (show
          AnalyticNumberTheory.Arithmetic.rationalPowerIntervalCheck 499 0 (1219134 / 1000000000) 27
              25 =
            true
          by decide +kernel)).2
  norm_num only [Rat.cast_div, Rat.cast_ofNat, Nat.cast_ofNat] at hl hw
  exact uniform_conductor_of_bounds (by norm_num only) hl hw (by norm_num only)

/-- The conductor coefficient for cutoff 598 has this certified upper bound. -/
public theorem uniform_conductor_upper598 :
    (((27 / 25 : ℝ) ^ 5 / 120) * Real.exp (-((27 / 25 : ℝ) * (21 / 8))) *
        (598 : ℝ) ^ (-(27 / 25 : ℝ)) *
        ((21 / 8 : ℝ) + Real.log 598) ^ 5) ≤
      43010 / 1000000 := by
  have hl :=
    (Analysis.rationalLogIntervalCheck_sound
        (show Analysis.rationalLogIntervalCheck 598 10 48 0 (639359078 / 100000000) = true by
          decide +kernel)).2
  have hw :=
    (AnalyticNumberTheory.Arithmetic.rationalPowerIntervalCheck_sound
        (show
          AnalyticNumberTheory.Arithmetic.rationalPowerIntervalCheck 598 0 (1002681 / 1000000000) 27
              25 =
            true
          by decide +kernel)).2
  norm_num only [Rat.cast_div, Rat.cast_ofNat, Nat.cast_ofNat] at hl hw
  exact uniform_conductor_of_bounds (by norm_num only) hl hw (by norm_num only)

end PseudoPrime.PrimeTestBounds.MillerRabin
