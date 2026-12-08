/-
Copyright (c) 2026 Mizar. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mizar
-/

module

public import PseudoPrime.PrimeTestBounds.MillerRabin.UniformReflectedUpperSmall
import PseudoPrime.AnalyticNumberTheory.Arithmetic.TruncatedEulerCertificates3
import PseudoPrime.Analysis.LogTaylorBounds

/-! # Reflected Euler upper inputs for finite cutoffs from 136 to 598 -/

namespace PseudoPrime.PrimeTestBounds.MillerRabin

/-- The six moment bounds give the reflected Euler upper input at cutoff 141. -/
public theorem uniform_reflected_upper141 (hm : QuarterMomentBounds) :
    refinedReflectedEuler (1 : DirichletCharacter ℂ 1) 141 ≤ 5920 / 10000 := by
  have hl :=
    (Analysis.rationalLogIntervalCheck_sound
        (show Analysis.rationalLogIntervalCheck 141 8 32 0 (494875990 / 100000000) = true by
          decide +kernel)).2
  have hp :=
    (AnalyticNumberTheory.Arithmetic.rationalPowerIntervalCheck_sound
        (show
          AnalyticNumberTheory.Arithmetic.rationalPowerIntervalCheck 141 0 (47735707 / 10000000000)
              27 25 =
            true
          by decide +kernel)).2
  norm_num only [Rat.cast_div, Rat.cast_ofNat, Nat.cast_ofNat] at hl hp
  exact
    uniform_reflected_of_bounds (by norm_num only) hp (add_le_add_right hl (21 / 8 : ℝ)) hm
      (by norm_num only [quarterMomentPolynomial])

/-- The six moment bounds give the reflected Euler upper input at cutoff 184. -/
public theorem uniform_reflected_upper184 (hm : QuarterMomentBounds) :
    refinedReflectedEuler (1 : DirichletCharacter ℂ 1) 184 ≤ 4970 / 10000 := by
  have hl :=
    (Analysis.rationalLogIntervalCheck_sound
        (show Analysis.rationalLogIntervalCheck 184 8 32 0 (521493576 / 100000000) = true by
          decide +kernel)).2
  have hp :=
    (AnalyticNumberTheory.Arithmetic.rationalPowerIntervalCheck_sound
        (show
          AnalyticNumberTheory.Arithmetic.rationalPowerIntervalCheck 184 0 (35809376 / 10000000000)
              27 25 =
            true
          by decide +kernel)).2
  norm_num only [Rat.cast_div, Rat.cast_ofNat, Nat.cast_ofNat] at hl hp
  exact
    uniform_reflected_of_bounds (by norm_num only) hp (add_le_add_right hl (21 / 8 : ℝ)) hm
      (by norm_num only [quarterMomentPolynomial])

/-- The six moment bounds give the reflected Euler upper input at cutoff 243. -/
public theorem uniform_reflected_upper243 (hm : QuarterMomentBounds) :
    refinedReflectedEuler (1 : DirichletCharacter ℂ 1) 243 ≤ 4123 / 10000 := by
  have hl :=
    (Analysis.rationalLogIntervalCheck_sound
        (show Analysis.rationalLogIntervalCheck 243 8 32 0 (549306145 / 100000000) = true by
          decide +kernel)).2
  have hp :=
    (AnalyticNumberTheory.Arithmetic.rationalPowerIntervalCheck_sound
        (show
          AnalyticNumberTheory.Arithmetic.rationalPowerIntervalCheck 243 0 (26518273 / 10000000000)
              27 25 =
            true
          by decide +kernel)).2
  norm_num only [Rat.cast_div, Rat.cast_ofNat, Nat.cast_ofNat] at hl hp
  exact
    uniform_reflected_of_bounds (by norm_num only) hp (add_le_add_right hl (21 / 8 : ℝ)) hm
      (by norm_num only [quarterMomentPolynomial])

/-- The six moment bounds give the reflected Euler upper input at cutoff 292. -/
public theorem uniform_reflected_upper292 (hm : QuarterMomentBounds) :
    refinedReflectedEuler (1 : DirichletCharacter ℂ 1) 292 ≤ 3645 / 10000 := by
  have hl :=
    (Analysis.rationalLogIntervalCheck_sound
        (show Analysis.rationalLogIntervalCheck 292 9 32 0 (567675381 / 100000000) = true by
          decide +kernel)).2
  have hp :=
    (AnalyticNumberTheory.Arithmetic.rationalPowerIntervalCheck_sound
        (show
          AnalyticNumberTheory.Arithmetic.rationalPowerIntervalCheck 292 0 (21746358 / 10000000000)
              27 25 =
            true
          by decide +kernel)).2
  norm_num only [Rat.cast_div, Rat.cast_ofNat, Nat.cast_ofNat] at hl hp
  exact
    uniform_reflected_of_bounds (by norm_num only) hp (add_le_add_right hl (21 / 8 : ℝ)) hm
      (by norm_num only [quarterMomentPolynomial])

/-- The six moment bounds give the reflected Euler upper input at cutoff 328. -/
public theorem uniform_reflected_upper328 (hm : QuarterMomentBounds) :
    refinedReflectedEuler (1 : DirichletCharacter ℂ 1) 328 ≤ 3370 / 10000 := by
  have hl :=
    (Analysis.rationalLogIntervalCheck_sound
        (show Analysis.rationalLogIntervalCheck 328 8 48 0 (289650681 / 50000000) = true by
          decide +kernel)).2
  have hp :=
    (AnalyticNumberTheory.Arithmetic.rationalPowerIntervalCheck_sound
        (show
          AnalyticNumberTheory.Arithmetic.rationalPowerIntervalCheck 328 0 (19180338 / 10000000000)
              27 25 =
            true
          by decide +kernel)).2
  norm_num only [Rat.cast_div, Rat.cast_ofNat, Nat.cast_ofNat] at hl hp
  exact
    uniform_reflected_of_bounds (by norm_num only) hp (add_le_add_right hl (21 / 8 : ℝ)) hm
      (by norm_num only [quarterMomentPolynomial])

/-- The six moment bounds give the reflected Euler upper input at cutoff 350. -/
public theorem uniform_reflected_upper350 (hm : QuarterMomentBounds) :
    refinedReflectedEuler (1 : DirichletCharacter ℂ 1) 350 ≤ 3225 / 10000 := by
  have hl :=
    (Analysis.rationalLogIntervalCheck_sound
        (show Analysis.rationalLogIntervalCheck 350 9 32 0 (585793316 / 100000000) = true by
          decide +kernel)).2
  have hp :=
    (AnalyticNumberTheory.Arithmetic.rationalPowerIntervalCheck_sound
        (show
          AnalyticNumberTheory.Arithmetic.rationalPowerIntervalCheck 350 0 (17881606 / 10000000000)
              27 25 =
            true
          by decide +kernel)).2
  norm_num only [Rat.cast_div, Rat.cast_ofNat, Nat.cast_ofNat] at hl hp
  exact
    uniform_reflected_of_bounds (by norm_num only) hp (add_le_add_right hl (21 / 8 : ℝ)) hm
      (by norm_num only [quarterMomentPolynomial])

/-- The six moment bounds give the reflected Euler upper input at cutoff 378. -/
public theorem uniform_reflected_upper378 (hm : QuarterMomentBounds) :
    refinedReflectedEuler (1 : DirichletCharacter ℂ 1) 378 ≤ 3060 / 10000 := by
  have hl :=
    (Analysis.rationalLogIntervalCheck_sound
        (show Analysis.rationalLogIntervalCheck 378 9 32 0 (593489420 / 100000000) = true by
          decide +kernel)).2
  have hp :=
    (AnalyticNumberTheory.Arithmetic.rationalPowerIntervalCheck_sound
        (show
          AnalyticNumberTheory.Arithmetic.rationalPowerIntervalCheck 378 0 (16455416 / 10000000000)
              27 25 =
            true
          by decide +kernel)).2
  norm_num only [Rat.cast_div, Rat.cast_ofNat, Nat.cast_ofNat] at hl hp
  exact
    uniform_reflected_of_bounds (by norm_num only) hp (add_le_add_right hl (21 / 8 : ℝ)) hm
      (by norm_num only [quarterMomentPolynomial])

/-- The six moment bounds give the reflected Euler upper input at cutoff 411. -/
public theorem uniform_reflected_upper411 (hm : QuarterMomentBounds) :
    refinedReflectedEuler (1 : DirichletCharacter ℂ 1) 411 ≤ 2891 / 10000 := by
  have hl :=
    (Analysis.rationalLogIntervalCheck_sound
        (show Analysis.rationalLogIntervalCheck 411 9 32 0 (601859322 / 100000000) = true by
          decide +kernel)).2
  have hp :=
    (AnalyticNumberTheory.Arithmetic.rationalPowerIntervalCheck_sound
        (show
          AnalyticNumberTheory.Arithmetic.rationalPowerIntervalCheck 411 0 (15033180 / 10000000000)
              27 25 =
            true
          by decide +kernel)).2
  norm_num only [Rat.cast_div, Rat.cast_ofNat, Nat.cast_ofNat] at hl hp
  exact
    uniform_reflected_of_bounds (by norm_num only) hp (add_le_add_right hl (21 / 8 : ℝ)) hm
      (by norm_num only [quarterMomentPolynomial])

/-- The six moment bounds give the reflected Euler upper input at cutoff 499. -/
public theorem uniform_reflected_upper499 (hm : QuarterMomentBounds) :
    refinedReflectedEuler (1 : DirichletCharacter ℂ 1) 499 ≤ 2531 / 10000 := by
  have hl :=
    (Analysis.rationalLogIntervalCheck_sound
        (show Analysis.rationalLogIntervalCheck 499 9 32 0 (621260610 / 100000000) = true by
          decide +kernel)).2
  have hp :=
    (AnalyticNumberTheory.Arithmetic.rationalPowerIntervalCheck_sound
        (show
          AnalyticNumberTheory.Arithmetic.rationalPowerIntervalCheck 499 0 (12191340 / 10000000000)
              27 25 =
            true
          by decide +kernel)).2
  norm_num only [Rat.cast_div, Rat.cast_ofNat, Nat.cast_ofNat] at hl hp
  exact
    uniform_reflected_of_bounds (by norm_num only) hp (add_le_add_right hl (21 / 8 : ℝ)) hm
      (by norm_num only [quarterMomentPolynomial])

/-- The six moment bounds give the reflected Euler upper input at cutoff 598. -/
public theorem uniform_reflected_upper598 (hm : QuarterMomentBounds) :
    refinedReflectedEuler (1 : DirichletCharacter ℂ 1) 598 ≤ 2234 / 10000 := by
  have hl :=
    (Analysis.rationalLogIntervalCheck_sound
        (show Analysis.rationalLogIntervalCheck 598 10 32 0 (639359076 / 100000000) = true by
          decide +kernel)).2
  have hp :=
    (AnalyticNumberTheory.Arithmetic.rationalPowerIntervalCheck_sound
        (show
          AnalyticNumberTheory.Arithmetic.rationalPowerIntervalCheck 598 0 (10026809 / 10000000000)
              27 25 =
            true
          by decide +kernel)).2
  norm_num only [Rat.cast_div, Rat.cast_ofNat, Nat.cast_ofNat] at hl hp
  exact
    uniform_reflected_of_bounds (by norm_num only) hp (add_le_add_right hl (21 / 8 : ℝ)) hm
      (by norm_num only [quarterMomentPolynomial])

end PseudoPrime.PrimeTestBounds.MillerRabin
