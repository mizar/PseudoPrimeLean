/-
Copyright (c) 2026 Mizar. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mizar
-/

module

public import PseudoPrime.PrimeTestBounds.MillerRabin.QuarterReflectedMoments
import PseudoPrime.Analysis.LogTaylorBounds
import PseudoPrime.AnalyticNumberTheory.Arithmetic.TruncatedEulerCertificates3

/-! # Reflected Euler upper inputs for the next two uniform cells -/

namespace PseudoPrime.PrimeTestBounds.MillerRabin

/-- Certify the shared exponential factor to enough precision for cutoff 46. -/
private theorem exp_factor_upper :
    Real.exp (-((27 / 25 : ℝ) * (21 / 8))) ≤ 117437053 / 2000000000 := by
  have h :=
    (Analysis.rationalLogIntervalCheck_sound
        (show Analysis.rationalLogIntervalCheck (2000000000 / 117437053) 5 32 0 (567 / 200) = true
          by decide +kernel)).2
  norm_num only [Rat.cast_div, Rat.cast_ofNat] at h
  have hx := Real.exp_le_exp.mpr (neg_le_neg h)
  rw [Real.exp_neg (Real.log (2000000000 / 117437053)),
    Real.exp_log (by norm_num only : (0 : ℝ) < 2000000000 / 117437053)] at hx
  norm_num only at hx ⊢
  exact hx

/-- Upper bounds on the inverse power and shifted logarithm control the
reflected Euler estimate once the six moment inequalities are supplied. -/
public theorem uniform_reflected_of_bounds {x W Z H : ℝ} (hx : 1 ≤ x)
    (hw : x ^ (-(27 / 25 : ℝ)) ≤ W) (hz : (21 / 8 : ℝ) + Real.log x ≤ Z) (hm : QuarterMomentBounds)
    (hH : (27 / 25 : ℝ) ^ 5 / 120 * (117437053 / 2000000000) * W * quarterMomentPolynomial Z ≤ H) :
    refinedReflectedEuler (1 : DirichletCharacter ℂ 1) x ≤ H := by
  have h0 := add_nonneg (by norm_num only : (0 : ℝ) ≤ 21 / 8) (Real.log_nonneg hx)
  have hx0 := Real.rpow_nonneg (zero_le_one.trans hx) (-(27 / 25 : ℝ))
  have he :=
    mul_le_mul_of_nonneg_left exp_factor_upper
      (by norm_num only : (0 : ℝ) ≤ (27 / 25 : ℝ) ^ 5 / 120)
  have hs := mul_le_mul he hw hx0 (by norm_num only)
  have hm0 : 0 ≤ quarterMomentPolynomial ((21 / 8 : ℝ) + Real.log x) := by
    dsimp only [quarterMomentPolynomial]
    positivity
  have hc :=
    mul_le_mul hs (quarter_moment_polynomial_le h0 hz) hm0
      (mul_nonneg (by norm_num only) (hx0.trans hw))
  exact (quarter_reflected_of_moments hx hm).trans (hc.trans hH)

/-- The six moment bounds imply the stated reflected Euler upper bound at cutoff 46. -/
public theorem uniform_reflected_upper46 (hm : QuarterMomentBounds) :
    refinedReflectedEuler (1 : DirichletCharacter ℂ 1) 46 ≤ 12079 / 10000 := by
  have hl :=
    (Analysis.rationalLogIntervalCheck_sound
        (show Analysis.rationalLogIntervalCheck 46 6 32 0 (3828642 / 1000000) = true by
          decide +kernel)).2
  have hp :=
    (AnalyticNumberTheory.Arithmetic.rationalPowerIntervalCheck_sound
        (show
          AnalyticNumberTheory.Arithmetic.rationalPowerIntervalCheck 46 0 (160037421 / 10000000000)
              27 25 =
            true
          by decide +kernel)).2
  norm_num only [Rat.cast_div, Rat.cast_ofNat, Nat.cast_ofNat] at hl hp
  exact
    uniform_reflected_of_bounds (by norm_num only) hp
      (show (21 / 8 : ℝ) + Real.log 46 ≤ 6453642 / 1000000 by linarith only [hl]) hm
      (by norm_num only [quarterMomentPolynomial])

/-- The six moment bounds imply the stated reflected Euler upper bound at cutoff 52. -/
public theorem uniform_reflected_upper52 (hm : QuarterMomentBounds) :
    refinedReflectedEuler (1 : DirichletCharacter ℂ 1) 52 ≤ 1119 / 1000 := by
  have hl :=
    (Analysis.rationalLogIntervalCheck_sound
        (show Analysis.rationalLogIntervalCheck 52 6 32 0 (3951244 / 1000000) = true by
          decide +kernel)).2
  have hp :=
    (AnalyticNumberTheory.Arithmetic.rationalPowerIntervalCheck_sound
        (show
          AnalyticNumberTheory.Arithmetic.rationalPowerIntervalCheck 52 0 (140189792 / 10000000000)
              27 25 =
            true
          by decide +kernel)).2
  norm_num only [Rat.cast_div, Rat.cast_ofNat, Nat.cast_ofNat] at hl hp
  exact
    uniform_reflected_of_bounds (by norm_num only) hp
      (show (21 / 8 : ℝ) + Real.log 52 ≤ 6576244 / 1000000 by linarith only [hl]) hm
      (by norm_num only [quarterMomentPolynomial])

/-- The six moment bounds imply the stated reflected Euler upper bound at cutoff 56. -/
public theorem uniform_reflected_upper56 (hm : QuarterMomentBounds) :
    refinedReflectedEuler (1 : DirichletCharacter ℂ 1) 56 ≤ 107 / 100 := by
  have hl :=
    (Analysis.rationalLogIntervalCheck_sound
        (show Analysis.rationalLogIntervalCheck 56 6 32 0 (4025352 / 1000000) = true by
          decide +kernel)).2
  have hp :=
    (AnalyticNumberTheory.Arithmetic.rationalPowerIntervalCheck_sound
        (show
          AnalyticNumberTheory.Arithmetic.rationalPowerIntervalCheck 56 0 (129406751 / 10000000000)
              27 25 =
            true
          by decide +kernel)).2
  norm_num only [Rat.cast_div, Rat.cast_ofNat, Nat.cast_ofNat] at hl hp
  exact
    uniform_reflected_of_bounds (by norm_num only) hp
      (show (21 / 8 : ℝ) + Real.log 56 ≤ 6650352 / 1000000 by linarith only [hl]) hm
      (by norm_num only [quarterMomentPolynomial])

/-- The six moment bounds imply the stated reflected Euler upper bound at cutoff 59. -/
public theorem uniform_reflected_upper59 (hm : QuarterMomentBounds) :
    refinedReflectedEuler (1 : DirichletCharacter ℂ 1) 59 ≤ 1036 / 1000 := by
  have hl :=
    (Analysis.rationalLogIntervalCheck_sound
        (show Analysis.rationalLogIntervalCheck 59 6 32 0 (4077538 / 1000000) = true by
          decide +kernel)).2
  have hp :=
    (AnalyticNumberTheory.Arithmetic.rationalPowerIntervalCheck_sound
        (show
          AnalyticNumberTheory.Arithmetic.rationalPowerIntervalCheck 59 0 (122315031 / 10000000000)
              27 25 =
            true
          by decide +kernel)).2
  norm_num only [Rat.cast_div, Rat.cast_ofNat, Nat.cast_ofNat] at hl hp
  exact
    uniform_reflected_of_bounds (by norm_num only) hp
      (show (21 / 8 : ℝ) + Real.log 59 ≤ 6702538 / 1000000 by linarith only [hl]) hm
      (by norm_num only [quarterMomentPolynomial])

/-- The six moment bounds imply the stated reflected Euler upper bound at cutoff 66. -/
public theorem uniform_reflected_upper66 (hm : QuarterMomentBounds) :
    refinedReflectedEuler (1 : DirichletCharacter ℂ 1) 66 ≤ 9632 / 10000 := by
  have hl :=
    (Analysis.rationalLogIntervalCheck_sound
        (show Analysis.rationalLogIntervalCheck 66 7 32 0 (4189655 / 1000000) = true by
          decide +kernel)).2
  have hp :=
    (AnalyticNumberTheory.Arithmetic.rationalPowerIntervalCheck_sound
        (show
          AnalyticNumberTheory.Arithmetic.rationalPowerIntervalCheck 66 0 (108365877 / 10000000000)
              27 25 =
            true
          by decide +kernel)).2
  norm_num only [Rat.cast_div, Rat.cast_ofNat, Nat.cast_ofNat] at hl hp
  exact
    uniform_reflected_of_bounds (by norm_num only) hp
      (show (21 / 8 : ℝ) + Real.log 66 ≤ 6814655 / 1000000 by linarith only [hl]) hm
      (by norm_num only [quarterMomentPolynomial])

/-- The six moment bounds imply the stated reflected Euler upper bound at cutoff 72. -/
public theorem uniform_reflected_upper72 (hm : QuarterMomentBounds) :
    refinedReflectedEuler (1 : DirichletCharacter ℂ 1) 72 ≤ 9115 / 10000 := by
  have hl :=
    (Analysis.rationalLogIntervalCheck_sound
        (show Analysis.rationalLogIntervalCheck 72 7 32 0 (4276667 / 1000000) = true by
          decide +kernel)).2
  have hp :=
    (AnalyticNumberTheory.Arithmetic.rationalPowerIntervalCheck_sound
        (show
          AnalyticNumberTheory.Arithmetic.rationalPowerIntervalCheck 72 0 (98646324 / 10000000000)
              27 25 =
            true
          by decide +kernel)).2
  norm_num only [Rat.cast_div, Rat.cast_ofNat, Nat.cast_ofNat] at hl hp
  exact
    uniform_reflected_of_bounds (by norm_num only) hp
      (show (21 / 8 : ℝ) + Real.log 72 ≤ 6901667 / 1000000 by linarith only [hl]) hm
      (by norm_num only [quarterMomentPolynomial])

/-- The six moment bounds imply the stated reflected Euler upper bound at cutoff 82. -/
public theorem uniform_reflected_upper82 (hm : QuarterMomentBounds) :
    refinedReflectedEuler (1 : DirichletCharacter ℂ 1) 82 ≤ 839 / 1000 := by
  have hl :=
    (Analysis.rationalLogIntervalCheck_sound
        (show Analysis.rationalLogIntervalCheck 82 7 32 0 (4406720 / 1000000) = true by
          decide +kernel)).2
  have hp :=
    (AnalyticNumberTheory.Arithmetic.rationalPowerIntervalCheck_sound
        (show
          AnalyticNumberTheory.Arithmetic.rationalPowerIntervalCheck 82 0 (85719779 / 10000000000)
              27 25 =
            true
          by decide +kernel)).2
  norm_num only [Rat.cast_div, Rat.cast_ofNat, Nat.cast_ofNat] at hl hp
  exact
    uniform_reflected_of_bounds (by norm_num only) hp
      (show (21 / 8 : ℝ) + Real.log 82 ≤ 7031720 / 1000000 by linarith only [hl]) hm
      (by norm_num only [quarterMomentPolynomial])

/-- The six moment bounds imply the stated reflected Euler upper bound at cutoff 96. -/
public theorem uniform_reflected_upper96 (hm : QuarterMomentBounds) :
    refinedReflectedEuler (1 : DirichletCharacter ℂ 1) 96 ≤ 7584 / 10000 := by
  have hl :=
    (Analysis.rationalLogIntervalCheck_sound
        (show Analysis.rationalLogIntervalCheck 96 7 32 0 (4564349 / 1000000) = true by
          decide +kernel)).2
  have hp :=
    (AnalyticNumberTheory.Arithmetic.rationalPowerIntervalCheck_sound
        (show
          AnalyticNumberTheory.Arithmetic.rationalPowerIntervalCheck 96 0 (72301461 / 10000000000)
              27 25 =
            true
          by decide +kernel)).2
  norm_num only [Rat.cast_div, Rat.cast_ofNat, Nat.cast_ofNat] at hl hp
  exact
    uniform_reflected_of_bounds (by norm_num only) hp
      (show (21 / 8 : ℝ) + Real.log 96 ≤ 7189349 / 1000000 by linarith only [hl]) hm
      (by norm_num only [quarterMomentPolynomial])

/-- The six moment bounds imply the stated reflected Euler upper bound at cutoff 97. -/
public theorem uniform_reflected_upper97 (hm : QuarterMomentBounds) :
    refinedReflectedEuler (1 : DirichletCharacter ℂ 1) 97 ≤ 7534 / 10000 := by
  have hl :=
    (Analysis.rationalLogIntervalCheck_sound
        (show Analysis.rationalLogIntervalCheck 97 7 32 0 (4574711 / 1000000) = true by
          decide +kernel)).2
  have hp :=
    (AnalyticNumberTheory.Arithmetic.rationalPowerIntervalCheck_sound
        (show
          AnalyticNumberTheory.Arithmetic.rationalPowerIntervalCheck 97 0 (71496788 / 10000000000)
              27 25 =
            true
          by decide +kernel)).2
  norm_num only [Rat.cast_div, Rat.cast_ofNat, Nat.cast_ofNat] at hl hp
  exact
    uniform_reflected_of_bounds (by norm_num only) hp
      (show (21 / 8 : ℝ) + Real.log 97 ≤ 7199711 / 1000000 by linarith only [hl]) hm
      (by norm_num only [quarterMomentPolynomial])

/-- The six moment bounds imply the stated reflected Euler upper bound at cutoff 109. -/
public theorem uniform_reflected_upper109 (hm : QuarterMomentBounds) :
    refinedReflectedEuler (1 : DirichletCharacter ℂ 1) 109 ≤ 7 / 10 := by
  have hl :=
    (Analysis.rationalLogIntervalCheck_sound
        (show Analysis.rationalLogIntervalCheck 109 7 32 0 (4691348 / 1000000) = true by
          decide +kernel)).2
  have hp :=
    (AnalyticNumberTheory.Arithmetic.rationalPowerIntervalCheck_sound
        (show
          AnalyticNumberTheory.Arithmetic.rationalPowerIntervalCheck 109 0 (63034656 / 10000000000)
              27 25 =
            true
          by decide +kernel)).2
  norm_num only [Rat.cast_div, Rat.cast_ofNat, Nat.cast_ofNat] at hl hp
  exact
    uniform_reflected_of_bounds (by norm_num only) hp
      (show (21 / 8 : ℝ) + Real.log 109 ≤ 7316348 / 1000000 by linarith only [hl]) hm
      (by norm_num only [quarterMomentPolynomial])

/-- The six moment bounds imply the reflected Euler upper bound at cutoff 136. -/
public theorem uniform_reflected_upper136 (hm : QuarterMomentBounds) :
    refinedReflectedEuler (1 : DirichletCharacter ℂ 1) 136 ≤ 6051 / 10000 := by
  have hl :=
    (Analysis.rationalLogIntervalCheck_sound
        (show Analysis.rationalLogIntervalCheck 136 7 48 0 (4912655 / 1000000) = true by
          decide +kernel)).2
  have hp :=
    (AnalyticNumberTheory.Arithmetic.rationalPowerIntervalCheck_sound
        (show
          AnalyticNumberTheory.Arithmetic.rationalPowerIntervalCheck 136 0 (49633852 / 10000000000)
              27 25 =
            true
          by decide +kernel)).2
  norm_num only [Rat.cast_div, Rat.cast_ofNat, Nat.cast_ofNat] at hl hp
  exact
    uniform_reflected_of_bounds (by norm_num only) hp
      (show (21 / 8 : ℝ) + Real.log 136 ≤ 7537655 / 1000000 by linarith only [hl]) hm
      (by norm_num only [quarterMomentPolynomial])

end PseudoPrime.PrimeTestBounds.MillerRabin
