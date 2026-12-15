/-
Copyright (c) 2026 Mizar. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mizar
-/

module

public import PseudoPrime.PrimeTestBounds.MillerRabin.QuarterReflectedMoments
import PseudoPrime.PrimeTestBounds.MillerRabin.UniformConductor40
import PseudoPrime.Analysis.LogTaylorBounds

/-! # The reflected moment bound at cutoff 40 -/

namespace PseudoPrime.PrimeTestBounds.MillerRabin

/-- The logarithm certificate bounds the shifted coordinate at cutoff 40. -/
public theorem uniform40_coord_bounds :
    (6313879 / 1000000 : ℝ) ≤ (21 / 8 : ℝ) + Real.log 40 ∧
      (21 / 8 : ℝ) + Real.log 40 ≤ 631388 / 100000 := by
  have h :=
    Analysis.rationalLogIntervalCheck_sound
      (show Analysis.rationalLogIntervalCheck 40 6 24 (3688879 / 1000000) (368888 / 100000) = true
        by decide +kernel)
  norm_num only [Rat.cast_ofNat, Rat.cast_div] at h
  exact ⟨by linarith only [h.1], by linarith only [h.2]⟩

/-- Remove the coordinate power from the conductor inequality to bound the scale. -/
private theorem scale_upper :
    (27 / 25 : ℝ) ^ 5 / 120 * Real.exp (-((27 / 25 : ℝ) * (21 / 8))) * (40 : ℝ) ^ (-(27 / 25 : ℝ)) ≤
      (134268 / 1000000) / (6313879 / 1000000) ^ 5 := by
  apply (le_div_iff₀ (by norm_num only)).mpr
  have hp :=
    pow_le_pow_left₀ (by norm_num only : (0 : ℝ) ≤ 6313879 / 1000000) uniform40_coord_bounds.1 5
  have hs :=
    mul_nonneg
      (mul_nonneg (by norm_num only : (0 : ℝ) ≤ (27 / 25 : ℝ) ^ 5 / 120)
        (Real.exp_pos (-((27 / 25 : ℝ) * (21 / 8)))).le)
      (Real.rpow_nonneg (by norm_num only : (0 : ℝ) ≤ 40) (-(27 / 25 : ℝ)))
  exact (mul_le_mul_of_nonneg_left hp hs).trans uniform_conductor_upper40

/-- The existing six reflected moment caps give the reflected input at cutoff 40. -/
public theorem uniform40_reflected (hm : QuarterMomentBounds) :
    refinedReflectedEuler (1 : DirichletCharacter ℂ 1) 40 ≤ 13173 / 10000 := by
  have h0 := (by norm_num only : (0 : ℝ) ≤ 6313879 / 1000000).trans uniform40_coord_bounds.1
  have hz := quarter_moment_polynomial_le h0 uniform40_coord_bounds.2
  have hn := quarter_moment_polynomial_nonneg h0
  have h := mul_le_mul scale_upper hz hn (by norm_num only)
  exact
    (quarter_reflected_of_moments (by norm_num only : (1 : ℝ) ≤ 40) hm).trans
      (h.trans (by norm_num only [quarterMomentPolynomial]))

end PseudoPrime.PrimeTestBounds.MillerRabin
