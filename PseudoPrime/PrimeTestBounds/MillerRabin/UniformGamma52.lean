/-
Copyright (c) 2026 Mizar. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mizar
-/

module

public import PseudoPrime.PrimeTestBounds.MillerRabin.QuarterGammaFirstNumerics
import PseudoPrime.Analysis.LogTaylorBounds

/-! # First Gamma correction at cutoff 52 -/

namespace PseudoPrime.PrimeTestBounds.MillerRabin

/-- The logarithm certificate bounds the shifted coordinate at cutoff 52. -/
private theorem coord_bounds :
    (6576243 / 1000000 : ℝ) ≤ (21 / 8 : ℝ) + Real.log 52 ∧
      (21 / 8 : ℝ) + Real.log 52 ≤ 6576244 / 1000000 := by
  have h :=
    Analysis.rationalLogIntervalCheck_sound
      (show Analysis.rationalLogIntervalCheck 52 6 24 (3951243 / 1000000) (3951244 / 1000000) = true
        by decide +kernel)
  norm_num only [Rat.cast_ofNat, Rat.cast_div] at h
  exact ⟨by linarith only [h.1], by linarith only [h.2]⟩

/-- A certified logarithm gives a lower bound on the decreasing exponential. -/
private theorem exp_lower :
    (37323 / 1000000 : ℝ) ≤ Real.exp (-(1 / 2 : ℝ) * (6576244 / 1000000)) := by
  have h :=
    (Analysis.rationalLogIntervalCheck_sound
        (show Analysis.rationalLogIntervalCheck (1000000 / 37323) 5 24 (1644061 / 500000) 4 = true
          by decide +kernel)).1
  norm_num only [Rat.cast_div, Rat.cast_ofNat] at h
  have hx := Real.exp_le_exp.mpr (neg_le_neg h)
  rw [Real.exp_neg (Real.log (1000000 / 37323)),
    Real.exp_log (by norm_num only : (0 : ℝ) < 1000000 / 37323)] at hx
  norm_num only at hx ⊢
  exact hx

/-- The reciprocal logarithm certificate bounds the subtracted exponential above. -/
private theorem exp_upper : Real.exp (-(29 / 50 : ℝ) * (6576243 / 1000000)) ≤ 22055 / 1000000 := by
  have h :=
    (Analysis.rationalLogIntervalCheck_sound
        (show Analysis.rationalLogIntervalCheck (200000 / 4411) 6 24 3 (190711047 / 50000000) = true
          by decide +kernel)).2
  norm_num only [Rat.cast_div, Rat.cast_ofNat] at h
  have hx := Real.exp_le_exp.mpr (neg_le_neg h)
  rw [Real.exp_neg (Real.log (200000 / 4411)),
    Real.exp_log (by norm_num only : (0 : ℝ) < 200000 / 4411)] at hx
  norm_num only at hx ⊢
  exact hx

/-- The first Gamma pole contributes at least 0.2687 at cutoff 52.
Use the verified coordinate interval and the exponential endpoints. -/
public theorem uniform_gamma_lower52 :
    (2687 / 10000 : ℝ) ≤ quarterGammaFirstCorrection (Real.log 52 + 21 / 8) := by
  rw [add_comm (Real.log 52)]
  have h := quarter_first_correction_interval (by norm_num only) coord_bounds.1 coord_bounds.2
  let P := Analysis.logPowerTailPoly (29 / 50 : ℝ) 5
  have hp : 0 ≤ P (6576243 / 1000000) := by norm_num only [P, Analysis.logPowerTailPoly]
  have ht := mul_le_mul_of_nonneg_right exp_upper hp
  have hm :
    P 0 - (22055 / 1000000 : ℝ) * P (6576243 / 1000000) ≤
      P 0 - Real.exp (-(29 / 50 : ℝ) * (6576243 / 1000000)) * P (6576243 / 1000000) :=
    sub_le_sub_left ht _
  have hm0 : 0 ≤ P 0 - (22055 / 1000000 : ℝ) * P (6576243 / 1000000) := by
    norm_num only [P, Analysis.logPowerTailPoly]
  have hh := mul_le_mul exp_lower hm hm0 (Real.exp_pos _).le
  have hh' := mul_le_mul_of_nonneg_left hh (by norm_num only : (0 : ℝ) ≤ (27 / 25 : ℝ) ^ 5 / 120)
  norm_num only [P, Analysis.logPowerTailPoly] at hh' h ⊢
  linarith only [hh', h]

end PseudoPrime.PrimeTestBounds.MillerRabin
