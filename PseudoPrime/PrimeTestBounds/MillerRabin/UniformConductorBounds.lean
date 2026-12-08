/-
Copyright (c) 2026 Mizar. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mizar
-/

module

public import PseudoPrime.Analysis.LogTaylorBounds
public import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-! # Conductor coefficient for finite uniform Korselt cutoffs -/

namespace PseudoPrime.PrimeTestBounds.MillerRabin

/-- Invert a lower estimate for the positive exponential, certified by
the logarithm of 17.030398, to bound the common exponential factor. -/
private theorem exp_factor_upper :
    Real.exp (-((27 / 25 : ℝ) * (21 / 8))) ≤ (500000 / 8515199 : ℝ) := by
  have hc : Analysis.rationalLogIntervalCheck (8515199 / 500000) 5 32 0 (567 / 200) = true := by
    decide +kernel
  have hl := (Analysis.rationalLogIntervalCheck_sound hc).2
  norm_num only [Rat.cast_div, Rat.cast_ofNat] at hl
  have hp : (0 : ℝ) < 8515199 / 500000 := by norm_num only
  have he := Real.exp_le_exp.mpr hl
  rw [Real.exp_log hp] at he
  have hi := (inv_le_inv₀ (Real.exp_pos (567 / 200 : ℝ)) hp).mpr he
  simpa only [← Real.exp_neg, show (27 / 25 : ℝ) * (21 / 8) = 567 / 200 by norm_num only,
    show (8515199 / 500000 : ℝ)⁻¹ = 500000 / 8515199 by norm_num only] using hi

/-- Certified logarithm and power upper bounds at a positive cutoff give
a rational upper bound on the conductor coefficient in the finite budget. -/
public theorem uniform_conductor_of_bounds {X L W T : ℝ} (hX : 1 ≤ X) (hl : Real.log X ≤ L)
    (hw : X ^ (-(27 / 25 : ℝ)) ≤ W)
    (hT : (27 / 25 : ℝ) ^ 5 / 120 * (500000 / 8515199) * W * (21 / 8 + L) ^ 5 ≤ T) :
    (((27 / 25 : ℝ) ^ 5 / 120) * Real.exp (-((27 / 25 : ℝ) * (21 / 8))) * X ^ (-(27 / 25 : ℝ)) *
        ((21 / 8 : ℝ) + Real.log X) ^ 5) ≤
      T := by
  have hz : 0 ≤ (21 / 8 : ℝ) + Real.log X := add_nonneg (by norm_num only) (Real.log_nonneg hX)
  have hzp := pow_le_pow_left₀ hz (add_le_add_right hl (21 / 8 : ℝ)) 5
  have he :=
    mul_le_mul_of_nonneg_left exp_factor_upper
      (by norm_num only : (0 : ℝ) ≤ (27 / 25 : ℝ) ^ 5 / 120)
  have hx0 : 0 ≤ X ^ (-(27 / 25 : ℝ)) := Real.rpow_nonneg (zero_le_one.trans hX) _
  have he0 : (0 : ℝ) ≤ (27 / 25 : ℝ) ^ 5 / 120 * (500000 / 8515199) := by norm_num only
  have h1 := mul_le_mul he hw hx0 he0
  exact (mul_le_mul h1 hzp (pow_nonneg hz 5) (mul_nonneg he0 (hx0.trans hw))).trans hT

end PseudoPrime.PrimeTestBounds.MillerRabin
