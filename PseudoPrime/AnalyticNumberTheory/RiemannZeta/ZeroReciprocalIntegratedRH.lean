/-
Copyright (c) 2026 Mizar. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mizar
-/

module

public import PseudoPrime.AnalyticNumberTheory.RiemannZeta.ZeroCountIntegratedTailRH
import PseudoPrime.AnalyticNumberTheory.RiemannZeta.ZeroCountBudgetRH
import PseudoPrime.Analysis.LogLinearIntegral
import PseudoPrime.Analysis.LogBudgetIntegral
import PseudoPrime.Analysis.LogTaylorBounds

/-! # Integrated reciprocal-zero estimates without low-zero tables -/

public section

namespace PseudoPrime.AnalyticNumberTheory.RiemannZeta

/-- Rational logarithm and π bounds certify the height-100 numerical
comparison needed for the target reciprocal-zero constant. -/
theorem reciprocal_anchor100_numeric :
    (11846 / 10000 : ℝ) - 58 / 100 +
            ((1 / Real.pi) * 100 * (Real.log 100 - Real.log (2 * Real.pi) - 1) + 7 / 4) / 100 -
          (Real.log 100 - Real.log (2 * Real.pi)) ^ 2 / (2 * Real.pi) +
        (16 + (7 / 5 : ℝ) * Real.log 100 + 9 / 10) / 100 ^ 2 ≤
      -(317 / 10000 : ℝ) := by
  have hL :=
    Analysis.rationalLogIntervalCheck_sound
      (show Analysis.rationalLogIntervalCheck 100 6 64 (460517 / 100000) (460518 / 100000) = true
        from by decide +kernel)
  norm_num only [Rat.cast_ofNat, Rat.cast_div] at hL
  have hc :=
    Analysis.rationalLogIntervalCheck_sound
      (show
        Analysis.rationalLogIntervalCheck (62832 / 10000) 2 64 (18377 / 10000) (18379 / 10000) =
          true
        from by decide +kernel)
  norm_num only [Rat.cast_ofNat, Rat.cast_div] at hc
  have hcu : Real.log (2 * Real.pi) ≤ (18379 / 10000 : ℝ) := by
    have hp : (2 * Real.pi : ℝ) ≤ 62832 / 10000 := by linarith only [Real.pi_lt_d4]
    have hl := Real.log_le_log (mul_pos (by norm_num only) Real.pi_pos) hp
    linarith only [hl, hc.2]
  have hu : (276727 / 100000 : ℝ) ≤ Real.log 100 - Real.log (2 * Real.pi) := by
    linarith only [hL.1, hcu]
  have hf :
    Real.log 100 - Real.log (2 * Real.pi) - 1 - (Real.log 100 - Real.log (2 * Real.pi)) ^ 2 / 2 ≤
      (276727 / 100000 : ℝ) - 1 - (276727 / 100000 : ℝ) ^ 2 / 2 := by
    have hs := sq_nonneg (Real.log 100 - Real.log (2 * Real.pi) - 276727 / 100000)
    nlinarith only [hu, hs]
  have hp0 : 0 ≤ 1 / Real.pi := one_div_nonneg.mpr Real.pi_pos.le
  have hp : (10000 / 31416 : ℝ) ≤ 1 / Real.pi := by
    apply (le_div_iff₀ Real.pi_pos).2
    nlinarith only [Real.pi_lt_d4]
  have hmul := mul_le_mul_of_nonneg_left hf hp0
  have hneg : (276727 / 100000 : ℝ) - 1 - (276727 / 100000 : ℝ) ^ 2 / 2 ≤ 0 := by norm_num only
  have hmul2 := mul_le_mul_of_nonpos_right hp hneg
  simp only [div_eq_mul_inv, mul_inv_rev] at hmul hmul2 ⊢
  nlinarith only [hmul, hmul2, hL.2]

end PseudoPrime.AnalyticNumberTheory.RiemannZeta
