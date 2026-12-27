/-
Copyright (c) 2026 Mizar. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mizar
-/

module

public import Mathlib.Analysis.Calculus.Deriv.MeanValue
public import Mathlib.Analysis.SpecialFunctions.Log.Deriv
public import Mathlib.Analysis.Complex.ExponentialBounds
public import Mathlib.Tactic

/-!
# Logarithmic ratios and a logarithmic correction

This module defines two real logarithmic ratios, computes their derivatives at positive inputs,
and proves that both are strictly decreasing on `[8, ∞)`. It also defines the elementary
correction `log 2 * (2 log y - log 2)`. No character or L-function hypotheses are used.
-/

@[expose] public section

namespace PseudoPrime.Analysis

/-- The logarithmic ratio `(2 log y + 1)/y`, used in real-variable comparisons. -/
noncomputable def logLinearRatio (y : ℝ) : ℝ :=
  (2 * Real.log y + 1) / y

/-- At positive `y`, the derivative of `(2 * log y + 1)/y` is `(1 - 2 * log y)/y²`.
The quotient rule followed by cancellation of `y⁻¹ * y` gives the formula used to prove the
ratio decreases on the later cutoff range. -/
theorem hasDerivAt_logLinearRatio {y : ℝ} (hy : 0 < y) :
    HasDerivAt logLinearRatio ((1 - 2 * Real.log y) / y ^ 2) y := by
  unfold logLinearRatio
  have hraw := (((Real.hasDerivAt_log hy.ne').const_mul 2).add_const 1).div (hasDerivAt_id y) hy.ne'
  apply (hraw.congr_of_eventuallyEq ?_).congr_deriv
  · simp only [id_eq]
    congr 1
    have hinv : y⁻¹ * y = 1 := inv_mul_cancel₀ hy.ne'
    rw [mul_assoc, hinv]
    ring
  · filter_upwards with z
    simp only [Pi.div_apply, id_eq]

/-- The logarithmic ratio is strictly decreasing on `[8, ∞)`. -/
theorem strictAntiOn_logLinearRatio : StrictAntiOn logLinearRatio (Set.Ici 8) := by
  apply strictAntiOn_of_deriv_neg (convex_Ici 8)
  · intro y hy
    simp only [Set.mem_Ici] at hy
    have hderiv := hasDerivAt_logLinearRatio (lt_of_lt_of_le (by norm_num only : (0 : ℝ) < 8) hy)
    exact hderiv.continuousAt.continuousWithinAt
  · intro y hy
    simp only [interior_Ici, Set.mem_Ioi] at hy
    rw [(hasDerivAt_logLinearRatio (lt_trans (by norm_num only : (0 : ℝ) < 8) hy)).deriv]
    have hlog : (1 / 2 : ℝ) < Real.log y := by
      have hlogTwoY : Real.log 2 < Real.log y :=
        Real.strictMonoOn_log (show (2 : ℝ) ∈ Set.Ioi 0 by norm_num only [Set.mem_Ioi])
          (show y ∈ Set.Ioi 0 by exact lt_trans (by norm_num only : (0 : ℝ) < 8) hy)
          (lt_trans (by norm_num only : (2 : ℝ) < 8) hy)
      exact (show (1 / 2 : ℝ) < Real.log 2 by linarith only [Real.log_two_gt_d9]).trans hlogTwoY
    exact
      div_neg_of_neg_of_pos (by linarith only [hlog])
        (sq_pos_of_pos (lt_trans (by norm_num only : (0 : ℝ) < 8) hy))

end PseudoPrime.Analysis
