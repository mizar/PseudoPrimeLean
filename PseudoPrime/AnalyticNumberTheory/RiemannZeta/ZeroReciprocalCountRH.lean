/-
Copyright (c) 2026 Mizar. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mizar
-/

module

public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import PseudoPrime.Analysis.NumericalLogBounds
import PseudoPrime.Analysis.LogLinearIntegral

/-! # Reciprocal zero sum from a zero-count estimate

Evaluate the main-term integral and the entrance constant in Abel summation.
-/

public section

namespace PseudoPrime.AnalyticNumberTheory.RiemannZeta

/-- Evaluate the two-sided zeta zero-count main term and its integral from
`2πe` to `b ≥ 2πe`. The logarithm at the lower endpoint equals one. -/
theorem zeroCount_main_cutoff {b : ℝ} (hb : 2 * Real.pi * Real.exp 1 ≤ b) :
    ((1 / Real.pi) * b * (Real.log b - Real.log (2 * Real.pi) - 1) + 7 / 4) / b +
        (∫ t in (2 * Real.pi * Real.exp 1)..b,
          ((1 / Real.pi) * t * (Real.log t - Real.log (2 * Real.pi) - 1) + 7 / 4) / t ^ 2) =
      (Real.log (b / (2 * Real.pi))) ^ 2 / (2 * Real.pi) - 1 / (2 * Real.pi) +
        (7 / 4) / (2 * Real.pi * Real.exp 1) := by
  have hbase : 0 < 2 * Real.pi * Real.exp 1 :=
    mul_pos (mul_pos (by norm_num only) Real.pi_pos) (Real.exp_pos 1)
  have hb0 : 0 < b := lt_of_lt_of_le hbase hb
  have hp : (2 * Real.pi : ℝ) ≠ 0 := ne_of_gt (mul_pos (by norm_num only) Real.pi_pos)
  have hlog : Real.log (2 * Real.pi * Real.exp 1) - Real.log (2 * Real.pi) = 1 := by
    rw [Real.log_mul hp (Real.exp_ne_zero _), Real.log_exp]
    ring
  have h :=
    Analysis.log_linear_div_sq_boundary (k := 1 / Real.pi) (c := Real.log (2 * Real.pi)) (d :=
      7 / 4) hbase hb
  rw [h]
  rw [Real.log_div hb0.ne' hp]
  rw [hlog]
  norm_num only [one_pow, sub_self, mul_zero, add_zero]
  simp only [div_eq_mul_inv, mul_inv_rev]
  ring

end PseudoPrime.AnalyticNumberTheory.RiemannZeta
