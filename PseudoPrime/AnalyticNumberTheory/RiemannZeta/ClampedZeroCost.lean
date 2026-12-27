/-
Copyright (c) 2026 Mizar. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mizar
-/

module

public import PseudoPrime.AnalyticNumberTheory.RiemannZeta.LowZeroReciprocal
public import PseudoPrime.AnalyticNumberTheory.RiemannZeta.PositiveHeadLow32
import PseudoPrime.Analysis.NumericalLogBounds
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-! # A single elementary cost for all positive cutoffs -/

@[expose] public section

namespace PseudoPrime.AnalyticNumberTheory.RiemannZeta

/-- At a positive height A the elementary cost is the square of
the positive part of log A−log(2π)−1 divided by 2π, plus 0.1275
minus 1.5/max(100,A). It bounds the clamped reciprocal sum on RH
even below the first zero. The formula needs no zero ordinates. -/
noncomputable def clampedCost (A : ℝ) : ℝ :=
  max 0 (Real.log A - Real.log (2 * Real.pi) - 1) ^ 2 / (2 * Real.pi) + 1275 / 10000 -
    (3 / 2) / max 100 A

/-- The height 2πe lies strictly between 1 and 100, and its
logarithm equals 1 + log(2π). These bounds identify the unique
minimum of the shifted square in the extended reciprocal estimate. -/
private theorem clamped_cutoff :
    1 < 2 * Real.pi * Real.exp 1 ∧
      2 * Real.pi * Real.exp 1 ≤ 100 ∧
      Real.log (2 * Real.pi * Real.exp 1) = Real.log (2 * Real.pi) + 1 := by
  have h₁ := mul_le_mul Real.pi_gt_three.le Real.exp_one_gt_d9.le (by norm_num only) Real.pi_pos.le
  have h₂ :=
    mul_le_mul Real.pi_lt_four.le Real.exp_one_lt_d9.le (Real.exp_pos 1).le (by norm_num only)
  rw [Real.log_mul (mul_pos zero_lt_two Real.pi_pos).ne' (Real.exp_pos _).ne', Real.log_exp]
  exact ⟨by linarith only [h₁], by linarith only [h₂], rfl⟩

/-- Under RH every A > 0 has clamped reciprocal cost bounded by
the elementary expression. For A ≤ 2πe use monotonicity up to
the minimum of the shifted square. Above it keep the correction
at the actual height, with a fixed denominator through 100. -/
theorem reciprocal_le_clampedCost (hRH : RiemannHypothesis) {A : ℝ} (ha : 0 < A) :
    zeroReciprocalSum A - zeroCount A / A ≤ clampedCost A := by
  obtain ⟨hp, hu, he⟩ := clamped_cutoff
  rw [clampedCost]
  rcases le_total A (2 * Real.pi * Real.exp 1) with h | h
  · have hl := Real.log_le_log ha h
    have hs := (reciprocal_sub_count_mono hRH ha h).trans (reciprocal_low_le hRH hp hu)
    rw [max_eq_left (by linarith only [hl, he] : Real.log A - Real.log (2 * Real.pi) - 1 ≤ 0),
      max_eq_left (h.trans hu)]
    rw [he, show Real.log (2 * Real.pi) + 1 - Real.log (2 * Real.pi) - 1 = 0 by ring] at hs
    exact hs
  · have hl := Real.log_le_log (zero_lt_one.trans hp) h
    rw [max_eq_right (by linarith only [hl, he] : 0 ≤ Real.log A - Real.log (2 * Real.pi) - 1)]
    exact reciprocal_all_le hRH (hp.trans_le h)

end PseudoPrime.AnalyticNumberTheory.RiemannZeta
