/-
Copyright (c) 2026 Mizar. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mizar
-/

module

public import PseudoPrime.Analysis.LogWeightedVariation

/-! # Clipped logarithmic ratios and integrals -/

@[expose] public section

namespace PseudoPrime.Analysis

/-- The logarithmic atom log(max(v,u)/v). For v>0 it equals zero below v
and log(u/v) above v, and is continuous at the join. This permits finite
summation under integrals without a moving lower endpoint. -/
noncomputable def positiveLogRatio (v u : ℝ) : ℝ :=
  Real.log (max v u / v)

/-- Below v, the clipped logarithmic atom is zero. Use max(v,u)=v and
log(v/v)=0. This removes terms above each arithmetic cutoff. -/
theorem positiveLogRatio_zero {v u : ℝ} (hu : u ≤ v) : positiveLogRatio v u = 0 := by
  rw [positiveLogRatio, max_eq_left hu, Real.log_div_self]

/-- At or above v, the clipped logarithmic atom is log(u/v).
Use max(v,u)=u. This identifies the ordinary logarithmic weight on its support. -/
theorem positiveLogRatio_eq_log {v u : ℝ} (hu : v ≤ u) :
    positiveLogRatio v u = Real.log (u / v) := by rw [positiveLogRatio, max_eq_right hu]

/-- For positive v, the clipped logarithmic atom is continuous on the real line.
The max numerator stays positive, so division and logarithm preserve continuity.
This supplies integrability for the finite interchange of sum and integral. -/
theorem positiveLogRatio_continuous {v : ℝ} (hv : 0 < v) : Continuous (positiveLogRatio v) := by
  apply ((continuous_const.max continuous_id).div_const v).log
  intro u
  exact (div_pos (hv.trans_le (le_max_left v u)) hv).ne'

end PseudoPrime.Analysis
