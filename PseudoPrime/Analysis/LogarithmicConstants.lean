/-
Copyright (c) 2026 Mizar. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mizar
-/

module

public import PseudoPrime.Analysis.ElementaryBounds
public import Mathlib.Analysis.SpecialFunctions.Log.PosLog
public import Mathlib.Analysis.Real.Pi.Bounds
public import Mathlib.Tactic

/-! # Elementary logarithmic constants and reciprocal-square identities -/

@[expose] public section

namespace PseudoPrime.Analysis

/-- The lower bound `1 ≤ log π`, using `3 < π` and the lower bound for `log 3`. -/
lemma zeroStar_log_pi_lower : (1 : ℝ) ≤ Real.log Real.pi := by
  have h3pi :=
    Real.strictMonoOn_log.monotoneOn (show 0 < (3 : ℝ) by norm_num only) Real.pi_pos
      (le_of_lt Real.pi_gt_three)
  have hlog3 : (1 : ℝ) ≤ Real.log 3 := le_trans (by norm_num only) Real.log_three_gt_d9.le
  exact hlog3.trans h3pi

end PseudoPrime.Analysis
