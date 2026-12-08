/-
Copyright (c) 2026 Mizar. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mizar
-/

module

public import PseudoPrime.AnalyticNumberTheory.RiemannZeta.LowZero100PreciseLogArithmetic
import PseudoPrime.Analysis.PreciseLogBounds
import PseudoPrime.Analysis.RoundedLogInterval

/-! # Uniform precision of the rounded low-zero logarithms -/

public section

namespace PseudoPrime.AnalyticNumberTheory.RiemannZeta

/-- The precise Taylor upper endpoint for a positive integer is nonnegative.
The logarithm is nonnegative and the upper endpoint encloses it. -/
private theorem precise_log_upper_nonneg {n j : ℕ} (hn : 1 ≤ n) (habs : |(1 : ℚ) - n / 2 ^ j| < 1) :
    0 ≤ Analysis.rationalPreciseLogUpper n j 64 := by
  have h := (Analysis.rational_precise_log_bounds (Nat.cast_pos.mpr hn) j 64 habs).2
  rw [Rat.cast_natCast] at h
  exact
    (Rat.cast_nonneg (K := ℝ)).mp
      ((Real.log_nonneg (show (1 : ℝ) ≤ n by exact_mod_cast hn)).trans h)

/-- The rounded precise logarithm passes its existing check for every integer
from one through 128. A binary reduction bounds the Taylor width and the range
uniformly, so the 64-term sums need not be evaluated to certify precision. -/
theorem endpoint_precise_log_uniform {n : ℕ} (hn : 1 ≤ n) (hhi : n ≤ 128) :
    endpointPreciseLogCheck n = true := by
  let j := n.log2 + 1
  let U := Analysis.rationalPreciseLogUpper n j 64
  have hj : j ≤ 8 := (Nat.log2_lt (Nat.ne_of_gt hn)).mpr (hhi.trans_lt (by decide))
  have hjQ : (j : ℚ) ≤ 8 := by exact_mod_cast hj
  obtain ⟨hx₀, hx₁⟩ := Analysis.binary_log_displacement hn
  have habs : |(1 : ℚ) - n / 2 ^ j| < 1 := by
    rw [abs_of_nonneg hx₀]
    exact hx₁.trans_lt (by norm_num only)
  have hU := Analysis.precise_log_upper_le (N := (n : ℚ)) (j := j) 64 hx₀ hx₁
  have hU₇ : U ≤ 7 := by linarith only [hU, hjQ]
  have hround := Analysis.rational_grid_floor_le (G := 10 ^ 12) (by decide) U
  exact
    Bool.and_eq_true_iff.mpr
      ⟨decide_eq_true
          ⟨Analysis.rational_grid_floor_nonneg (precise_log_upper_nonneg hn habs),
            hround.trans hU₇⟩,
        Analysis.rounded_precise_log_check (Nat.cast_pos.mpr hn) hjQ hx₀ hx₁⟩

end PseudoPrime.AnalyticNumberTheory.RiemannZeta
