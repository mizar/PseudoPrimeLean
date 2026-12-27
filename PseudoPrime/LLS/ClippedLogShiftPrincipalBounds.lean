/-
Copyright (c) 2026 Mizar. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mizar
-/

module

public import PseudoPrime.AnalyticNumberTheory.Arithmetic.ChebyshevRelativeRH
public import PseudoPrime.AnalyticNumberTheory.Arithmetic.ExponentialLogWeightedSummation
public import PseudoPrime.LLS.RiemannWeightedErrorBounds

/-! # Continuous clipped logarithmic correction in the full principal comparison -/

@[expose] public section

namespace PseudoPrime.LLS

/-- Under RH at every nonnegative t, the smoothed error corrected by
log(2 pi)log(max(1,t)) is at most sqrt(t)/20+21/20. Use the explicit formula above one
and the vanishing arithmetic sum below one. This supplies a continuous global correction. -/
theorem logWeightedMangoldtSum_clipped_shift_error_le (hRH : RiemannHypothesis) {t : ℝ}
    (ht : 0 ≤ t) :
    |AnalyticNumberTheory.Arithmetic.logWeightedMangoldtSum t - t +
          Real.log (2 * Real.pi) * Real.log (max 1 t)| ≤
      Real.sqrt t / 20 + 21 / 20 := by
  by_cases h : 1 < t
  · rw [max_eq_right h.le]
    exact AnalyticNumberTheory.Arithmetic.logWeightedMangoldtSum_log_shift_error_le hRH h
  · have hs := le_of_not_gt h
    rw [logWeightedMangoldtSum_eq_zero_of_le_one hs, max_eq_left hs, Real.log_one, mul_zero,
      add_zero, zero_sub, abs_neg, abs_of_nonneg ht]
    linarith only [hs, Real.sqrt_nonneg t]

/-- At positive scale x, the clipped logarithmic atom at 1/x equals log(max(1,xu))
for every real u. Compare xu with one and select the corresponding atom branch.
This identifies the continuous atom with the arithmetic correction. -/
theorem clippedLogAtom_eq_log_max {x u : ℝ} (hx : 0 < x) :
    Analysis.positiveLogRatio (1 / x) u = Real.log (max 1 (x * u)) := by
  by_cases h : x * u ≤ 1
  · have ha : u ≤ 1 / x := (le_div_iff₀ hx).mpr (by simpa only [mul_comm] using h)
    rw [Analysis.positiveLogRatio_zero ha, max_eq_left h, Real.log_one]
  · have ht := le_of_lt (lt_of_not_ge h)
    have ha : 1 / x ≤ u := (div_le_iff₀ hx).mpr (by simpa only [mul_comm] using ht)
    rw [Analysis.positiveLogRatio_eq_log ha, max_eq_right ht]
    congr 1
    rw [div_div_eq_mul_div, div_one, mul_comm]

/-- The globally clipped corrected arithmetic error S(xu)-xu+c log(max(1,xu)),
where c=log(2 pi). Define the correction by the continuous positive logarithmic atom at 1/x.
Its uniform RH bound and exact atom reconstruction are used in the full principal comparison. -/
noncomputable def clippedShiftError (x u : ℝ) : ℝ :=
  AnalyticNumberTheory.Arithmetic.logWeightedMangoldtSum (x * u) - x * u +
    Real.log (2 * Real.pi) * Analysis.positiveLogRatio (1 / x) u

/-- At positive scale x, the corrected error is continuous on every [0,y].
Combine continuity of the finite clipped Mangoldt representation and the logarithmic atom.
This removes the origin obstruction without an improper-integral assumption. -/
theorem clippedShiftError_continuousOn {x : ℝ} (hx : 0 < x) (y : ℝ) :
    ContinuousOn (clippedShiftError x) (Set.Icc 0 y) := by
  have hA := AnalyticNumberTheory.Arithmetic.continuousOn_logWeightedMangoldtSum_scaled hx y
  have hL := Analysis.positiveLogRatio_continuous (one_div_pos.mpr hx)
  exact
    (hA.sub (continuous_const.mul continuous_id).continuousOn).add
      (continuous_const.mul hL).continuousOn

/-- Under RH, positive x and nonnegative u, the corrected error is bounded by
sqrt(xu)/20+21/20. Rewrite the atom as log(max(1,xu)) and use the global corrected bound.
This is the logarithm-free input for compact and tail envelopes. -/
theorem clippedShiftError_abs_le (hRH : RiemannHypothesis) {x u : ℝ} (hx : 0 < x) (hu : 0 ≤ u) :
    |clippedShiftError x u| ≤ Real.sqrt (x * u) / 20 + 21 / 20 := by
  dsimp only [clippedShiftError]
  rw [clippedLogAtom_eq_log_max hx]
  exact logWeightedMangoldtSum_clipped_shift_error_le hRH (mul_nonneg hx.le hu)

end PseudoPrime.LLS
