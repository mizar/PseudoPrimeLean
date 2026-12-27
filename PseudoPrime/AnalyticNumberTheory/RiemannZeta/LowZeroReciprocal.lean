/-
Copyright (c) 2026 Mizar. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mizar
-/

module

public import PseudoPrime.AnalyticNumberTheory.RiemannZeta.LowZeroCountLower
public import PseudoPrime.AnalyticNumberTheory.RiemannZeta.ReciprocalCountDifference
public import PseudoPrime.AnalyticNumberTheory.RiemannZeta.ZeroCountInverseSquare
import PseudoPrime.Analysis.LogLinearIntegral
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-! # Integrating the lower count from a variable cutoff through 100 -/

@[expose] public section

namespace PseudoPrime.AnalyticNumberTheory.RiemannZeta

/-- For 1 < A ≤ 100 and RH, the integral of the two-sided
count divided by t² bounds the difference of the shifted squares.
Compare integrands using the certified lower count and integrate
the logarithmic main term by its existing primitive. -/
private theorem count_low_integral (hRH : RiemannHypothesis) {A : ℝ} (ha : 1 < A) (hu : A ≤ 100) :
    (Real.log 100 - Real.log (2 * Real.pi) - 1) ^ 2 / (2 * Real.pi) -
        (Real.log A - Real.log (2 * Real.pi) - 1) ^ 2 / (2 * Real.pi) ≤
      ∫ t in A..100, zeroCount t / t ^ 2 := by
  have hp := zero_lt_one.trans ha
  let f := fun t : ℝ => (1 / Real.pi * t * (Real.log t - Real.log (2 * Real.pi) - 1) + 0) / t ^ 2
  have hf : ContinuousOn f (Set.uIcc A 100) := by
    rw [Set.uIcc_of_le hu]
    intro t ht
    have h := (hp.trans_le ht.1).ne'
    exact
      ((((continuousAt_const.mul continuousAt_id).mul
                  (((Real.continuousAt_log h).sub continuousAt_const).sub continuousAt_const)).add
              continuousAt_const).div
          (continuousAt_id.pow 2) (pow_ne_zero 2 h)).continuousWithinAt
  have h : ∀ t ∈ Set.Icc A 100, f t ≤ zeroCount t / t ^ 2 := by
    intro t ht
    unfold f
    rw [add_zero]
    exact div_le_div_of_nonneg_right (zeroCount_lower_100 hRH (hp.trans_le ht.1) ht.2) (sq_nonneg t)
  apply
    le_trans _
      (intervalIntegral.integral_mono_on hu hf.intervalIntegrable (zeroCount_invSq_integrable hp hu)
        h)
  unfold f
  rw [Analysis.integral_log_linear_div_sq hp hu]
  exact le_of_eq (by ring)

/-- For 1 < A ≤ 100, the clamped reciprocal estimate on RH
has the same shifted square as at high cutoffs and the correction
1.5/100. Subtract the lower integral from the certified bound at
100, keeping the boundary count term intact. -/
theorem reciprocal_low_le (hRH : RiemannHypothesis) {A : ℝ} (ha : 1 < A) (hu : A ≤ 100) :
    zeroReciprocalSum A - zeroCount A / A ≤
      (Real.log A - Real.log (2 * Real.pi) - 1) ^ 2 / (2 * Real.pi) + 1275 / 10000 -
        (3 / 2) / 100 := by
  have h := zeroReciprocal_abel ha hu
  have hi := count_low_integral hRH ha hu
  linarith only [h, hi, reciprocal_sub_count_le hRH (le_refl 100)]

/-- For every real A > 1 on RH the clamped inverse sum is at most
(log A−log(2π)−1)²/(2π) + 0.1275 − 1.5/max(100,A).
Combine the low and high integrals at the common anchor. The bound
extends to every cutoff used in the power estimate. -/
theorem reciprocal_all_le (hRH : RiemannHypothesis) {A : ℝ} (ha : 1 < A) :
    zeroReciprocalSum A - zeroCount A / A ≤
      (Real.log A - Real.log (2 * Real.pi) - 1) ^ 2 / (2 * Real.pi) + 1275 / 10000 -
        (3 / 2) / max 100 A := by
  rcases le_total A 100 with h | h
  · rw [max_eq_left h]
    exact reciprocal_low_le hRH ha h
  · rw [max_eq_right h]
    exact reciprocal_sub_count_le hRH h

end PseudoPrime.AnalyticNumberTheory.RiemannZeta
