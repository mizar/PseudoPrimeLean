/-
Copyright (c) 2026 Mizar. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mizar
-/

module

public import PseudoPrime.AnalyticNumberTheory.Arithmetic.WeightedMangoldt
public import Mathlib.NumberTheory.LSeries.RiemannZeta
import PseudoPrime.AnalyticNumberTheory.RiemannZeta.WeightedExplicitBounds
import PseudoPrime.AnalyticNumberTheory.RiemannZeta.TrivialZeroMultiplicity
import PseudoPrime.AnalyticNumberTheory.RiemannZeta.TrivialZeroIntegralBound
import PseudoPrime.AnalyticNumberTheory.RiemannXi.FinerLLSConstants2
import PseudoPrime.Analysis.NumericalLogBounds
import PseudoPrime.Analysis.LogTaylorBounds

/-! # The two integrated psi errors in fixed-cutoff comparisons -/

public section

namespace PseudoPrime.PrimeTestBounds.MillerRabin

/-- The normalized logarithmically weighted Mangoldt error at log height u.
Taking c = 0 gives the low-range error H. Taking c = log(2π) cancels the
linear residue in the middle range. Both enter the second partial summation. -/
@[expose]
noncomputable def integratedPsiError (c u : ℝ) : ℝ :=
  (AnalyticNumberTheory.Arithmetic.logWeightedMangoldtSum (Real.exp u) - Real.exp u + c * u) /
    Real.exp (u / 2)

/-- After retaining the linear correction, the remaining constant and trivial
zeros cost at most one. The sharper zero mass gives the slope 0.0462 under RH. -/
private theorem integrated_residue (hRH : RiemannHypothesis) {x : ℝ} (hx : 1 < x) :
    |AnalyticNumberTheory.Arithmetic.logWeightedMangoldtSum x - x +
          Real.log (2 * Real.pi) * Real.log x| ≤
      0.0462 * (Real.sqrt x + 1) + 1 := by
  have he := abs_le.mp (AnalyticNumberTheory.RiemannZeta.abs_logWeightedMangoldtSum_error_le hRH hx)
  have hm :=
    mul_le_mul_of_nonneg_right AnalyticNumberTheory.RiemannXi.riemannZeroMass_le_231_div_10000
      (add_nonneg (Real.sqrt_nonneg x) zero_le_one)
  have ht := AnalyticNumberTheory.RiemannZeta.logTrivialSeries_le_pi_sq_div_24 hx
  have hz := AnalyticNumberTheory.RiemannZeta.triv_nonneg hx
  apply abs_le.mpr
  constructor
  · linarith only [he.1, hm, ht]
  linarith only [he.2, hm, hz, pow_le_pow_left₀ Real.pi_pos.le Real.pi_lt_four.le 2]

/-- At height 12.1 the exponential denominator exceeds 420. The tangent
bound at this height also controls the growing numerator u above 12.1. -/
private theorem half_exp_lower {u : ℝ} (hu : 12.1 ≤ u) :
    420 ≤ Real.exp (u / 2) ∧ 420 * u ≤ 12.1 * Real.exp (u / 2) := by
  have hl :=
    (Analysis.rationalLogIntervalCheck_sound
        (show Analysis.rationalLogIntervalCheck 420 9 16 0 (605 / 100) = true by decide +kernel)).2
  simp only [Rat.cast_div, Rat.cast_ofNat] at hl
  have h0 : 420 ≤ Real.exp (12.1 / 2) :=
    (Real.log_le_iff_le_exp (by norm_num only)).mp (by linarith only [hl])
  have h := mul_le_mul_of_nonneg_right h0 (Real.exp_pos (u / 2 - 12.1 / 2)).le
  rw [← Real.exp_add, add_sub_cancel] at h
  constructor <;> linarith only [h, Real.add_one_le_exp (u / 2 - 12.1 / 2), hu]

/-- On the middle range, cancel the linear logarithmic residue before
dividing by the square root. The RH error is then strictly below 0.049. -/
theorem integratedPsiError_corrected (hRH : RiemannHypothesis) {u : ℝ} (hu : 12.1 ≤ u) :
    |integratedPsiError (Real.log (2 * Real.pi)) u| < 0.049 := by
  have h := integrated_residue hRH (Real.one_lt_exp_iff.mpr (show 0 < u by linarith only [hu]))
  rw [Real.log_exp, ← Real.exp_half] at h
  rw [integratedPsiError, abs_div, abs_of_pos (Real.exp_pos _), div_lt_iff₀ (Real.exp_pos _)]
  linarith only [h, (half_exp_lower hu).1]

/-- Without the logarithmic correction, estimate the linear residue by the
tangent bound on the denominator. This gives 0.104 throughout the low range. -/
theorem integratedPsiError_plain (hRH : RiemannHypothesis) {u : ℝ} (hu : 12.1 ≤ u) :
    |integratedPsiError 0 u| < 0.104 := by
  have hp : 0 < u := by linarith only [hu]
  have h := integrated_residue hRH (Real.one_lt_exp_iff.mpr hp)
  rw [Real.log_exp, ← Real.exp_half] at h
  rw [integratedPsiError, zero_mul, add_zero, abs_div, abs_of_pos (Real.exp_pos _),
    div_lt_iff₀ (Real.exp_pos _), abs_lt]
  obtain ⟨ha, hb⟩ := half_exp_lower hu
  constructor
  · linarith only [(abs_le.mp h).1, ha, hb, mul_lt_mul_of_pos_right Analysis.log_two_mul_pi_lt hp]
  linarith only [(abs_le.mp h).2, ha, hp, mul_lt_mul_of_pos_right Analysis.log_two_mul_pi_gt hp]

end PseudoPrime.PrimeTestBounds.MillerRabin
