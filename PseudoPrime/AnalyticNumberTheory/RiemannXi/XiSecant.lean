/-
Copyright (c) 2026 Mizar. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mizar
-/

module

public import PseudoPrime.AnalyticNumberTheory.RiemannXi.PoissonMassTail
public import PseudoPrime.AnalyticNumberTheory.RiemannXi.PoissonLogProduct
public import PseudoPrime.Analysis.SymmetricLog
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # Second-order approximation of the Poisson mass from two xi norms -/

@[expose] public section

namespace PseudoPrime.AnalyticNumberTheory.RiemannXi

/-- A horizontal displacement with squared radius changed by the
factor 1+r. Opposite increments r and -r permit a symmetric
approximation to the Poisson mass. -/
noncomputable def xiRadius (a r : ℝ) : ℝ :=
  a * Real.sqrt (1 + r)

/-- Real logarithm of the xi norm at horizontal displacement a
and height t. For positive a it is continuous under RH. -/
noncomputable def xiLogNorm (a t : ℝ) : ℝ :=
  Real.log ‖riemannXi (horizontalPoint a t)‖

/-- With a > 0 and 0 < r < 1, two real logarithms of xi norms
give a lower approximation to the Poisson mass. The radii use
squared displacements 1 ± r times a². The factor 1-r² certifies
a relative error at most r² uniformly in height under RH. -/
noncomputable def xiSecant (a r t : ℝ) : ℝ :=
  (1 - r ^ 2) * (xiLogNorm (xiRadius a r) t - xiLogNorm (xiRadius a (-r)) t) / r

/-- The radius is positive when the squared displacement remains
positive. This ensures that the logarithms avoid zeros under RH. -/
theorem xiRadius_pos {a r : ℝ} (ha : 0 < a) (hr : 0 < 1 + r) : 0 < xiRadius a r := by
  exact mul_pos ha (Real.sqrt_pos_of_pos hr)

/-- Every positive displacement gives a continuous real log norm
under RH. Compose log with the nonvanishing entire function. -/
theorem continuous_xiLogNorm (hRH : RiemannHypothesis) {a : ℝ} (ha : 0 < a) :
    Continuous (xiLogNorm a) := by
  have hc := differentiable_riemannXi.continuous.comp (continuous_horizontalPoint a)
  exact hc.norm.log fun t => norm_ne_zero_iff.mpr (horizontalPoint_ne hRH ha t)

/-- At positive a and 0 < r < 1 the two samples vary continuously
with height under RH. The scalar factor is independent of t. -/
theorem continuous_xiSecant (hRH : RiemannHypothesis) {a r : ℝ} (ha : 0 < a) (hr : 0 < r)
    (hu : r < 1) : Continuous (xiSecant a r) := by
  have hp := continuous_xiLogNorm hRH (xiRadius_pos ha (add_pos zero_lt_one hr))
  have hm := continuous_xiLogNorm hRH (xiRadius_pos (r := -r) ha (by linarith only [hu]))
  exact (continuous_const.mul (hp.sub hm)).div_const r

/-- Changing the squared radius by a factor 1+r multiplies the
squared distance by 1+rp at the parameter p of this zero. This
algebraic identity is valid on both sides of the central radius. -/
private theorem distance_radius {a r : ℝ} (ha : 0 < a) (hr : 0 < 1 + r) (w : ℝ) :
    xiRadius a r ^ 2 + w ^ 2 = (a ^ 2 + w ^ 2) * (1 + r * (a ^ 2 / (a ^ 2 + w ^ 2))) := by
  have hp := add_pos_of_pos_of_nonneg (sq_pos_of_pos ha) (sq_nonneg w)
  rw [xiRadius, mul_pow, Real.sq_sqrt hr.le, mul_add (a ^ 2 + w ^ 2),
    mul_left_comm (a ^ 2 + w ^ 2) r, mul_div_cancel₀ _ hp.ne']
  ring

/-- On a fixed zero, the logarithmic distance at the new radius
is the sum of the initial logarithmic distance and log(1+rp).
The positive squared distances justify splitting the logarithm. -/
private theorem logDistance_radius {a r : ℝ} (ha : 0 < a) (hr : 0 < 1 + r) (t : ℝ) (i : ZeroCopy) :
    logDistance t i (Real.log (xiRadius a r)) =
      logDistance t i (Real.log a) + Real.log (1 + r * poissonParam a t i) := by
  have hp := add_pos_of_pos_of_nonneg (sq_pos_of_pos ha) (sq_nonneg (t - i.1.im))
  have hm := add_pos_of_pos_of_nonneg (sq_pos_of_pos (xiRadius_pos ha hr)) (sq_nonneg (t - i.1.im))
  rw [distance_radius ha hr] at hm
  rw [logDistance, logDistance, Real.exp_log (xiRadius_pos ha hr), Real.exp_log ha,
    distance_radius ha hr, Real.log_mul hp.ne' (right_ne_zero_of_mul hm.ne'), poissonParam]

/-- Under RH the logarithmic increment of xi between the two
radii equals half the sum of symmetric logarithms evaluated at
r times each Poisson parameter. Use the horizontal log identity
with multiplicities and cancel the base logarithms. -/
theorem hasSum_symmetricLog (hRH : RiemannHypothesis) {a r : ℝ} (ha : 0 < a) (hr : 0 < r)
    (hu : r < 1) (t : ℝ) :
    HasSum (fun i => Analysis.symmetricLog (r * poissonParam a t i))
      (2 * (xiLogNorm (xiRadius a r) t - xiLogNorm (xiRadius a (-r)) t)) := by
  have hp := add_pos zero_lt_one hr
  have hm : 0 < 1 + -r := by linarith only [hu]
  have he : xiRadius a (-r) ≤ xiRadius a r :=
    mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt (by linarith only [hr])) ha.le
  have hs := hasSum_logDistance_sub hRH t (Real.log_le_log (xiRadius_pos ha hm) he)
  rw [logXiSquare, logXiSquare, Real.exp_log (xiRadius_pos ha hp),
    Real.exp_log (xiRadius_pos ha hm), ← mul_sub] at hs
  refine hs.congr_fun fun i => ?_
  rw [logDistance_radius ha hp, logDistance_radius ha hm, add_sub_add_left_eq_sub, neg_mul, ←
    sub_eq_add_neg, Analysis.symmetricLog]

/-- Under RH the two-sample estimate at a > 0 and 0 < r < 1
lies between (1-r²)M and M for every real height, where M is
the Poisson mass. Sum both sides of the elementary logarithmic
inequality over the same parameter set, including multiplicity. -/
theorem xiSecant_bounds (hRH : RiemannHypothesis) {a r : ℝ} (ha : 0 < a) (hr : 0 < r) (hu : r < 1)
    (t : ℝ) :
    (1 - r ^ 2) * poissonMass a t ≤ xiSecant a r t ∧ xiSecant a r t ≤ poissonMass a t := by
  have hs (i : ZeroCopy) :=
    Analysis.symmetricLog_bounds (mul_nonneg hr.le (poissonParam_nonneg a t i))
      (mul_le_of_le_one_right hr.le (poissonParam_le_one ha t i)) hu
  have hm := ((hasSum_poissonParam hRH ha t).mul_left r).mul_left 2
  have hl := hasSum_symmetricLog hRH ha hr hu t
  have hp : 0 ≤ 1 - r ^ 2 :=
    sub_nonneg.mpr
      ((sq_lt_one_iff_abs_lt_one _).mpr
          (by
            rw [abs_of_nonneg hr.le]; exact hu)).le
  have hlo := mul_le_mul_of_nonneg_left (hasSum_le (fun i => (hs i).1) hm hl) hp
  have hhi := hasSum_le (fun i => (hs i).2) (hl.mul_left (1 - r ^ 2)) hm
  rw [xiSecant, le_div_iff₀ hr, div_le_iff₀ hr]
  exact ⟨by linarith only [hlo], by linarith only [hhi]⟩

/-- Uniformly over all heights the absolute error in the two
logarithms estimate is at most r² times the Poisson mass under RH
when a > 0 and 0 < r < 1. Subtract the lower bound from the mass. -/
theorem xiSecant_error (hRH : RiemannHypothesis) {a r : ℝ} (ha : 0 < a) (hr : 0 < r) (hu : r < 1)
    (t : ℝ) : |poissonMass a t - xiSecant a r t| ≤ r ^ 2 * poissonMass a t := by
  obtain ⟨hl, hh⟩ := xiSecant_bounds hRH ha hr hu t
  rw [abs_of_nonneg (sub_nonneg.mpr hh)]
  linarith only [hl]

end PseudoPrime.AnalyticNumberTheory.RiemannXi
