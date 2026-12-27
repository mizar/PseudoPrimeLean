/-
Copyright (c) 2026 Mizar. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mizar
-/

module

public import PseudoPrime.AnalyticNumberTheory.RiemannXi.PoissonMassUpper
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # Poisson mass beyond a height cutoff -/

@[expose] public section

namespace PseudoPrime.AnalyticNumberTheory.RiemannXi

/-- Vertical motion at any fixed real displacement is continuous.
The same map serves for the numerator and denominator of ratios. -/
theorem continuous_horizontalPoint (a : ℝ) : Continuous (horizontalPoint a) := by
  exact continuous_const.add (Complex.continuous_ofReal.mul continuous_const)

/-- Under RH the scaled logarithmic derivative is continuous in
height at a positive displacement. Use the entire derivative of xi
and the absence of zeros on this vertical line. -/
theorem continuous_poissonMass (hRH : RiemannHypothesis) {a : ℝ} (ha : 0 < a) :
    Continuous (poissonMass a) := by
  have hp := continuous_horizontalPoint a
  have hn := differentiable_riemannXi.deriv.continuous.comp hp
  have hd := differentiable_riemannXi.continuous.comp hp
  exact continuous_const.mul (hn.div hd (horizontalPoint_ne hRH ha)).re

/-- The mass at any positive displacement is nonnegative under
RH, since every summand in its Poisson expansion is nonnegative. -/
theorem poissonMass_nonneg (hRH : RiemannHypothesis) {a : ℝ} (ha : 0 < a) (t : ℝ) :
    0 ≤ poissonMass a t := by
  exact HasSum.nonneg (poissonParam_nonneg a t) (hasSum_poissonParam hRH ha t)

/-- For 0 < a ≤ 1/2 under RH the Poisson mass is bounded by Y
provided Y ≥ 9 and log(|t|+2) ≤ Y. This less precise form of the
square-root bound suffices to absorb the outer tail. -/
theorem poissonMass_le_log (hRH : RiemannHypothesis) {a Y t : ℝ} (ha : 0 < a) (hb : a ≤ 1 / 2)
    (hY : 9 ≤ Y) (ht : Real.log (|t| + 2) ≤ Y) : poissonMass a t ≤ Y := by
  have hp : 0 ≤ Y := by linarith only [hY]
  have hs : 2 ≤ Real.sqrt Y := (Real.le_sqrt zero_le_two hp).mpr (by linarith only [hY])
  refine (poissonMass_mono hRH ha hb t).trans ((poissonMass_half_le hRH hY ht).trans ?_)
  linarith only [Real.sq_sqrt hp, sq_nonneg (Real.sqrt Y - 2), hs]

/-- For y ≥ Y ≥ 1, the tangent line to the exponential bounds y by
Y exp(y-Y). This produces a linear majorant in the height. -/
private theorem log_scale_le {Y y : ℝ} (hY : 1 ≤ Y) (hy : Y ≤ y) : y ≤ Y * Real.exp (y - Y) := by
  have hc := mul_le_mul_of_nonneg_left (Real.add_one_le_exp (y - Y)) (zero_le_one.trans hY)
  linarith only [hc, mul_nonneg (sub_nonneg.mpr hY) (sub_nonneg.mpr hy)]

/-- Above height U, (|t|+2) U/|t| is at most U+2. This comparison
converts the linear bound to the factor used in the kernel tail. -/
private theorem outer_height_le {U t : ℝ} (hU : 0 < U) (ht : U < |t|) :
    (|t| + 2) * (U * |t|⁻¹) ≤ U + 2 := by
  rw [← mul_assoc, mul_inv_le_iff₀ (hU.trans ht)]
  linarith only [ht]

/-- Beyond log height Y ≥ 9, the Poisson mass times U/|t| is
at most (U+2)Y exp(-Y) under RH for a ≤ 1/2 and |t| > U > 0.
Use the linear envelope only above Y. -/
theorem poissonMass_outer (hRH : RiemannHypothesis) {a U Y t : ℝ} (ha : 0 < a) (hb : a ≤ 1 / 2)
    (hU : 0 < U) (hY : 9 ≤ Y) (ht : U < |t|) (hy : Y ≤ Real.log (|t| + 2)) :
    poissonMass a t * (U * |t|⁻¹) ≤ (U + 2) * Y * Real.exp (-Y) := by
  have hp : 0 < |t| + 2 := add_pos (hU.trans ht) zero_lt_two
  have hl :=
    (poissonMass_le_log hRH ha hb (hY.trans hy) le_rfl).trans
      (log_scale_le (by linarith only [hY]) hy)
  rw [sub_eq_add_neg, Real.exp_add, Real.exp_log hp] at hl
  have he := mul_le_mul_of_nonneg_right hl (mul_nonneg hU.le (inv_nonneg.mpr (hU.trans ht).le))
  have hk :=
    mul_le_mul_of_nonneg_right (outer_height_le hU ht)
      (mul_nonneg (show 0 ≤ Y from by linarith only [hY]) (Real.exp_pos (-Y)).le)
  linarith only [he, hk]

/-- A uniform error δ below log height Y and a global error at
most the Poisson mass suffice for a single outer constant. The
maximum avoids adding two bounds valid on disjoint regions. -/
theorem poissonError_outer (hRH : RiemannHypothesis) {a U Y t δ D : ℝ} (ha : 0 < a) (hb : a ≤ 1 / 2)
    (hU : 0 < U) (hY : 9 ≤ Y) (ht : U < |t|) (hm : |D| ≤ poissonMass a t)
    (he : Real.log (|t| + 2) ≤ Y → |D| ≤ δ) :
    |D| * (U * |t|⁻¹) ≤ max δ ((U + 2) * Y * Real.exp (-Y)) := by
  rcases le_total (Real.log (|t| + 2)) Y with hy | hy
  · have hu : U * |t|⁻¹ ≤ 1 :=
      (mul_inv_le_iff₀ (hU.trans ht)).mpr
        (by
          rw [one_mul]; exact ht.le)
    exact le_max_of_le_left ((mul_le_of_le_one_right (abs_nonneg D) hu).trans (he hy))
  · exact
      le_max_of_le_right
        ((mul_le_mul_of_nonneg_right hm (mul_nonneg hU.le (inv_nonneg.mpr (hU.trans ht).le))).trans
          (poissonMass_outer hRH ha hb hU hY ht hy))

end PseudoPrime.AnalyticNumberTheory.RiemannXi
