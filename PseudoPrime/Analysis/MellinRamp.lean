/-
Copyright (c) 2026 Mizar. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mizar
-/

module

public import PseudoPrime.Analysis.MellinWeights
public import PseudoPrime.Analysis.AngularFourier
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # Real-frequency form of the logarithmic Mellin kernel -/

@[expose] public section

namespace PseudoPrime.Analysis

/-- The analytic variable with real part b on a vertical line,
parametrized by the ordinate t. All Fourier integrals here use t
as an angular frequency. -/
noncomputable def linePoint (b t : ℝ) : ℂ :=
  (b : ℂ) + (t : ℂ) * Complex.I

/-- The vertical line has constant real part b since the second
summand is purely imaginary. -/
theorem linePoint_re (b t : ℝ) : (linePoint b t).re = b := by
  simp only [linePoint, Complex.add_re, Complex.ofReal_re, Complex.mul_I_re, Complex.ofReal_im,
    neg_zero, add_zero]

/-- At a positive real part b no point on the line vanishes.
This permits cancellation of the Mellin denominator. -/
theorem linePoint_ne {b : ℝ} (hb : 0 < b) (t : ℝ) : linePoint b t ≠ 0 := by
  exact Complex.ne_zero_of_re_pos ((linePoint_re b t).symm ▸ hb)

/-- A vertical line is continuous as a function of the ordinate.
The complex exponential on this line can be used as a multiplier. -/
theorem continuous_linePoint (b : ℝ) : Continuous (linePoint b) := by
  exact continuous_const.add (Complex.continuous_ofReal.mul continuous_const)

/-- The exponential on the line at a real parameter u has constant
norm exp(bu), independent of the ordinate. -/
theorem norm_line_exp (b t u : ℝ) : ‖Complex.exp (linePoint b t * u)‖ = Real.exp (b * u) := by
  rw [Complex.norm_exp, Complex.mul_re, linePoint_re, Complex.ofReal_re, Complex.ofReal_im,
    mul_zero, sub_zero]

/-- The exponential of su is a real scalar times a phase of
frequency -u. Use this to translate angular transforms. -/
theorem exp_line_eq (b t u : ℝ) :
    Complex.exp (linePoint b t * u) = Real.exp (b * u) * angularPhase t (-u) := by
  rw [angularPhase, Complex.ofReal_exp, ← Complex.exp_add, linePoint, Complex.ofReal_mul, mul_neg,
    neg_neg, Complex.ofReal_mul]
  exact congrArg Complex.exp (by ring)

/-- For an integrable function f, multiplying by exp(su) preserves
integrability and only changes the norm by the constant exp(bu). -/
theorem integrable_line_exp {f : ℝ → ℂ} (hf : MeasureTheory.Integrable f) (b u : ℝ) :
    MeasureTheory.Integrable (fun t => Complex.exp (linePoint b t * u) * f t) := by
  have hc : Continuous (fun t => Complex.exp (linePoint b t * u)) :=
    Complex.continuous_exp.comp ((continuous_linePoint b).mul continuous_const)
  exact hf.bdd_mul hc.aestronglyMeasurable (.of_forall fun t => (norm_line_exp b t u).le)

/-- Multiplication by exp(su) translates the transform by u with
the compensating factor exp(bu). Separate the constant and the phase. -/
theorem angularFourier_line_exp (f : ℝ → ℂ) (b u y : ℝ) :
    angularFourier (fun t => Complex.exp (linePoint b t * u) * f t) y =
      Real.exp (b * u) * angularFourier f (y - u) := by
  have he (t : ℝ) :
    Complex.exp (linePoint b t * u) * f t = Real.exp (b * u) * (f t * angularPhase t (-u)) := by
    rw [exp_line_eq, mul_assoc, mul_comm (angularPhase t (-u))]
  simp only [he, angularFourier_const_mul, angularFourier_modulate, sub_eq_neg_add]

/-- The normalized Mellin kernel exp(su)/(2πs²) on a line of
real part b. The angular transform recovers a one-sided linear
function times the exponential on the real axis. -/
noncomputable def mellinRamp (b u t : ℝ) : ℂ :=
  Complex.exp (linePoint b t * u) * (((1 / (2 * Real.pi) : ℝ) : ℂ) * (linePoint b t)⁻¹ ^ 2)

/-- The normalized ramp is integrable when b > 0 by the existing
vertical inverse-square bound and the constant exponential norm. -/
theorem integrable_mellinRamp {b : ℝ} (hb : 0 < b) (u : ℝ) :
    MeasureTheory.Integrable (mellinRamp b u) := by
  have hi : MeasureTheory.Integrable (fun t => (linePoint b t)⁻¹ ^ 2) :=
    verticalIntegrable_mellinLogKernel hb.ne'
  exact integrable_line_exp (hi.const_mul _) b u

/-- At exp(y) the logarithmic Mellin weight is the positive part
of -y. Split at the origin and simplify the real logarithm. -/
private theorem mellinWeightTwo_exp (y : ℝ) : mellinWeightTwo (Real.exp y) = (max (-y) 0 : ℝ) := by
  rw [mellinWeightTwo_eq_ofReal_neg_log_min (Real.exp_pos y)]
  rcases le_total y 0 with h | h
  · rw [min_eq_left (Real.exp_le_one_iff.mpr h), Real.log_exp, max_eq_left (neg_nonneg.mpr h)]
  · rw [min_eq_right (Real.one_le_exp h), Real.log_one, neg_zero, max_eq_right (neg_nonpos.mpr h)]

/-- Combine the complex power in Mellin inversion with the real
exponential. The remaining imaginary exponential is the Fourier
phase, with normalization 1/(2π). -/
private theorem ramp_phase (b u y t : ℝ) :
    mellinRamp b u t * angularPhase t y =
      (Real.exp (b * y) : ℂ) *
        (((1 / (2 * Real.pi) : ℝ) : ℂ) *
          ((Real.exp (y - u) : ℂ) ^ (-linePoint b t) * (1 / linePoint b t ^ 2))) := by
  have he :
    Complex.exp (linePoint b t * u) * angularPhase t y =
      (Real.exp (b * y) : ℂ) * (Real.exp (y - u) : ℂ) ^ (-linePoint b t) := by
    rw [Complex.cpow_def_of_ne_zero (Complex.ofReal_ne_zero.mpr (Real.exp_pos _).ne'), ←
      Complex.ofReal_log (Real.exp_pos _).le, Real.log_exp, Complex.ofReal_exp, angularPhase, ←
      Complex.exp_add, ← Complex.exp_add, linePoint, Complex.ofReal_mul, Complex.ofReal_sub,
      Complex.ofReal_neg, Complex.ofReal_mul]
    exact congrArg Complex.exp (by ring)
  rw [mellinRamp, mul_right_comm, he, inv_pow, one_div (linePoint b t ^ 2)]
  ring

/-- For positive b the transform of the normalized Mellin ramp
at y is exp(by) max(u-y,0). Specialize logarithmic Mellin inversion
at exp(y-u) and distribute the scalar factors. -/
theorem angularFourier_mellinRamp {b : ℝ} (hb : 0 < b) (u y : ℝ) :
    angularFourier (mellinRamp b u) y = ((Real.exp (b * y) * max (u - y) 0 : ℝ) : ℂ) := by
  have hm := mellinInv_mellinWeightTwo_eq hb (Real.exp_pos (y - u))
  rw [mellinWeightTwo_exp, neg_sub, mellinInv, Complex.real_smul] at hm
  simp only [smul_eq_mul] at hm
  rw [Complex.ofReal_mul, ← hm, angularFourier, ← MeasureTheory.integral_const_mul, ←
    MeasureTheory.integral_const_mul]
  exact MeasureTheory.integral_congr_ae (.of_forall fun t => ramp_phase b u y t)

end PseudoPrime.Analysis
