/-
Copyright (c) 2026 Mizar. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mizar
-/

module

public import PseudoPrime.AnalyticNumberTheory.RiemannZeta.ChebyshevScale
import Mathlib.Analysis.Fourier.Inversion
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # A fixed number of integrals for every spectral index -/

@[expose] public section

namespace PseudoPrime.AnalyticNumberTheory.RiemannZeta

/-- The reference real bump has inner radius one half and outer
radius one. For a fixed bump base every log window is obtained from
this reference by scaling its outer radius. -/
noncomputable def psiUnitWindow : ContDiffBump (0 : ℝ) :=
  ⟨1 / 2, 1, half_pos one_pos, half_lt_self one_pos⟩

/-- When the inner radius is half the outer radius d, the bump value
at y is the unit value at y over d. Check the
ratio of the radii and simplify the dilation of the real coordinate. -/
theorem psiWindow_dilate {w : ContDiffBump (0 : ℝ)} {d : ℝ} (hd : 0 < d) (hi : w.rIn = d / 2)
    (ho : w.rOut = d) (y : ℝ) : w y = psiUnitWindow (y / d) := by
  have he : d / (d / 2) = 2 := by rw [div_div_eq_mul_div, mul_comm, mul_div_cancel_right₀ _ hd.ne']
  rw [w.apply, psiUnitWindow.apply, hi, ho, he]
  dsimp only [psiUnitWindow]
  rw [sub_zero, sub_zero, smul_eq_mul, smul_eq_mul, inv_div, inv_div,
    show (1 : ℝ) / (1 / 2) = 2 by norm_num only]
  congr 1
  ring

/-- A scaled bump with outer radius d and inner radius d over two
has integral d times the unit integral. Substitute the dilation before
normalizing the weight. -/
private theorem psi_window_integral {w : ContDiffBump (0 : ℝ)} {d : ℝ} (hd : 0 < d)
    (hi : w.rIn = d / 2) (ho : w.rOut = d) : (∫ y : ℝ, w y) = d * ∫ y : ℝ, psiUnitWindow y := by
  simp only [psiWindow_dilate hd hi ho]
  rw [MeasureTheory.Measure.integral_comp_div, abs_of_pos hd, smul_eq_mul]

/-- For a bump with radii d over two and d, the normalized complex
weight at y is the unit weight at y over d divided by d. Use the
integral scaling to cancel the normalizing constant. -/
theorem psiWeight_dilate {w : ContDiffBump (0 : ℝ)} {d : ℝ} (hd : 0 < d) (hi : w.rIn = d / 2)
    (ho : w.rOut = d) (y : ℝ) : psiWeight w y = psiWeight psiUnitWindow (y / d) / (d : ℂ) := by
  rw [psiWeight, psiWeight, ContDiffBump.normed_def, ContDiffBump.normed_def,
    psi_window_integral hd hi ho, psiWindow_dilate hd hi ho, mul_comm d, ← div_div,
    Complex.ofReal_div]

/-- Rescaling the normalized weight by d rescales its Fourier argument
by d without an extra factor. Change variables in the real Fourier
integral and use positivity of d to remove the Jacobian. -/
theorem psiWeight_fourier_dilate {w : ContDiffBump (0 : ℝ)} {d : ℝ} (hd : 0 < d)
    (hi : w.rIn = d / 2) (ho : w.rOut = d) (t : ℝ) :
    FourierTransform.fourier (psiWeight w) t =
      FourierTransform.fourier (psiWeight psiUnitWindow) (d * t) := by
  let f (y : ℝ) :=
    Complex.exp (↑(-2 * Real.pi * y * (d * t)) * Complex.I) * psiWeight psiUnitWindow y
  have he (y : ℝ) : -2 * Real.pi * (y / d) * (d * t) = -2 * Real.pi * y * t := by
    rw [← mul_assoc, mul_assoc (-2 * Real.pi), div_mul_cancel₀ _ hd.ne']
  rw [Real.fourier_real_eq_integral_exp_smul, Real.fourier_real_eq_integral_exp_smul]
  refine Eq.trans (b := ∫ y : ℝ, f (y / d) / (d : ℂ)) ?_ ?_
  · refine MeasureTheory.integral_congr_ae (Filter.Eventually.of_forall fun y => ?_)
    dsimp only [f, smul_eq_mul]
    rw [he, psiWeight_dilate hd hi ho, mul_div_assoc]
  · rw [MeasureTheory.integral_div, MeasureTheory.Measure.integral_comp_div f, abs_of_pos hd,
      Complex.real_smul, mul_div_cancel_left₀ _ (Complex.ofReal_ne_zero.mpr hd.ne')]
    rfl

/-- The fixed weight constant is the absolute first moment of the
Fourier transform of the normalized bump of outer radius one. This
single real constant suffices for every precision and window length. -/
noncomputable def psiUnitMoment : ℝ :=
  psiMoment (FourierTransform.fourier (psiWeight psiUnitWindow)) 0

/-- At outer radius d and inner radius d over two, the Fourier moment
is the unit moment divided by d squared. Rescale the frequency and
the linear weight separately. Thus no new weight integrals are needed
as x varies. -/
theorem psiWeight_moment_eq {w : ContDiffBump (0 : ℝ)} {d : ℝ} (hd : 0 < d) (hi : w.rIn = d / 2)
    (ho : w.rOut = d) :
    psiMoment (FourierTransform.fourier (psiWeight w)) 0 = psiUnitMoment / d ^ 2 := by
  let f := psiWeighted (FourierTransform.fourier (psiWeight psiUnitWindow))
  change (∫ t : ℝ, psiWeighted (FourierTransform.fourier (psiWeight w)) t) = (∫ t : ℝ, f t) / d ^ 2
  refine Eq.trans (b := ∫ t : ℝ, f (d * t) / d) ?_ ?_
  · refine MeasureTheory.integral_congr_ae (Filter.Eventually.of_forall fun t => ?_)
    dsimp only [f, psiWeighted]
    rw [psiWeight_fourier_dilate hd hi ho, abs_mul, abs_of_pos hd, mul_assoc,
      mul_div_cancel_left₀ _ hd.ne']
  · rw [MeasureTheory.integral_div, MeasureTheory.Measure.integral_comp_mul_left,
      abs_of_pos (inv_pos.mpr hd), smul_eq_mul, inv_mul_eq_div, div_div, sq]

/-- For distance a and log radius d, evaluate the unit weight transform
at d times the frequency and multiply by the regularized zeta factor.
This spectrum uses no varying smooth function or Chebyshev value. -/
noncomputable def psiUnitSpectrum (a d t : ℝ) : ℂ :=
  FourierTransform.fourier (psiWeight psiUnitWindow) (d * t) *
    psiTransform (↑(1 / 2 + a : ℝ) + (2 * Real.pi * t : ℝ) * Complex.I)

/-- For distance a, precision p and radius d the integer exponent
is the power of two specified by the explicit depth formula with the
rescaled unit moment. This avoids an integral for each new radius. -/
noncomputable def psiIntegralExponent (a p d : ℝ) : ℕ :=
  2 ^ psiDepth p (Real.log (1 + 16 * (psiUnitMoment / d ^ 2) * psiDampingBound a ^ 2) / 2)

/-- Under RH at positive distance a, a normalized bump of radii d over
two and d gives exactly the fixed-depth power integral of the rescaled
unit spectrum. Use the moment scaling and the convolution power theorem
to eliminate both the varying weight and the intermediate correlations. -/
theorem psiSpectralBound_eq_power (hRH : RiemannHypothesis) {a p d : ℝ} (ha : 0 < a)
    {w : ContDiffBump (0 : ℝ)} (hd : 0 < d) (hi : w.rIn = d / 2) (ho : w.rOut = d) :
    psiSpectralBound a p w =
      psiPowerIntegral (psiUnitSpectrum a d) (psiIntegralExponent a p d) := by
  have hb := lt_add_of_pos_right (1 / 2 : ℝ) ha
  have hg : psiSpectrum (1 / 2 + a) w = psiUnitSpectrum a d := by
    funext t
    rw [psiSpectrum, psiUnitSpectrum, psiWeight_fourier_dilate hd hi ho]
  rw [psiSpectralBound,
    psiMassRoot_eq_power (psiSpectrum_integrable hRH hb w) (psiSpectrum_continuous hRH hb w)
      (psiSpectrum_fourier_integrable hRH hb w),
    hg, psiLogLoss, psiWeight_moment_eq hd hi ho, psiIntegralExponent]

/-- For positive x and slope a, under RH the scaled test consists of
an elementary exponential and a power integral at radius half the log
ratio from x to x plus sqrt x. This explicit expression is the same
function that occurs in the all-real coefficient criteria. -/
theorem psiScaleBound_eq_power (hRH : RiemannHypothesis) {x a : ℝ} (hx : 0 < x) (ha : 0 < a) :
    psiScaleBound a x =
      let d := (Real.log (x + Real.sqrt x) - Real.log x) / 2
      Real.exp (a * Real.log x) *
        psiPowerIntegral (psiUnitSpectrum a d) (psiIntegralExponent a (Real.log x) d) := by
  have hs := Real.sqrt_pos.mpr hx
  have hd := half_pos (sub_pos.mpr (Real.log_lt_log hx (lt_add_of_pos_right x hs)))
  rw [psiScaleBound_eq hx, psiSpectralBound_eq_power hRH ha hd rfl rfl]

end PseudoPrime.AnalyticNumberTheory.RiemannZeta
