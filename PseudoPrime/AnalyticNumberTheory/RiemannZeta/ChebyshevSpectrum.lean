/-
Copyright (c) 2026 Mizar. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mizar
-/

module

public import PseudoPrime.AnalyticNumberTheory.RiemannZeta.ChebyshevSmooth
public import PseudoPrime.AnalyticNumberTheory.RiemannZeta.ChebyshevMass
import Mathlib.Analysis.Distribution.SchwartzSpace.Fourier
import Mathlib.Analysis.Fourier.Inversion
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # Exact limit for the smooth Chebyshev spectrum -/

@[expose] public section

namespace PseudoPrime.AnalyticNumberTheory.RiemannZeta

/-- For RH and real part above one half the smoothed signal is
integrable. This follows from integrability of the normalized weight
and of the damped signal, and permits Fourier inversion. -/
theorem psiSmoothed_integrable (hRH : RiemannHypothesis) {b : ℝ} (hb : 1 / 2 < b)
    (w : ContDiffBump (0 : ℝ)) : MeasureTheory.Integrable (psiSmoothed b w) := by
  exact
    (psiWeight_integrable w).integrable_convolution (ContinuousLinearMap.mul ℂ ℂ)
      (psiSignal_integrable hRH hb)

/-- The smooth spectrum is continuous on the frequency line for RH
and real part above one half, since it is the Fourier transform of an
integrable smoothed signal. This gives pointwise inversion for powers. -/
theorem psiSpectrum_continuous (hRH : RiemannHypothesis) {b : ℝ} (hb : 1 / 2 < b)
    (w : ContDiffBump (0 : ℝ)) : Continuous (psiSpectrum b w) := by
  rw [← psiSmoothed_fourier hRH hb]
  exact
    VectorFourier.fourierIntegral_continuous Real.continuous_fourierChar (innerSL ℝ).continuous₂
      (psiSmoothed_integrable hRH hb w)

/-- Under RH for real part above one half, the transform of the spectrum
is the reflected smoothed signal. This identification transfers bounds
on every point of the signal to the Fourier supremum. -/
theorem psiSpectrum_fourier (hRH : RiemannHypothesis) {b : ℝ} (hb : 1 / 2 < b)
    (w : ContDiffBump (0 : ℝ)) :
    FourierTransform.fourier (psiSpectrum b w) = fun y => psiSmoothed b w (-y) := by
  funext y
  rw [psiSmoothed_eq_transform hRH hb w, neg_neg]

/-- For real part above one half and RH the transform of the spectrum
is integrable. Reflection preserves the integral of the norm, as needed
in the quantitative estimate on every mass root. -/
theorem psiSpectrum_fourier_integrable (hRH : RiemannHypothesis) {b : ℝ} (hb : 1 / 2 < b)
    (w : ContDiffBump (0 : ℝ)) :
    MeasureTheory.Integrable (FourierTransform.fourier (psiSpectrum b w)) := by
  rw [psiSpectrum_fourier hRH hb]
  exact (psiSmoothed_integrable hRH hb w).comp_neg

/-- The normalized weight has integrable Fourier transform even after
multiplication of the norm by absolute frequency. Apply the Schwartz
moment theorem to the transform of the compactly supported smooth weight. -/
theorem psiWeight_moment_integrable (w : ContDiffBump (0 : ℝ)) :
    MeasureTheory.Integrable (psiWeighted (FourierTransform.fourier (psiWeight w))) := by
  let f := (psiWeight_support w).toSchwartzMap (Complex.ofRealCLM.contDiff.comp w.contDiff_normed)
  have hi := (FourierTransform.fourier f).integrable_pow_mul MeasureTheory.volume 1
  simp only [pow_one, Real.norm_eq_abs] at hi
  exact hi

/-- For real part above one half and RH, each absolute weighted frequency
of the spectrum is bounded by that for the weight times the integral
norm of the signal. Apply the integral bound to its Fourier transform. -/
private theorem psi_spectrum_weight_le (hRH : RiemannHypothesis) {b : ℝ} (hb : 1 / 2 < b)
    (w : ContDiffBump (0 : ℝ)) (t : ℝ) :
    psiWeighted (psiSpectrum b w) t ≤
      psiWeighted (FourierTransform.fourier (psiWeight w)) t * (∫ y : ℝ, ‖psiSignal b y‖) := by
  rw [psiWeighted, psiSpectrum, ← psiSignal_fourier hRH hb, norm_mul, ← mul_assoc]
  exact mul_le_mul_of_nonneg_left (Real.norm_fourier_le_integral_norm _ _) (psiWeighted_nonneg _ _)

/-- Under RH for real part above one half, the spectrum has finite
first moment. Integrate the weighted Fourier estimate, using continuity
of the spectrum for measurability. This verifies the limit hypothesis. -/
theorem psiSpectrum_moment_integrable (hRH : RiemannHypothesis) {b : ℝ} (hb : 1 / 2 < b)
    (w : ContDiffBump (0 : ℝ)) : MeasureTheory.Integrable (psiWeighted (psiSpectrum b w)) := by
  have hm : Continuous (psiWeighted (psiSpectrum b w)) :=
    continuous_id.abs.mul (psiSpectrum_continuous hRH hb w).norm
  refine
    ((psiWeight_moment_integrable w).mul_const (∫ y : ℝ, ‖psiSignal b y‖)).mono'
      hm.aestronglyMeasurable (Filter.Eventually.of_forall fun t => ?_)
  rw [Real.norm_of_nonneg (psiWeighted_nonneg _ _)]
  exact psi_spectrum_weight_le hRH hb w t

/-- Under RH at real part above one half, the first moment of the spectrum
is at most the product of the weight transform moment and the integral
norm of the damped signal. Integrate the pointwise estimate. -/
theorem psiSpectrum_moment_le (hRH : RiemannHypothesis) {b : ℝ} (hb : 1 / 2 < b)
    (w : ContDiffBump (0 : ℝ)) :
    psiMoment (psiSpectrum b w) 0 ≤
      psiMoment (FourierTransform.fourier (psiWeight w)) 0 * (∫ y : ℝ, ‖psiSignal b y‖) := by
  have h :=
    MeasureTheory.integral_mono (psiSpectrum_moment_integrable hRH hb w)
      ((psiWeight_moment_integrable w).mul_const _) (psi_spectrum_weight_le hRH hb w)
  rw [MeasureTheory.integral_mul_const] at h
  exact h

/-- Whenever the damped signal is bounded by a real number, its
smoothed values have norm at most the same number. Bound the integrand
by that number times the normalized nonnegative weight of mass one. -/
theorem psiSmoothed_le {b M : ℝ} (w : ContDiffBump (0 : ℝ)) (h : ∀ y, ‖psiSignal b y‖ ≤ M) (y : ℝ) :
    ‖psiSmoothed b w y‖ ≤ M := by
  rw [psiSmoothed, MeasureTheory.convolution_def]
  refine
    (MeasureTheory.norm_integral_le_of_norm_le (w.integrable_normed.mul_const M)
          (Filter.Eventually.of_forall fun t => ?_)).trans_eq
      ?_
  · rw [ContinuousLinearMap.mul_apply', norm_mul, psiWeight, Complex.norm_real,
      Real.norm_of_nonneg (w.nonneg_normed t)]
    exact mul_le_mul_of_nonneg_left (h _) (w.nonneg_normed t)
  · rw [MeasureTheory.integral_mul_const, w.integral_normed, one_mul]

/-- For real part above one half under RH the infimum of all mass roots
is exactly the supremum of the smoothed absolute error in log coordinates.
Use the Fourier limit theorem and reflection of the position. -/
theorem psiSpectrum_iInf_eq (hRH : RiemannHypothesis) {b : ℝ} (hb : 1 / 2 < b)
    (w : ContDiffBump (0 : ℝ)) :
    (⨅ j : ℕ, psiMassRoot (psiSpectrum b w) j) = ⨆ y : ℝ, ‖psiSmoothed b w y‖ := by
  rw [psiMassRoot_iInf_eq (psiSpectrum_integrable hRH hb w) (psiSpectrum_continuous hRH hb w)
      (psiSpectrum_moment_integrable hRH hb w) (psiSpectrum_fourier_integrable hRH hb w),
    psiSpectrum_fourier hRH hb]
  exact (Equiv.neg ℝ).iSup_comp (g := fun y => ‖psiSmoothed b w y‖)

/-- Every smoothed value has norm bounded by the convolution of the
nonnegative normalized weight and the norm of the signal. Take the
integral triangle inequality before integrating in the position. -/
private theorem psi_smoothed_norm_le (b : ℝ) (w : ContDiffBump (0 : ℝ)) (y : ℝ) :
    ‖psiSmoothed b w y‖ ≤
      MeasureTheory.convolution (w.normed MeasureTheory.volume) (fun t => ‖psiSignal b t‖)
        (ContinuousLinearMap.mul ℝ ℝ) MeasureTheory.volume y := by
  rw [psiSmoothed, MeasureTheory.convolution_def, MeasureTheory.convolution_def]
  refine (MeasureTheory.norm_integral_le_integral_norm _).trans_eq ?_
  refine MeasureTheory.integral_congr_ae (Filter.Eventually.of_forall fun t => ?_)
  simp only [ContinuousLinearMap.mul_apply', norm_mul, psiWeight, Complex.norm_real,
    Real.norm_of_nonneg (w.nonneg_normed t)]

/-- At real part above one half under RH, the integral norm of the
transform of the spectrum is at most that of the damped signal. Reflect
the transform and integrate the positive convolution majorant. -/
theorem psiSpectrum_integral_le (hRH : RiemannHypothesis) {b : ℝ} (hb : 1 / 2 < b)
    (w : ContDiffBump (0 : ℝ)) :
    (∫ y : ℝ, ‖FourierTransform.fourier (psiSpectrum b w) y‖) ≤ ∫ y : ℝ, ‖psiSignal b y‖ := by
  rw [psiSpectrum_fourier hRH hb]
  have h :=
    MeasureTheory.integral_neg_eq_self (fun y => ‖psiSmoothed b w y‖) (μ := MeasureTheory.volume)
  refine h.trans_le ?_
  have hi := (psiSignal_integrable hRH hb).norm
  have hj := w.integrable_normed.integrable_convolution (ContinuousLinearMap.mul ℝ ℝ) hi
  refine
    (MeasureTheory.integral_mono (psiSmoothed_integrable hRH hb w).norm hj
          (psi_smoothed_norm_le b w)).trans_eq
      ?_
  rw [MeasureTheory.integral_convolution _ w.integrable_normed hi, ContinuousLinearMap.mul_apply',
    w.integral_normed, one_mul]

/-- Let M and T be positive bounds for the uniform and integral norms
of the damped signal. Under RH and for real part above one half, if
sixteen times the weight transform moment times T squared is at most
M squared times exp of twice H, the j-th root is bounded by M times
exp of H times the j-th power of three quarters. Use the two integral
estimates to discharge the hypotheses for the spectrum. -/
theorem psiSpectrum_root_le_exp (hRH : RiemannHypothesis) {b : ℝ} (hb : 1 / 2 < b)
    (w : ContDiffBump (0 : ℝ)) {M T H : ℝ} (hm : 0 < M) (ht : 0 < T) (hu : ∀ y, ‖psiSignal b y‖ ≤ M)
    (hi : (∫ y : ℝ, ‖psiSignal b y‖) ≤ T)
    (ha :
      16 * psiMoment (FourierTransform.fourier (psiWeight w)) 0 * T ^ 2 ≤ M ^ 2 * Real.exp (2 * H))
    (j : ℕ) : psiMassRoot (psiSpectrum b w) j ≤ M * Real.exp ((3 / 4) ^ j * H) := by
  refine
    psiMassRoot_le_exp (psiSpectrum_integrable hRH hb w) (psiSpectrum_continuous hRH hb w)
      (psiSpectrum_moment_integrable hRH hb w) (psiSpectrum_fourier_integrable hRH hb w) hm
      (div_pos ht hm) ?_ ?_ ?_ j
  · intro y
    rw [psiSpectrum_fourier hRH hb]
    exact psiSmoothed_le w hu (-y)
  · rw [div_mul_cancel₀ _ hm.ne']
    exact (psiSpectrum_integral_le hRH hb w).trans hi
  · have hmom :=
      (psiSpectrum_moment_le hRH hb w).trans (mul_le_mul_of_nonneg_left hi (psiMoment_nonneg _ _))
    rw [← mul_div_assoc, div_mul_eq_mul_div, div_le_iff₀ hm]
    linarith only [ha, mul_le_mul_of_nonneg_left hmom ht.le]

/-- For real part above one half under RH, if every damped signal value
is bounded by M, then any strictly larger threshold is reached by a
finite mass root. Bound the infimum using the exact supremum formula. -/
theorem psiSpectrum_exists_root (hRH : RiemannHypothesis) {b : ℝ} (hb : 1 / 2 < b)
    (w : ContDiffBump (0 : ℝ)) {M P : ℝ} (hu : ∀ y, ‖psiSignal b y‖ ≤ M) (hp : M < P) :
    ∃ j : ℕ, psiMassRoot (psiSpectrum b w) j < P := by
  rw [← ciInf_lt_iff (psiMassRoot_bddBelow _), psiSpectrum_iInf_eq hRH hb]
  exact (ciSup_le (psiSmoothed_le w hu)).trans_lt hp

/-- Under RH at real part above one half, the mass roots of the smooth
spectrum converge to the supremum of the smoothed absolute error.
Use monotonicity and the exact identity for their infimum. -/
theorem psiSpectrum_tendsto (hRH : RiemannHypothesis) {b : ℝ} (hb : 1 / 2 < b)
    (w : ContDiffBump (0 : ℝ)) :
    Filter.Tendsto (psiMassRoot (psiSpectrum b w)) Filter.atTop
      (nhds (⨆ y : ℝ, ‖psiSmoothed b w y‖)) := by
  rw [← psiSpectrum_iInf_eq hRH hb]
  exact
    tendsto_atTop_ciInf
      (antitone_nat_of_succ_le (psiMassRoot_succ_le (psiSpectrum_integrable hRH hb w)))
      (psiMassRoot_bddBelow _)

/-- For every real x at least two, positive c and positive r at most x,
RH bounds the error by r plus exp c times the square root of x+r times
the infimum of the mass roots. Pass to the decreasing limit in the
finite pointwise estimates at this same x. -/
theorem psi_error_smooth_iInf (hRH : RiemannHypothesis) {x r c : ℝ} (hx : 2 ≤ x) (hr : 0 < r)
    (hrx : r ≤ x) (hc : 0 < c) :
    |Chebyshev.psi x - x| ≤
      r +
        Real.exp c * Real.sqrt (x + r) *
          (⨅ j : ℕ, psiMassRoot (psiSmoothTest (by linarith only [hx] : 0 < x) hr c) j) := by
  have hx0 : 0 < x := two_pos.trans_le hx
  have hi : MeasureTheory.Integrable (psiSmoothTest hx0 hr c) :=
    psiSpectrum_integrable hRH (psiSmoothLine_gt hx hr hc) _
  have h :=
    tendsto_atTop_ciInf (antitone_nat_of_succ_le (psiMassRoot_succ_le hi)) (psiMassRoot_bddBelow _)
  exact
    ge_of_tendsto' ((h.const_mul (Real.exp c * Real.sqrt (x + r))).const_add r)
      (psi_error_smooth hRH hx hr hrx hc)

end PseudoPrime.AnalyticNumberTheory.RiemannZeta
