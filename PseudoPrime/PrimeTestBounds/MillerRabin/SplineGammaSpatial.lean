/-
Copyright (c) 2026 Mizar. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mizar
-/

module

public import PseudoPrime.Compat.Exponential
public import PseudoPrime.PrimeTestBounds.MillerRabin.SplineGammaFourier
import all PseudoPrime.PrimeTestBounds.MillerRabin.SplineGammaFourier
public import PseudoPrime.PrimeTestBounds.MillerRabin.RefinedSplineGammaTail
import all PseudoPrime.PrimeTestBounds.MillerRabin.RefinedSplineGammaTail
import PseudoPrime.AnalyticNumberTheory.DirichletL.GammaFactorLogDeriv
import PseudoPrime.AnalyticNumberTheory.Gamma.DigammaVerticalCorrection
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
import Mathlib.Analysis.Fourier.Inversion
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.Prod

/-! # Spatial representation of the spline Gamma term -/

public section

namespace PseudoPrime.PrimeTestBounds.MillerRabin

private theorem angular_inv_integral {f : ℝ → ℝ} (hf : MeasureTheory.Integrable (fun x ↦ (f x : ℂ)))
    (hc : Continuous (fun x ↦ (f x : ℂ))) (hF : MeasureTheory.Integrable (splineAngularFourier f))
    (y : ℝ) :
    (∫ t : ℝ, Complex.exp (((t * y : ℝ) : ℂ) * Complex.I) * splineAngularFourier f t) =
      ((2 * Real.pi * f y : ℝ) : ℂ) := by
  let g (x : ℝ) : ℂ := f x
  let d : ℝ := 2 * Real.pi
  let H (t : ℝ) : ℂ := Complex.exp (((t * y : ℝ) : ℂ) * Complex.I) * splineAngularFourier f t
  have hd : 0 < d := mul_pos (by norm_num only) Real.pi_pos
  have hg : MeasureTheory.Integrable (FourierTransform.fourier g) := by
    apply (MeasureTheory.integrable_comp_mul_left_iff _ (inv_ne_zero hd.ne')).mp
    unfold splineAngularFourier at hF
    simpa only [g, d, mul_comm (2 * Real.pi)⁻¹, ← div_eq_mul_inv] using hF
  have hInv := hf.fourierInv_fourier_eq hg hc.continuousAt (v := y)
  rw [Real.fourierInv_eq'] at hInv
  have hScale := MeasureTheory.Measure.integral_comp_mul_left H d
  have hPoint (t : ℝ) :
    H (d * t) =
      Complex.exp (((2 * Real.pi * inner ℝ t y : ℝ) : ℂ) * Complex.I) •
        FourierTransform.fourier g t := by
    simp only [H, g, d, splineAngularFourier, Real.inner_apply, smul_eq_mul,
      mul_div_cancel_left₀ t (show (2 : ℝ) * Real.pi ≠ 0 from hd.ne')]
    simp only [mul_assoc, mul_comm t y]
  simp only [hPoint, abs_of_pos (inv_pos.mpr hd), Complex.real_smul, Complex.ofReal_inv] at hScale
  rw [hInv] at hScale
  have he := congrArg (fun z : ℂ ↦ (d : ℂ) * z) hScale
  rw [← mul_assoc, mul_inv_cancel₀ (Complex.ofReal_ne_zero.mpr hd.ne'), one_mul] at he
  simpa only [H, d, ← Complex.ofReal_mul] using he.symm

/-- Cosine inversion in angular frequency for a real even integrable test. -/
theorem refined_cosine_inversion {f : ℝ → ℝ} (he : Function.Even f)
    (hf : MeasureTheory.Integrable (fun x ↦ (f x : ℂ))) (hc : Continuous (fun x ↦ (f x : ℂ)))
    (hF : MeasureTheory.Integrable (splineAngularFourier f)) (y : ℝ) :
    (∫ t : ℝ, Real.cos (t * y) * (splineAngularFourier f t).re) = 2 * Real.pi * f y := by
  let H (t : ℝ) := Complex.exp (((t * y : ℝ) : ℂ) * Complex.I) * splineAngularFourier f t
  have hMeas : MeasureTheory.AEStronglyMeasurable H MeasureTheory.volume := by
    have hE : Continuous (fun t : ℝ ↦ Complex.exp (((t * y : ℝ) : ℂ) * Complex.I)) := by fun_prop
    exact hE.aestronglyMeasurable.mul hF.aestronglyMeasurable
  have hH : MeasureTheory.Integrable H := by
    apply hF.norm.mono' hMeas
    refine Filter.Eventually.of_forall (fun t ↦ ?_)
    simp only [H, norm_mul, Complex.norm_exp, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
      Complex.I_re, Complex.I_im, mul_zero, zero_mul, sub_zero, Real.exp_zero, one_mul, le_refl]
  have hReal (t : ℝ) : (H t).re = Real.cos (t * y) * (splineAngularFourier f t).re := by
    simp only [H, Complex.mul_re, angular_fourier_im_zero he, mul_zero, sub_zero, Complex.exp_re,
      Complex.mul_im, Complex.I_re, Complex.I_im, Complex.ofReal_re, Complex.ofReal_im, one_mul,
      mul_one, add_zero, Real.exp_zero]
  calc
    _ = ∫ t : ℝ, (H t).re :=
      MeasureTheory.integral_congr_ae (Filter.Eventually.of_forall fun t ↦ (hReal t).symm)
    _ = (∫ t : ℝ, H t).re := by simpa only [RCLike.re_to_complex] using integral_re hH
    _ = _ := by rw [angular_inv_integral hf hc hF, Complex.ofReal_re]

/-- The real resolvent increment associated with the nth gamma pole on the critical line. -/
noncomputable def refinedGammaPoleIncrement (n : ℕ) (t : ℝ) : ℝ :=
  let a := 2 * (n : ℝ) + 1 / 2
  1 / a - a / (a ^ 2 + t ^ 2)

/-- Rescaling the two denominators gives half the digamma summand at frequency `t / 2`. -/
private theorem gamma_pole_half_correction (n : ℕ) (t : ℝ) :
    refinedGammaPoleIncrement n t =
      (1 / 2 : ℝ) *
        ((t / 2) ^ 2 / ((1 / 4 + (n : ℝ)) * ((1 / 4 + (n : ℝ)) ^ 2 + (t / 2) ^ 2))) := by
  have h : 0 < (1 / 4 : ℝ) + (n : ℝ) :=
    add_pos_of_pos_of_nonneg (by norm_num only) (Nat.cast_nonneg _)
  have h' : 0 < 2 * (n : ℝ) + 1 / 2 := by linarith only [h]
  have hq : 0 < ((1 / 4 : ℝ) + (n : ℝ)) ^ 2 + (t / 2) ^ 2 :=
    add_pos_of_pos_of_nonneg (sq_pos_of_pos h) (sq_nonneg _)
  have hq' : 0 < (2 * (n : ℝ) + 1 / 2) ^ 2 + t ^ 2 :=
    add_pos_of_pos_of_nonneg (sq_pos_of_pos h') (sq_nonneg _)
  unfold refinedGammaPoleIncrement
  dsimp only
  rw [div_sub_div _ _ h'.ne' hq'.ne', ← mul_div_assoc,
    div_eq_div_iff (mul_ne_zero h'.ne' hq'.ne') (mul_ne_zero h.ne' hq.ne')]
  ring

/-- The half-argument digamma increment is twice the sum of the resolvent increments. -/
theorem refined_digamma_increment_eq (t : ℝ) :
    (Complex.digamma (((1 / 4 : ℝ) : ℂ) + Complex.I * (t / 2 : ℝ))).re -
        (Complex.digamma ((1 / 4 : ℝ) : ℂ)).re =
      2 * ∑' n : ℕ, refinedGammaPoleIncrement n t := by
  rw [AnalyticNumberTheory.Gamma.digamma_vertical_re_sub_eq_tsum (a := (1 / 4 : ℝ)) (t := t / 2)
      (by norm_num only),
    ← tsum_mul_left]
  apply tsum_congr
  intro n
  rw [gamma_pole_half_correction, ← mul_assoc]
  norm_num only [mul_one_div, div_self (two_ne_zero : (2 : ℝ) ≠ 0), one_mul]

/-- Express the critical-line gamma logarithmic derivative
as a real constant and a resolvent series. -/
theorem refined_gamma_logDeriv_re (t : ℝ) :
    (logDeriv Complex.Gammaℝ (((1 / 2 : ℝ) : ℂ) + Complex.I * t)).re =
      ((Complex.digamma ((1 / 4 : ℝ) : ℂ)).re - Real.log Real.pi) / 2 +
        ∑' n : ℕ, refinedGammaPoleIncrement n t := by
  let s : ℂ := ((1 / 2 : ℝ) : ℂ) + Complex.I * t
  have hs : s / 2 = ((1 / 4 : ℝ) : ℂ) + Complex.I * (t / 2 : ℝ) := by
    unfold s
    rw [Complex.ofReal_div]
    push_cast
    ring
  have hhalf (m : ℕ) : s / 2 ≠ -(m : ℂ) := by
    intro he
    have hr := congrArg Complex.re he
    rw [hs] at hr
    simp only [Complex.add_re, Complex.ofReal_re, Complex.mul_re, Complex.I_re, Complex.I_im,
      Complex.ofReal_im, zero_mul, Complex.neg_re, Complex.natCast_re] at hr
    linarith only [hr, Nat.cast_nonneg (α := ℝ) m]
  change (logDeriv Complex.Gammaℝ s).re = _
  rw [AnalyticNumberTheory.DirichletL.logDeriv_Gammaℝ_of_half_ne_neg_nat hhalf, hs]
  simp only [Complex.add_re, Complex.div_ofNat_re, Complex.neg_re, Complex.log_ofReal_re]
  linarith only [refined_digamma_increment_eq t]

private theorem exp_cos_re (a t y : ℝ) :
    (Complex.exp ((-(a : ℂ) + Complex.I * t) * y)).re = Real.exp (-a * y) * Real.cos (t * y) := by
  rw [Complex.exp_re]
  simp only [Complex.mul_re, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, Complex.add_re,
    Complex.add_im, Complex.neg_re, Complex.neg_im, Complex.I_re, Complex.I_im, zero_mul, mul_zero,
    one_mul, neg_zero, sub_zero, add_zero, zero_add]

private theorem exp_cos_integrable {a : ℝ} (ha : 0 < a) (t : ℝ) :
    MeasureTheory.IntegrableOn (fun y : ℝ ↦ Real.exp (-a * y) * Real.cos (t * y)) (Set.Ioi 0) := by
  have hz : (-(a : ℂ) + Complex.I * t).re < 0 := by
    simpa only [Complex.add_re, Complex.neg_re, Complex.ofReal_re, Complex.mul_re, Complex.I_re,
      Complex.I_im, Complex.ofReal_im, zero_mul, one_mul, sub_zero, add_zero] using
      neg_neg_of_pos ha
  have hi := integrableOn_exp_mul_complex_Ioi hz 0
  exact hi.re.congr_fun (fun y _ ↦ exp_cos_re a t y) measurableSet_Ioi

/-- The half-line cosine transform of a decaying exponential is the real resolvent. -/
theorem refined_exp_cos_integral {a : ℝ} (ha : 0 < a) (t : ℝ) :
    (∫ y in Set.Ioi (0 : ℝ), Real.exp (-a * y) * Real.cos (t * y)) = a / (a ^ 2 + t ^ 2) := by
  have hz : (-(a : ℂ) + Complex.I * t).re < 0 := by
    simpa only [Complex.add_re, Complex.neg_re, Complex.ofReal_re, Complex.mul_re, Complex.I_re,
      Complex.I_im, Complex.ofReal_im, zero_mul, one_mul, sub_zero, add_zero] using
      neg_neg_of_pos ha
  have hi := integrableOn_exp_mul_complex_Ioi hz 0
  calc
    _ = ∫ y in Set.Ioi (0 : ℝ), (Complex.exp ((-(a : ℂ) + Complex.I * t) * y)).re := by
      exact
        MeasureTheory.setIntegral_congr_fun measurableSet_Ioi (fun y _ ↦ (exp_cos_re a t y).symm)
    _ = (∫ y in Set.Ioi (0 : ℝ), Complex.exp ((-(a : ℂ) + Complex.I * t) * y)).re := by
      simpa only [RCLike.re_to_complex] using (integral_re hi)
    _ = _ := by
      rw [integral_exp_mul_complex_Ioi hz 0, Complex.ofReal_zero, mul_zero, Complex.exp_zero,
        Complex.div_re, Complex.normSq_apply]
      simp only [Complex.add_re, Complex.add_im, Complex.neg_re, Complex.neg_im, Complex.ofReal_re,
        Complex.ofReal_im, Complex.mul_re, Complex.mul_im, Complex.I_re, Complex.I_im,
        Complex.one_re, Complex.one_im, zero_mul, mul_zero, add_zero, one_mul, sub_zero, zero_add,
        neg_zero]
      ring

/-- A gamma-pole increment is the half-line Laplace integral of the cosine difference. -/
theorem refined_gamma_pole_increment_integral (n : ℕ) (t : ℝ) :
    let a := 2 * (n : ℝ) + 1 / 2
    refinedGammaPoleIncrement n t =
      ∫ y in Set.Ioi (0 : ℝ), Real.exp (-a * y) * (1 - Real.cos (t * y)) := by
  let a := 2 * (n : ℝ) + 1 / 2
  have ha : 0 < a :=
    add_pos_of_nonneg_of_pos (mul_nonneg (by norm_num only) (Nat.cast_nonneg _)) (by norm_num only)
  change 1 / a - a / (a ^ 2 + t ^ 2) = _
  simp only [mul_sub, mul_one]
  rw [MeasureTheory.integral_sub (integrableOn_exp_mul_Ioi (neg_neg_of_pos ha) 0)
      (exp_cos_integrable ha t),
    integral_exp_mul_Ioi (neg_neg_of_pos ha) 0, mul_zero, Real.exp_zero,
    refined_exp_cos_integral ha, neg_div_neg_eq]

/-- The pole increments form an absolutely summable series at each fixed frequency. -/
theorem refined_gamma_pole_increment_summable (t : ℝ) :
    Summable (fun n : ℕ ↦ refinedGammaPoleIncrement n t) := by
  refine
    ((AnalyticNumberTheory.Gamma.summable_vertical_digamma_correction (a := (1 / 4 : ℝ)) (t :=
              t / 2) (by norm_num only)).mul_left
          (1 / 2 : ℝ)).congr
      ?_
  exact fun n ↦ (gamma_pole_half_correction n t).symm

private noncomputable def gammaPoleIntegrand (t : ℝ) (n : ℕ) (y : ℝ) : ℝ :=
  Real.exp (-(2 * (n : ℝ) + 1 / 2) * y) * (1 - Real.cos (t * y))

private theorem gamma_pole_integrand_integrable (t : ℝ) (n : ℕ) :
    MeasureTheory.IntegrableOn (gammaPoleIntegrand t n) (Set.Ioi 0) := by
  let a := 2 * (n : ℝ) + 1 / 2
  have ha : 0 < a :=
    add_pos_of_nonneg_of_pos (mul_nonneg (by norm_num only) (Nat.cast_nonneg _)) (by norm_num only)
  have h := (integrableOn_exp_mul_Ioi (neg_neg_of_pos ha) 0).sub (exp_cos_integrable ha t)
  apply h.congr_fun ?_ measurableSet_Ioi
  intro y _
  change
    Real.exp (-a * y) - Real.exp (-a * y) * Real.cos (t * y) =
      Real.exp (-a * y) * (1 - Real.cos (t * y))
  rw [mul_sub, mul_one]

private theorem gamma_pole_integrand_sum (t : ℝ) {y : ℝ} (hy : 0 < y) :
    (∑' n : ℕ, gammaPoleIntegrand t n y) =
      (Real.exp (-y / 2) / (1 - Real.exp (-2 * y))) * (1 - Real.cos (t * y)) := by
  have hr := Real.exp_pos (-2 * y)
  have hr' : Real.exp (-2 * y) < 1 := Real.exp_lt_one_iff.mpr (by linarith only [hy])
  calc
    _ = ∑' n : ℕ, (Real.exp (-y / 2) * (Real.exp (-2 * y)) ^ n) * (1 - Real.cos (t * y)) := by
      apply tsum_congr
      intro n
      unfold gammaPoleIntegrand
      rw [show -(2 * (n : ℝ) + 1 / 2) * y = -y / 2 + (n : ℝ) * (-2 * y) by ring, Real.exp_add,
        Real.exp_natCast_mul]
    _ = _ := by
      rw [tsum_mul_right, tsum_mul_left, tsum_geometric_of_lt_one hr.le hr',
        div_eq_mul_inv (Real.exp (-y / 2)) (1 - Real.exp (-2 * y))]

/-- Sum the pole integrals to obtain the single half-line kernel for the real gamma increment. -/
theorem refined_gamma_pole_sum_integral (t : ℝ) :
    (∑' n : ℕ, refinedGammaPoleIncrement n t) =
      ∫ y in Set.Ioi (0 : ℝ),
        (Real.exp (-y / 2) / (1 - Real.exp (-2 * y))) * (1 - Real.cos (t * y)) := by
  have hNorm (n : ℕ) :
    (∫ y in Set.Ioi (0 : ℝ), ‖gammaPoleIntegrand t n y‖) = refinedGammaPoleIncrement n t := by
    rw [refined_gamma_pole_increment_integral]
    apply MeasureTheory.setIntegral_congr_fun measurableSet_Ioi
    intro y _
    apply Real.norm_of_nonneg
    exact mul_nonneg (Real.exp_pos _).le (sub_nonneg.mpr (Real.cos_le_one _))
  have hs : Summable (fun n : ℕ ↦ ∫ y in Set.Ioi (0 : ℝ), ‖gammaPoleIntegrand t n y‖) :=
    (refined_gamma_pole_increment_summable t).congr (fun n ↦ (hNorm n).symm)
  calc
    _ = ∑' n : ℕ, ∫ y in Set.Ioi (0 : ℝ), gammaPoleIntegrand t n y := by
      exact tsum_congr fun n ↦ refined_gamma_pole_increment_integral n t
    _ = ∫ y in Set.Ioi (0 : ℝ), ∑' n : ℕ, gammaPoleIntegrand t n y :=
      MeasureTheory.integral_tsum_of_summable_integral_norm (gamma_pole_integrand_integrable t) hs
    _ = _ :=
      MeasureTheory.setIntegral_congr_fun measurableSet_Ioi
        (fun _ hy ↦ gamma_pole_integrand_sum t hy)

/-- The cosine difference is bounded by twice the square root of the phase magnitude. -/
theorem refined_one_sub_cos_le (v : ℝ) : 1 - Real.cos v ≤ 2 * Real.sqrt |v| := by
  by_cases h : |v| ≤ 1
  · have hs : Real.sqrt |v| ≤ 1 := by simpa only [Real.sqrt_one] using Real.sqrt_le_sqrt h
    have h0 := Real.sqrt_nonneg |v|
    have hsq := Real.sq_sqrt (abs_nonneg v)
    have hv : v ^ 2 = |v| ^ 2 := (sq_abs v).symm
    have h1 : |v| ^ 2 ≤ |v| := by nlinarith only [mul_nonneg (abs_nonneg v) (sub_nonneg.mpr h)]
    have h2 : |v| ≤ Real.sqrt |v| := by nlinarith only [hsq, mul_nonneg h0 (sub_nonneg.mpr hs)]
    linarith only [Real.one_sub_sq_div_two_le_cos (x := v), hv, h1, h2, h0]
  · have hs : 1 ≤ Real.sqrt |v| := by
      simpa only [Real.sqrt_one] using Real.sqrt_le_sqrt (le_of_not_ge h)
    linarith only [Real.neg_one_le_cos v, hs]

private theorem inverse_gamma_den_le {y : ℝ} (hy : 0 < y) :
    1 / (1 - Real.exp (-2 * y)) ≤ 1 + 1 / (2 * y) := by
  have h2 : 0 < 2 * y := mul_pos two_pos hy
  have hd : 0 < 1 - Real.exp (-2 * y) :=
    sub_pos.mpr (Real.exp_lt_one_iff.mpr (by linarith only [hy]))
  have he : (1 + 2 * y) * Real.exp (-2 * y) ≤ 1 := by
    rw [show -2 * y = -(2 * y) by ring, Real.exp_neg, ← div_eq_mul_inv, div_le_one (Real.exp_pos _)]
    linarith only [Real.add_one_le_exp (2 * y)]
  apply (div_le_iff₀ hd).2
  calc
    1 ≤ ((1 + 2 * y) * (1 - Real.exp (-2 * y))) / (2 * y) := by
      apply (le_div_iff₀ h2).2
      nlinarith only [he]
    _ = (1 + 1 / (2 * y)) * (1 - Real.exp (-2 * y)) := by
      rw [mul_div_right_comm, add_div, div_self h2.ne', add_comm (1 / _)]

/-- A square-root factor makes the real gamma kernel integrable at the origin. -/
theorem refined_gamma_kernel_sqrt_integrable :
    MeasureTheory.IntegrableOn (fun y : ℝ ↦ refinedZetaGammaKernel y * Real.sqrt y)
      (Set.Ioi 0) := by
  let g (y : ℝ) :=
    y ^ (1 / 2 : ℝ) * Real.exp (-(1 / 2) * y) +
      (1 / 2) * (y ^ (-(1 / 2) : ℝ) * Real.exp (-(1 / 2) * y))
  have h1 :
    MeasureTheory.IntegrableOn (fun y : ℝ ↦ y ^ (1 / 2 : ℝ) * Real.exp (-(1 / 2) * y))
      (Set.Ioi 0) := by
    simpa only [Real.rpow_one] using
      (integrableOn_rpow_mul_exp_neg_mul_rpow (s := 1 / 2) (p := 1) (b := 1 / 2) (by norm_num only)
        (by norm_num only) (by norm_num only))
  have h2 :
    MeasureTheory.IntegrableOn (fun y : ℝ ↦ y ^ (-(1 / 2) : ℝ) * Real.exp (-(1 / 2) * y))
      (Set.Ioi 0) := by
    simpa only [Real.rpow_one] using
      (integrableOn_rpow_mul_exp_neg_mul_rpow (s := -(1 / 2)) (p := 1) (b := 1 / 2)
        (by norm_num only) (by norm_num only) (by norm_num only))
  have hg : MeasureTheory.IntegrableOn g (Set.Ioi 0) := h1.add (h2.const_mul _)
  have hm : Measurable (fun y : ℝ ↦ refinedZetaGammaKernel y * Real.sqrt y) := by
    unfold refinedZetaGammaKernel
    fun_prop
  apply hg.mono' hm.aestronglyMeasurable
  filter_upwards [MeasureTheory.ae_restrict_mem measurableSet_Ioi] with y hy
  have hs := Real.sqrt_pos_of_pos hy
  have hquot : (1 + 1 / (2 * y)) * Real.sqrt y = Real.sqrt y + (1 / 2) * (Real.sqrt y)⁻¹ := by
    rw [add_mul, one_mul, ← div_div, div_mul_eq_mul_div]
    congr 1
    have h : (Real.sqrt y)⁻¹ * y = Real.sqrt y := by
      nth_rw 2 [← Real.sq_sqrt hy.le]
      rw [sq, inv_mul_cancel_left₀ hs.ne']
    rw [div_eq_iff hy.ne', mul_assoc, h]
  rw [Real.norm_of_nonneg (mul_nonneg (refined_zeta_gamma_kernel_nonneg hy) (Real.sqrt_nonneg _))]
  calc
    _ ≤ Real.exp (-y / 2) * ((1 + 1 / (2 * y)) * Real.sqrt y) := by
      unfold refinedZetaGammaKernel
      rw [div_eq_mul_inv (Real.exp (-y / 2)), ← one_div, mul_assoc]
      exact
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right (inverse_gamma_den_le hy) hs.le)
          (Real.exp_pos _).le
    _ = g y := by
      dsimp only [g]
      rw [hquot, Real.sqrt_eq_rpow, Real.rpow_neg hy.le, show -y / 2 = -(1 / 2) * y by ring]
      ring

/-- A finite half moment gives absolute integrability of the joint Gamma integrand. -/
theorem refined_gamma_product_integrable {W : ℝ → ℝ} (hW : Measurable W)
    (hm : MeasureTheory.Integrable (fun t ↦ Real.sqrt |t| * |W t|)) :
    MeasureTheory.Integrable
      (fun p : ℝ × ℝ ↦ refinedZetaGammaKernel p.2 * (1 - Real.cos (p.1 * p.2)) * W p.1)
      (MeasureTheory.volume.prod (MeasureTheory.volume.restrict (Set.Ioi (0 : ℝ)))) := by
  let μ := MeasureTheory.volume.restrict (Set.Ioi (0 : ℝ))
  have hD := (hm.const_mul 2).mul_prod refined_gamma_kernel_sqrt_integrable
  have hMeas :
    Measurable
      (fun p : ℝ × ℝ ↦ refinedZetaGammaKernel p.2 * (1 - Real.cos (p.1 * p.2)) * W p.1) := by
    unfold refinedZetaGammaKernel
    fun_prop
  have hp : ∀ᵐ p : ℝ × ℝ ∂MeasureTheory.volume.prod μ, 0 < p.2 := by
    rw [MeasureTheory.Measure.ae_prod_iff_ae_ae (measurableSet_lt measurable_const measurable_snd)]
    exact Filter.Eventually.of_forall (fun _ ↦ MeasureTheory.ae_restrict_mem measurableSet_Ioi)
  apply hD.mono' hMeas.aestronglyMeasurable
  filter_upwards [hp] with p hy
  have hK := refined_zeta_gamma_kernel_nonneg hy
  have hCos := refined_one_sub_cos_le (p.1 * p.2)
  rw [abs_mul, abs_of_pos hy, Real.sqrt_mul (abs_nonneg _)] at hCos
  simp only [Real.norm_eq_abs, abs_mul, abs_of_nonneg hK,
    abs_of_nonneg (sub_nonneg.mpr (Real.cos_le_one _))]
  calc
    _ ≤ refinedZetaGammaKernel p.2 * (2 * (Real.sqrt |p.1| * Real.sqrt p.2)) * |W p.1| :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hCos hK) (abs_nonneg _)
    _ = _ := by ring

/-- A half-moment bound on a Fourier weight justifies swapping the frequency and gamma integrals. -/
theorem refined_gamma_integral_swap {W : ℝ → ℝ} (hW : Measurable W)
    (hm : MeasureTheory.Integrable (fun t ↦ Real.sqrt |t| * |W t|)) :
    (∫ t : ℝ, ∫ y in Set.Ioi (0 : ℝ), refinedZetaGammaKernel y * (1 - Real.cos (t * y)) * W t) =
      ∫ y in Set.Ioi (0 : ℝ), ∫ t : ℝ, refinedZetaGammaKernel y * (1 - Real.cos (t * y)) * W t := by
  exact MeasureTheory.integral_integral_swap (refined_gamma_product_integrable hW hm)

theorem refined_cosine_difference {f : ℝ → ℝ} (he : Function.Even f)
    (hf : MeasureTheory.Integrable (fun x ↦ (f x : ℂ))) (hc : Continuous (fun x ↦ (f x : ℂ)))
    (hF : MeasureTheory.Integrable (splineAngularFourier f)) (y : ℝ) :
    (∫ t : ℝ, (1 - Real.cos (t * y)) * (splineAngularFourier f t).re) =
      2 * Real.pi * (f 0 - f y) := by
  let W (t : ℝ) := (splineAngularFourier f t).re
  have hW : MeasureTheory.Integrable W := hF.re
  have hCos : MeasureTheory.Integrable (fun t ↦ Real.cos (t * y) * W t) := by
    have hC : Continuous (fun t : ℝ ↦ Real.cos (t * y)) := by fun_prop
    apply hW.norm.mono' (hC.aestronglyMeasurable.mul hW.aestronglyMeasurable)
    apply Filter.Eventually.of_forall
    intro t
    change ‖Real.cos (t * y) * W t‖ ≤ ‖W t‖
    rw [norm_mul, Real.norm_eq_abs (Real.cos (t * y))]
    exact mul_le_of_le_one_left (norm_nonneg _) (Real.abs_cos_le_one _)
  have h0 : (∫ t : ℝ, W t) = 2 * Real.pi * f 0 := by
    simpa only [W, mul_zero, Real.cos_zero, one_mul] using refined_cosine_inversion he hf hc hF 0
  change (∫ t : ℝ, (1 - Real.cos (t * y)) * W t) = _
  simp only [sub_mul, one_mul, MeasureTheory.integral_sub hW hCos, h0]
  rw [show (∫ t : ℝ, Real.cos (t * y) * W t) = 2 * Real.pi * f y from
      refined_cosine_inversion he hf hc hF y]
  ring

/-- Transform the frequency integral of the Gamma pole increments to a spatial integral. -/
theorem refined_gamma_pole_integral_transform {f : ℝ → ℝ} (he : Function.Even f)
    (hf : MeasureTheory.Integrable (fun x ↦ (f x : ℂ))) (hc : Continuous (fun x ↦ (f x : ℂ)))
    (hF : MeasureTheory.Integrable (splineAngularFourier f))
    (hW : Measurable (fun t ↦ (splineAngularFourier f t).re))
    (hm : MeasureTheory.Integrable (fun t ↦ Real.sqrt |t| * |(splineAngularFourier f t).re|)) :
    (∫ t : ℝ, (∑' n : ℕ, refinedGammaPoleIncrement n t) * (splineAngularFourier f t).re) =
      2 * Real.pi * (∫ y in Set.Ioi (0 : ℝ), refinedZetaGammaKernel y * (f 0 - f y)) := by
  let W (t : ℝ) := (splineAngularFourier f t).re
  change (∫ t : ℝ, (∑' n : ℕ, refinedGammaPoleIncrement n t) * W t) = _
  have hKernel (y : ℝ) : refinedZetaGammaKernel y = Real.exp (-y / 2) / (1 - Real.exp (-2 * y)) :=
    rfl
  simp only [refined_gamma_pole_sum_integral, ← hKernel, ← MeasureTheory.integral_mul_const]
  change
    (∫ t : ℝ, ∫ y in Set.Ioi (0 : ℝ), refinedZetaGammaKernel y * (1 - Real.cos (t * y)) * W t) = _
  rw [refined_gamma_integral_swap hW hm, ← MeasureTheory.integral_const_mul]
  apply MeasureTheory.integral_congr_ae
  apply Filter.Eventually.of_forall
  intro y
  simp only [mul_assoc, MeasureTheory.integral_const_mul, refined_cosine_difference he hf hc hF]
  ring

/-- Evaluate the real Gamma logarithmic derivative paired with an angular Fourier weight. -/
theorem refined_gamma_logDeriv_integral {f : ℝ → ℝ} (he : Function.Even f)
    (hf : MeasureTheory.Integrable (fun x ↦ (f x : ℂ))) (hc : Continuous (fun x ↦ (f x : ℂ)))
    (hF : MeasureTheory.Integrable (splineAngularFourier f))
    (hW : Measurable (fun t ↦ (splineAngularFourier f t).re))
    (hm : MeasureTheory.Integrable (fun t ↦ Real.sqrt |t| * |(splineAngularFourier f t).re|)) :
    (∫ t : ℝ,
        (logDeriv Complex.Gammaℝ (((1 / 2 : ℝ) : ℂ) + Complex.I * t)).re *
          (splineAngularFourier f t).re) =
      2 * Real.pi *
        (((Complex.digamma ((1 / 4 : ℝ) : ℂ)).re - Real.log Real.pi) / 2 * f 0 +
          ∫ y in Set.Ioi (0 : ℝ), refinedZetaGammaKernel y * (f 0 - f y)) := by
  let c := ((Complex.digamma ((1 / 4 : ℝ) : ℂ)).re - Real.log Real.pi) / 2
  let W (t : ℝ) := (splineAngularFourier f t).re
  have hK (y : ℝ) : refinedZetaGammaKernel y = Real.exp (-y / 2) / (1 - Real.exp (-2 * y)) := rfl
  have hP :
    MeasureTheory.Integrable (fun t : ℝ ↦ (∑' n : ℕ, refinedGammaPoleIncrement n t) * W t) := by
    simpa only [refined_gamma_pole_sum_integral, ← hK, ← MeasureTheory.integral_mul_const] using
      (refined_gamma_product_integrable hW hm).integral_prod_left
  have hC : MeasureTheory.Integrable (fun t ↦ c * W t) := hF.re.const_mul c
  have h0 : (∫ t : ℝ, W t) = 2 * Real.pi * f 0 := by
    simpa only [W, mul_zero, Real.cos_zero, one_mul] using refined_cosine_inversion he hf hc hF 0
  change (∫ t : ℝ, _ * W t) = 2 * Real.pi * (c * f 0 + _)
  simp only [refined_gamma_logDeriv_re, add_mul]
  change (∫ t : ℝ, c * W t + (∑' n : ℕ, refinedGammaPoleIncrement n t) * W t) = _
  rw [MeasureTheory.integral_add hC hP, MeasureTheory.integral_const_mul, h0]
  have hPole := refined_gamma_pole_integral_transform he hf hc hF hW hm
  change (∫ t : ℝ, (∑' n : ℕ, refinedGammaPoleIncrement n t) * W t) = _ at hPole
  rw [hPole]
  ring

/-- For an even continuous integrable real test with inverse-square Fourier
decay, the critical Gamma pair equals a term at zero plus a spatial integral. -/
theorem spline_gamma_pair_re_spatial {f : ℝ → ℝ} (he : Function.Even f) (hc : Continuous f)
    (hi : MeasureTheory.Integrable (fun x ↦ (f x : ℂ))) {K : ℝ} (hK : 0 ≤ K)
    (hdecay : ∀ t, ‖splineAngularFourier f t‖ ≤ K / (1 / 4 + t ^ 2)) :
    ((1 / (2 * Real.pi) : ℝ) •
          AnalyticNumberTheory.RiemannXi.zetaGammaPair (fun x ↦ (f x : ℂ)) (1 / 2)).re =
      ((Complex.digamma ((1 / 4 : ℝ) : ℂ)).re - Real.log Real.pi) * f 0 +
        2 * (∫ y in Set.Ioi (0 : ℝ), refinedZetaGammaKernel y * (f 0 - f y)) := by
  have hCont : Continuous (splineAngularFourier f) := by
    unfold splineAngularFourier
    apply Continuous.comp _ (continuous_id.div_const _)
    exact
      VectorFourier.fourierIntegral_continuous Real.continuous_fourierChar (innerSL ℝ).continuous₂
        hi
  obtain ⟨hF, hm⟩ := refined_gamma_fourier_moments hK hCont.measurable hdecay
  rw [spline_gamma_pair_re he hi hK hdecay,
    refined_gamma_logDeriv_integral he hi (Complex.continuous_ofReal.comp hc) hF
      (Complex.continuous_re.measurable.comp hCont.measurable) hm]
  rw [← mul_assoc, mul_comm 2 Real.pi, ← mul_assoc, one_div, inv_mul_cancel₀ Real.pi_ne_zero,
    one_mul]
  ring

end PseudoPrime.PrimeTestBounds.MillerRabin
