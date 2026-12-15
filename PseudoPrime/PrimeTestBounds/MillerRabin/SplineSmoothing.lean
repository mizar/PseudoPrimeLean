/-
Copyright (c) 2026 Mizar. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mizar
-/

module

public import PseudoPrime.PrimeTestBounds.MillerRabin.SplineSignedFourier
import all PseudoPrime.PrimeTestBounds.MillerRabin.SplineSignedFourier
public import Mathlib.Analysis.Calculus.ContDiff.Convolution
public import Mathlib.Analysis.Calculus.BumpFunction.Convolution

/-! # Smooth approximations to the spline explicit-formula tests -/

public section

namespace PseudoPrime.PrimeTestBounds.MillerRabin

/-- Angular Fourier transform converts convolution with a real kernel into multiplication. -/
theorem angular_fourier_convolution {k f : ℝ → ℝ} (hk : MeasureTheory.Integrable k)
    (hf : MeasureTheory.Integrable f) (t : ℝ) :
    splineAngularFourier (fun x ↦ ∫ y, k y * f (x - y)) t =
      splineAngularFourier k t * splineAngularFourier f t := by
  have hkc : MeasureTheory.Integrable (fun x ↦ (k x : ℂ)) := Complex.ofRealCLM.integrable_comp hk
  have hfc : MeasureTheory.Integrable (fun x ↦ (f x : ℂ)) := Complex.ofRealCLM.integrable_comp hf
  have h := Real.fourier_mul_convolution_eq hkc hfc (t / (2 * Real.pi))
  change
    FourierTransform.fourier (fun x ↦ ∫ y, (k y : ℂ) * (f (x - y) : ℂ)) (t / (2 * Real.pi)) = _ at h
  simpa only [splineAngularFourier, ← Complex.ofReal_mul, integral_complex_ofReal] using h

/-- Nonnegative kernels of mass one cannot increase the Fourier majorant. -/
theorem angular_fourier_convolution_norm_le {k f : ℝ → ℝ} (hk : MeasureTheory.Integrable k)
    (hf : MeasureTheory.Integrable f) (hn : ∀ y, 0 ≤ k y) (hMass : (∫ y, k y) = 1) (t : ℝ) :
    ‖splineAngularFourier (fun x ↦ ∫ y, k y * f (x - y)) t‖ ≤ ‖splineAngularFourier f t‖ := by
  have hK : ‖splineAngularFourier k t‖ ≤ 1 := by
    unfold splineAngularFourier
    have h := Real.norm_fourier_le_integral_norm (fun y ↦ (k y : ℂ)) (t / (2 * Real.pi))
    simpa only [Complex.norm_real, Real.norm_of_nonneg (hn _), hMass] using h
  rw [angular_fourier_convolution hk hf, norm_mul]
  exact mul_le_of_le_one_left (norm_nonneg _) hK

/-- A unit-mass smooth kernel with outer radius 1/(n+1). -/
noncomputable def splineSmoothBump (n : ℕ) : ContDiffBump (0 : ℝ) where
  rIn := (1 / ((n : ℝ) + 1)) / 2
  rOut := 1 / ((n : ℝ) + 1)
  rIn_pos := half_pos (one_div_pos.mpr (add_pos_of_nonneg_of_pos (Nat.cast_nonneg n) zero_lt_one))
  rIn_lt_rOut :=
    half_lt_self (one_div_pos.mpr (add_pos_of_nonneg_of_pos (Nat.cast_nonneg n) zero_lt_one))

/-- Smooth a real test by convolution with the centered normalized bump. -/
noncomputable def splineSmooth (f : ℝ → ℝ) (n : ℕ) (x : ℝ) : ℝ :=
  ∫ y, (splineSmoothBump n).normed MeasureTheory.volume y * f (x - y)

/-- Centered smoothing preserves evenness of the test. -/
theorem spline_smooth_even {f : ℝ → ℝ} (hf : Function.Even f) (n : ℕ) :
    Function.Even (splineSmooth f n) := by
  intro x
  unfold splineSmooth
  rw [←
    MeasureTheory.integral_neg_eq_self
      (fun y : ℝ ↦ (splineSmoothBump n).normed MeasureTheory.volume y * f (-x - y))
      MeasureTheory.volume]
  apply MeasureTheory.integral_congr_ae
  exact
    Filter.Eventually.of_forall fun y ↦ by
      simp only [ContDiffBump.normed_neg, show -x - -y = -(x - y) by ring, hf (x - y)]

/-- Convolution with the bump gives a smooth test at each index. -/
theorem spline_smooth_contDiff {f : ℝ → ℝ} (hf : MeasureTheory.Integrable f) (n : ℕ) :
    ContDiff ℝ (↑(⊤ : ℕ∞)) (splineSmooth f n) :=
  (splineSmoothBump n).hasCompactSupport_normed.contDiff_convolution_left
    (ContinuousLinearMap.lsmul ℝ ℝ) (splineSmoothBump n).contDiff_normed hf.locallyIntegrable

/-- Smoothing preserves compact support of the test. -/
theorem spline_smooth_compact {f : ℝ → ℝ} (hf : HasCompactSupport f) (n : ℕ) :
    HasCompactSupport (splineSmooth f n) :=
  (splineSmoothBump n).hasCompactSupport_normed.convolution (ContinuousLinearMap.lsmul ℝ ℝ) hf

/-- The smoothed tests converge pointwise to the continuous test. -/
theorem spline_smooth_tendsto {f : ℝ → ℝ} (hf : Continuous f) (x : ℝ) :
    Filter.Tendsto (fun n : ℕ ↦ splineSmooth f n x) Filter.atTop (nhds (f x)) :=
  ContDiffBump.convolution_tendsto_right_of_continuous (μ := MeasureTheory.volume) (φ :=
    splineSmoothBump) tendsto_one_div_add_atTop_nhds_zero_nat hf x

/-- The smoothed tests vanish outside the original support radius enlarged by one. -/
theorem spline_smooth_zero_outside {f : ℝ → ℝ} {R : ℝ} (hf : ∀ x, R < |x| → f x = 0) (n : ℕ) {x : ℝ}
    (hx : R + 1 < |x|) : splineSmooth f n x = 0 := by
  unfold splineSmooth
  suffices h :
    (fun y : ℝ ↦
        (splineSmoothBump n).normed MeasureTheory.volume y * f (x - y)) =ᵐ[MeasureTheory.volume]
      (fun _ : ℝ ↦ (0 : ℝ))
    by simpa only [MeasureTheory.integral_zero] using MeasureTheory.integral_congr_ae h
  exact
    Filter.Eventually.of_forall fun y ↦ by
      dsimp only
      by_cases hy : |y| < (splineSmoothBump n).rOut
      · have hr : (splineSmoothBump n).rOut ≤ 1 := by
          change 1 / ((n : ℝ) + 1) ≤ 1
          exact
            (div_le_one (add_pos_of_nonneg_of_pos (Nat.cast_nonneg n) zero_lt_one)).mpr
              (le_add_of_nonneg_left (Nat.cast_nonneg n))
        have ht := norm_add_le (x - y) y
        simp only [Real.norm_eq_abs] at ht
        rw [sub_add_cancel] at ht
        rw [hf (x - y) (by linarith only [hx, hy, hr, ht]), mul_zero]
      · have hK : (splineSmoothBump n).normed MeasureTheory.volume y = 0 := by
          apply Function.notMem_support.mp
          rw [ContDiffBump.support_normed_eq, Metric.mem_ball, Real.dist_eq, sub_zero]
          exact hy
        rw [hK, zero_mul]

/-- Nonnegative mass-one smoothing preserves a uniform bound in real space. -/
theorem spline_smooth_abs_le {f : ℝ → ℝ} {C : ℝ} (hf : ∀ x, |f x| ≤ C) (n : ℕ) (x : ℝ) :
    |splineSmooth f n x| ≤ C := by
  let k := (splineSmoothBump n).normed MeasureTheory.volume
  have hk : MeasureTheory.Integrable k := (splineSmoothBump n).integrable_normed
  have hn := (splineSmoothBump n).nonneg_normed (μ := MeasureTheory.volume)
  have hM : (∫ y, k y) = 1 := (splineSmoothBump n).integral_normed
  change |∫ y, k y * f (x - y)| ≤ C
  rw [← Real.norm_eq_abs]
  calc
    _ ≤ ∫ y, C * k y :=
      MeasureTheory.norm_integral_le_of_norm_le (hk.const_mul C)
        (Filter.Eventually.of_forall fun y ↦ by
          rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (hn y), mul_comm C]
          exact mul_le_mul_of_nonneg_left (hf (x - y)) (hn y))
    _ = _ := by rw [MeasureTheory.integral_const_mul, hM, mul_one]

end PseudoPrime.PrimeTestBounds.MillerRabin
