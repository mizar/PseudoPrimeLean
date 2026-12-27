/-
Copyright (c) 2026 Mizar. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mizar
-/

module

public import PseudoPrime.AnalyticNumberTheory.RiemannXi.MellinGammaPair
public import PseudoPrime.PrimeTestBounds.MillerRabin.SplineSignedFourier
import all PseudoPrime.PrimeTestBounds.MillerRabin.SplineSignedFourier
import PseudoPrime.Analysis.ExplicitLogSqrtAbsorption
import PseudoPrime.AnalyticNumberTheory.DirichletL.GammaFactorVerticalGrowth
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals

/-! # Fourier integrability of the spline Gamma pair -/

public section

namespace PseudoPrime.PrimeTestBounds.MillerRabin

private theorem integrable_gamma_fourier_majorant :
    MeasureTheory.Integrable (fun t : ℝ ↦ (1 + |t|) ^ (-(3 / 2) : ℝ)) := by
  let f (t : ℝ) := (1 + |t|) ^ (-(3 / 2) : ℝ)
  have hp : MeasureTheory.IntegrableOn f (Set.Ioi 0) := by
    have h :=
      integrableOn_add_rpow_Ioi_of_lt (a := -(3 / 2 : ℝ)) (c := 0) (m := 1) (by norm_num only)
        (by norm_num only)
    apply h.congr_fun ?_ measurableSet_Ioi
    intro t ht
    simp only [f, abs_of_pos ht, add_comm t 1]
  have hm : MeasureTheory.IntegrableOn f (Set.Iic 0) := by
    apply
      Iff.mpr
        (integrableOn_Iic_iff_integrableOn_Iio (f := f) (b := (0 : ℝ)) (μ := MeasureTheory.volume))
    have h :=
      (MeasureTheory.MeasurePreserving.integrableOn_comp_preimage
            (MeasureTheory.Measure.measurePreserving_neg
              (MeasureTheory.volume : MeasureTheory.Measure ℝ))
            (Homeomorph.neg ℝ).measurableEmbedding).2
        hp
    change MeasureTheory.IntegrableOn (fun x : ℝ ↦ f (-x)) ((fun x : ℝ ↦ -x) ⁻¹' Set.Ioi 0) at h
    have hSet : ((fun x : ℝ ↦ -x) ⁻¹' Set.Ioi 0) = Set.Iio 0 := by
      ext x
      exact neg_pos
    rw [hSet] at h
    exact h.congr_fun (fun x _ ↦ by simp only [f, abs_neg]) measurableSet_Iio
  have h := hm.union hp
  rw [Set.Iic_union_Ioi, MeasureTheory.integrableOn_univ] at h
  exact h

private theorem gamma_fourier_majorize {K : ℝ} (hK : 0 ≤ K) (t : ℝ) :
    Real.sqrt (1 + |t|) * (K / (1 / 4 + t ^ 2)) ≤ (8 * K) * (1 + |t|) ^ (-(3 / 2) : ℝ) := by
  have hA : 0 < 1 + |t| := add_pos_of_pos_of_nonneg zero_lt_one (abs_nonneg _)
  have hB : 0 < (1 / 4 : ℝ) + t ^ 2 := add_pos_of_pos_of_nonneg (by norm_num only) (sq_nonneg _)
  have hSq : (1 + |t|) ^ 2 ≤ 8 * (1 / 4 + t ^ 2) := by
    nlinarith only [sq_abs t, sq_nonneg (|t| - 1), sq_nonneg t]
  have hDiv : K / (1 / 4 + t ^ 2) ≤ (8 * K) / (1 + |t|) ^ 2 := by
    apply (div_le_div_iff₀ hB (sq_pos_of_pos hA)).2
    calc
      K * (1 + |t|) ^ 2 ≤ K * (8 * (1 / 4 + t ^ 2)) := mul_le_mul_of_nonneg_left hSq hK
      _ = _ := by ring
  calc
    _ ≤ Real.sqrt (1 + |t|) * ((8 * K) / (1 + |t|) ^ 2) :=
      mul_le_mul_of_nonneg_left hDiv (Real.sqrt_nonneg _)
    _ = _ := by
      rw [show (-(3 / 2) : ℝ) = 1 / 2 - 2 by norm_num only, Real.rpow_sub hA, Real.sqrt_eq_rpow,
        Real.rpow_two]
      ring

/-- Inverse-square decay implies both ordinary integrability and the half-moment
used to exchange the Fourier and Gamma integrals. -/
theorem refined_gamma_fourier_moments {F : ℝ → ℂ} {K : ℝ} (hK : 0 ≤ K) (hF : Measurable F)
    (hdecay : ∀ t : ℝ, ‖F t‖ ≤ K / (1 / 4 + t ^ 2)) :
    MeasureTheory.Integrable F ∧ MeasureTheory.Integrable (fun t ↦ Real.sqrt |t| * |(F t).re|) := by
  have hDom := integrable_gamma_fourier_majorant.const_mul (8 * K)
  have hD (t : ℝ) : 0 ≤ K / (1 / 4 + t ^ 2) :=
    div_nonneg hK (add_nonneg (by norm_num only) (sq_nonneg _))
  constructor
  · apply hDom.mono' hF.aestronglyMeasurable
    refine Filter.Eventually.of_forall fun t ↦ ?_
    have hs : 1 ≤ Real.sqrt (1 + |t|) := by
      simpa only [Real.sqrt_one] using
        (Real.sqrt_le_sqrt (le_add_of_nonneg_right (abs_nonneg t) : (1 : ℝ) ≤ 1 + |t|))
    exact (hdecay t).trans ((le_mul_of_one_le_left (hD t) hs).trans (gamma_fourier_majorize hK t))
  · have hm : Measurable (fun t ↦ Real.sqrt |t| * |(F t).re|) := by fun_prop
    apply hDom.mono' hm.aestronglyMeasurable
    refine Filter.Eventually.of_forall fun t ↦ ?_
    rw [Real.norm_of_nonneg (mul_nonneg (Real.sqrt_nonneg _) (abs_nonneg _))]
    exact
      (mul_le_mul (Real.sqrt_le_sqrt (le_add_of_nonneg_left zero_le_one))
            ((Complex.abs_re_le_norm (F t)).trans (hdecay t)) (abs_nonneg _)
            (Real.sqrt_nonneg _)).trans
        (gamma_fourier_majorize hK t)

private theorem gamma_half_weight_bound :
    ∃ A : ℝ,
      0 < A ∧
        ∀ t : ℝ,
          ‖logDeriv Complex.Gammaℝ (((1 / 2 : ℝ) : ℂ) + Complex.I * t)‖ ≤
            (3 * A) * Real.sqrt (1 + |t|) := by
  let χ : DirichletCharacter ℂ 1 := 1
  obtain ⟨A, hA, hb⟩ :=
    AnalyticNumberTheory.DirichletL.gammaLogDeriv_vertical_log χ (σ := 1 / 2) (by norm_num only)
      (by norm_num only)
  have hEq : χ.gammaFactor = Complex.Gammaℝ :=
    funext AnalyticNumberTheory.DirichletL.principal_modulus_one_even.gammaFactor_def
  rw [hEq] at hb
  refine ⟨A, hA, fun t ↦ (hb t).trans ?_⟩
  have h1 : 1 ≤ Real.sqrt (1 + |t|) := by
    simpa only [Real.sqrt_one] using
      Real.sqrt_le_sqrt (le_add_of_nonneg_right (abs_nonneg t) : (1 : ℝ) ≤ 1 + |t|)
  have h2 : Real.sqrt (4 + |t|) ≤ 2 * Real.sqrt (1 + |t|) := by
    have h := Real.sqrt_le_sqrt (show 4 + |t| ≤ 4 * (1 + |t|) by linarith only [abs_nonneg t])
    rwa [Real.sqrt_mul (by norm_num only : (0 : ℝ) ≤ 4), show Real.sqrt 4 = 2 by norm_num only] at h
  have hp : 0 < 4 + |t| := add_pos_of_pos_of_nonneg (by norm_num only) (abs_nonneg _)
  have hL := PseudoPrime.Analysis.log_le_sqrt_of_pos hp
  nlinarith only [hA, h1, h2, hL,
    mul_nonneg hA.le
      (show 0 ≤ 3 * Real.sqrt (1 + |t|) - (Real.log (4 + |t|) + 1) by linarith only [h1, h2, hL])]

private theorem angular_fourier_im_zero {f : ℝ → ℝ} (he : Function.Even f) (t : ℝ) :
    (splineAngularFourier f t).im = 0 := by
  have hEven : splineAngularFourier f (-t) = splineAngularFourier f t := by
    unfold splineAngularFourier
    rw [neg_div, ← Real.fourierInv_eq_fourier_neg, Real.fourierInv_eq_fourier_comp_neg]
    have hfun : (fun x : ℝ ↦ (f (-x) : ℂ)) = fun x : ℝ ↦ (f x : ℂ) := by
      funext x
      exact congrArg Complex.ofReal (he x)
    rw [hfun]
  have h := congrArg Complex.im ((spline_angular_fourier_neg f t).symm.trans hEven)
  rw [Complex.conj_im] at h
  linarith only [h]

/-- Combine the gamma and Fourier estimates into the integrable majorant for both the
original and smoothed transforms. Nonnegativity of the second factor preserves the first bound. -/
private theorem gamma_fourier_product_le {A K t u v : ℝ} (hA : 0 < A) (hK : 0 ≤ K)
    (hu : u ≤ 3 * A * Real.sqrt (1 + |t|)) (hv : v ≤ K / (1 / 4 + t ^ 2)) (hv0 : 0 ≤ v) :
    u * v ≤ 3 * A * (8 * K) * (1 + |t|) ^ (-(3 / 2) : ℝ) := by
  have h3 := mul_nonneg (by norm_num only : (0 : ℝ) ≤ 3) hA.le
  have h := mul_le_mul hu hv hv0 (mul_nonneg h3 (Real.sqrt_nonneg _))
  rw [mul_assoc (3 * A)] at h
  exact
    h.trans
      ((mul_le_mul_of_nonneg_left (gamma_fourier_majorize hK t) h3).trans_eq (mul_assoc _ _ _).symm)

/-- The normalized Gamma pair has real part given by the product of the
real Gamma logarithmic derivative and the real Fourier weight. -/
theorem spline_gamma_pair_re {f : ℝ → ℝ} (he : Function.Even f)
    (hi : MeasureTheory.Integrable (fun x ↦ (f x : ℂ))) {K : ℝ} (hK : 0 ≤ K)
    (hF : ∀ t, ‖splineAngularFourier f t‖ ≤ K / (1 / 4 + t ^ 2)) :
    ((1 / (2 * Real.pi) : ℝ) •
          AnalyticNumberTheory.RiemannXi.zetaGammaPair (fun x ↦ (f x : ℂ)) (1 / 2)).re =
      (1 / Real.pi) *
        (∫ t : ℝ,
          (logDeriv Complex.Gammaℝ (((1 / 2 : ℝ) : ℂ) + Complex.I * t)).re *
            (splineAngularFourier f t).re) := by
  let G (t : ℝ) := logDeriv Complex.Gammaℝ (((1 / 2 : ℝ) : ℂ) + Complex.I * t)
  let F := splineAngularFourier f
  have hEven (x : ℝ) : (f (-x) : ℂ) = f x := congrArg Complex.ofReal (he x)
  have hCont : Continuous F := by
    unfold F splineAngularFourier
    apply Continuous.comp _ (continuous_id.div_const _)
    exact
      VectorFourier.fourierIntegral_continuous Real.continuous_fourierChar (innerSL ℝ).continuous₂
        hi
  let χ : DirichletCharacter ℂ 1 := 1
  have hEq : χ.gammaFactor = Complex.Gammaℝ :=
    funext AnalyticNumberTheory.DirichletL.principal_modulus_one_even.gammaFactor_def
  have hG :=
    AnalyticNumberTheory.DirichletL.continuous_gammaLogDeriv_vertical χ (σ := 1 / 2)
      (by norm_num only)
  rw [hEq] at hG
  obtain ⟨A, hA, hB⟩ := gamma_half_weight_bound
  have hI : MeasureTheory.Integrable (fun t ↦ G t * F t) := by
    apply
      (integrable_gamma_fourier_majorant.const_mul ((3 * A) * (8 * K))).mono'
        (hG.mul hCont).aestronglyMeasurable
    exact
      Filter.Eventually.of_forall fun t ↦ by
        change ‖G t * F t‖ ≤ _
        rw [norm_mul]
        exact gamma_fourier_product_le hA hK (hB t) (hF t) (norm_nonneg _)
  have hReal : (∫ t : ℝ, G t * F t).re = ∫ t : ℝ, (G t).re * (F t).re := by
    have h := integral_re hI
    simp only [RCLike.re_to_complex] at h
    rw [← h]
    apply MeasureTheory.integral_congr_ae
    exact
      Filter.Eventually.of_forall fun t ↦ by
        simp only [Complex.mul_re, F, angular_fourier_im_zero he, mul_zero, sub_zero]
  change
    ((1 / (2 * Real.pi) : ℝ) •
          AnalyticNumberTheory.RiemannXi.zetaGammaPair (fun x ↦ (f x : ℂ)) (1 / 2)).re =
      _
  rw [AnalyticNumberTheory.RiemannXi.zeta_gamma_pair_eq_twice]
  simp only [AnalyticNumberTheory.General.mellin_logarithmicTestWeight_criticalLine
        (fun x ↦ (f x : ℂ)) hEven]
  change ((1 / (2 * Real.pi) : ℝ) • (2 * ∫ t : ℝ, G t * F t)).re = _
  simp only [Complex.real_smul, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
    ← Complex.ofReal_ofNat, zero_mul, sub_zero, hReal]
  ring

end PseudoPrime.PrimeTestBounds.MillerRabin
