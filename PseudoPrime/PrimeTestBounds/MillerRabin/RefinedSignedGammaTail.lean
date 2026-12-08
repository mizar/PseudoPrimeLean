/-
Copyright (c) 2026 Mizar. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mizar
-/

module

public import PseudoPrime.PrimeTestBounds.MillerRabin.SplineGammaSpatial
import all PseudoPrime.PrimeTestBounds.MillerRabin.SplineSignedFourier
import all PseudoPrime.PrimeTestBounds.MillerRabin.RefinedSplineClipEnvelope
import PseudoPrime.PrimeTestBounds.MillerRabin.RefinedSplineTranslation

/-! # The signed Gamma contribution at the refined UKT cutoff -/

public section

namespace PseudoPrime.PrimeTestBounds.MillerRabin

/-- Continuity follows from the two translates of the spline convolution. -/
theorem continuous_refined_signed_test (e S : ℝ) :
    Continuous (splineSignedTest (fun u ↦ refinedSplineLinear (u - e / 2)) S) := by
  have hK : Continuous (refinedSplineTranslatedKernel e) :=
    continuous_refined_self_convolution.comp (continuous_id.sub continuous_const)
  have hEq :
    splineSignedTest (fun u ↦ refinedSplineLinear (u - e / 2)) S = fun y ↦
      (refinedSplineTranslatedKernel e (S + y) + refinedSplineTranslatedKernel e (S - y)) / 2 := by
    funext y
    rw [splineSignedTest, refined_shifted_self_convolution, refined_shifted_self_convolution]
  rw [hEq]
  exact
    ((hK.comp ((continuous_const (y := S)).add continuous_id)).add
          (hK.comp ((continuous_const (y := S)).sub continuous_id))).div_const
      2

/-- The signed test inherits the absolute frequency bound of the correlation. -/
theorem refined_signed_fourier_le_corr (e S t : ℝ) :
    ‖splineAngularFourier (splineSignedTest (fun u ↦ refinedSplineLinear (u - e / 2)) S) t‖ ≤
      ‖splineAngularFourier refinedSplineCorrelation t‖ := by
  have hi := refined_shifted_spline_integrable e
  rw [spline_signed_test_fourier hi, Complex.norm_real, Real.norm_eq_abs]
  have h := abs_spline_signed_frequency_le (fun u ↦ refinedSplineLinear (u - e / 2)) S t
  have he := spline_angular_correlation hi t
  change
    splineAngularFourier
        (fun u ↦ ∫ y, refinedSplineLinear (-y - e / 2) * refinedSplineLinear (u - y - e / 2)) t =
      _ at he
  rw [refined_shifted_correlation_eq] at he
  have hNorm := congrArg norm he
  rw [Complex.norm_real, Real.norm_of_nonneg (sq_nonneg _)] at hNorm
  exact h.trans_eq hNorm.symm

/-- Beyond the translated convolution support the value at zero vanishes.
The normalized Gamma term reduces to the negative half-line convolution integral. -/
theorem refined_signed_gamma_pair_spatial {e S K : ℝ} (hS : 50 + e ≤ S) (hK : 0 ≤ K)
    (hFourier : ∀ t : ℝ, ‖splineAngularFourier refinedSplineCorrelation t‖ ≤ K / (1 / 4 + t ^ 2)) :
    let f := splineSignedTest (fun u ↦ refinedSplineLinear (u - e / 2)) S
    ((1 / (2 * Real.pi) : ℝ) •
          AnalyticNumberTheory.RiemannXi.zetaGammaPair (fun x ↦ (f x : ℂ)) (1 / 2)).re =
      -(∫ y in Set.Ioi (0 : ℝ),
          refinedZetaGammaKernel y * refinedSplineTranslatedKernel e (S - y)) := by
  let f := splineSignedTest (fun u ↦ refinedSplineLinear (u - e / 2)) S
  have hc : Continuous f := continuous_refined_signed_test e S
  have hi : MeasureTheory.Integrable (fun x ↦ (f x : ℂ)) :=
    (Complex.continuous_ofReal.comp hc).integrable_of_hasCompactSupport
      ((refined_signed_test_compact hS).comp_left Complex.ofReal_zero)
  dsimp only
  rw [spline_gamma_pair_re_spatial (spline_signed_test_even _ _) hc hi hK
      (fun t ↦ (refined_signed_fourier_le_corr e S t).trans (hFourier t)),
    refined_signed_test_at_zero hS, mul_zero, zero_add, ← MeasureTheory.integral_const_mul, ←
    MeasureTheory.integral_neg]
  apply MeasureTheory.setIntegral_congr_fun measurableSet_Ioi
  intro y hy
  dsimp only
  rw [refined_signed_test_eq_half hS hy.le]
  ring

/-- At the refined UKT shift and logarithmic cutoff, the absolute Gamma
contribution is less than one. -/
theorem refined_signed_gamma_pair_abs_lt_one {S K : ℝ} (hS : 113 ≤ S) (hK : 0 ≤ K)
    (hFourier : ∀ t : ℝ, ‖splineAngularFourier refinedSplineCorrelation t‖ ≤ K / (1 / 4 + t ^ 2)) :
    let f := splineSignedTest (fun u ↦ refinedSplineLinear (u - (155 / 10 ^ 8) / 2)) S
    |((1 / (2 * Real.pi) : ℝ) •
            AnalyticNumberTheory.RiemannXi.zetaGammaPair (fun x ↦ (f x : ℂ)) (1 / 2)).re| <
      1 := by
  dsimp only
  rw [refined_signed_gamma_pair_spatial (by linarith only [hS]) hK hFourier, abs_neg]
  exact refined_signed_gamma_integral_abs_lt_one hS

end PseudoPrime.PrimeTestBounds.MillerRabin
