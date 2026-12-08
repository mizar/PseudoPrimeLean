/-
Copyright (c) 2026 Mizar. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mizar
-/

module

public import PseudoPrime.PrimeTestBounds.MillerRabin.SplineZetaFormula
public import PseudoPrime.PrimeTestBounds.MillerRabin.RefinedSplineZetaGamma
import all PseudoPrime.PrimeTestBounds.MillerRabin.SplineFormulaLimits
import all PseudoPrime.PrimeTestBounds.MillerRabin.SplineMellinLimits
import all PseudoPrime.PrimeTestBounds.MillerRabin.RefinedSplineAppendixEnvelope
import all PseudoPrime.PrimeTestBounds.MillerRabin.RefinedSplineZetaGamma
import all PseudoPrime.PrimeTestBounds.MillerRabin.RefinedSplineGammaTail

/-! # Complex explicit formula and real Gamma term for the Appendix A test -/

public section

namespace PseudoPrime.PrimeTestBounds.MillerRabin

/-- Apply the continuous explicit formula to the actual Appendix A test,
using its continuity and the inverse-square Fourier majorant. -/
theorem refined_appendix_complex_formula (hRH : RiemannHypothesis) {S K : ℝ}
    (hc : Continuous (refinedAppendixZetaTest S)) (hK : 0 ≤ K)
    (hF : ∀ t : ℝ, ‖splineAngularFourier (refinedAppendixZetaTest S) t‖ ≤ K / (1 / 4 + t ^ 2)) :
    splineZetaArithmetic (refinedAppendixZetaTest S) =
      ((2 : ℝ) : ℂ) *
            AnalyticNumberTheory.General.fourierLaplace (fun y ↦ (refinedAppendixZetaTest S y : ℂ))
              (Complex.I * ((1 / (4 * Real.pi) : ℝ) : ℂ)) +
          (1 / (2 * Real.pi) : ℝ) •
            AnalyticNumberTheory.RiemannXi.zetaGammaPair (fun y ↦ (refinedAppendixZetaTest S y : ℂ))
              (1 / 2) -
        ∑' ρ : AnalyticNumberTheory.RiemannXi.Zero,
          (AnalyticNumberTheory.RiemannXi.riemannXiZeroMultiplicity (ρ : ℂ) : ℂ) *
            AnalyticNumberTheory.General.fourierLaplace (fun y ↦ (refinedAppendixZetaTest S y : ℂ))
              (AnalyticNumberTheory.General.mellinFourierFrequency (ρ : ℂ)) := by
  let f := refinedAppendixZetaTest S
  have hEven : Function.Even f := fun y ↦ by simp only [f, refinedAppendixZetaTest, abs_neg]
  have hcs : HasCompactSupport f := compact_support_refined_appendix_zeta_test S
  obtain ⟨C, hC⟩ := (hc.norm.bddAbove_range_of_hasCompactSupport hcs.norm)
  have hBound (x : ℝ) : |f x| ≤ C := by
    rw [← Real.norm_eq_abs]
    exact hC (Set.mem_range_self x)
  let R := S + 13 / 2 - 155 / 10 ^ 8
  have hOut (y : ℝ) (hy : R < |y|) : f y = 0 := by
    have hleft : S - |y| < 155 / 10 ^ 8 - 13 / 2 := by
      dsimp only [R] at hy; linarith only [hy]
    have hneg := hleft.trans (by norm_num only : (155 / 10 ^ 8 - 13 / 2 : ℝ) < 0)
    simp only [f, refinedAppendixZetaTest, refinedAppendixRemainder,
      refined_appendix_envelope_zero_left hleft, ite_eq_right hneg.not_ge, sub_zero]
  have h :=
    spline_zeta_explicit_formula hRH hEven hc (hc.integrable_of_hasCompactSupport hcs) hcs hOut
      hBound hK hF
  have hEvenC (x : ℝ) : (f (-x) : ℂ) = f x := congrArg Complex.ofReal (hEven x)
  have hFreq :
    AnalyticNumberTheory.General.mellinFourierFrequency 1 =
      -(Complex.I * ((1 / (4 * Real.pi) : ℝ) : ℂ)) := by
    apply Complex.ext
    · simp only [AnalyticNumberTheory.General.mellinFourierFrequency_re, Complex.one_im, zero_div,
        Complex.mul_re, Complex.I_re, Complex.ofReal_im, zero_mul, mul_zero, sub_zero,
        Complex.neg_re, neg_zero]
    · simp only [AnalyticNumberTheory.General.mellinFourierFrequency_im, Complex.one_re,
        Complex.mul_im, Complex.I_re, Complex.ofReal_im, Complex.I_im, Complex.ofReal_re, zero_mul,
        one_mul, zero_add, Complex.neg_im]
      field_simp [Real.pi_ne_zero]
      ring
  simp only [splineZetaMellinZeros,
    AnalyticNumberTheory.General.mellin_logarithmicTestWeight_eq_fourierLaplace (fun x ↦ (f x : ℂ))
        hEvenC,
    hFreq, AnalyticNumberTheory.General.fourierLaplace_neg (fun x ↦ (f x : ℂ)) hEvenC] at h
  change _ = (2 : ℂ) * _ + _ - _
  linear_combination h

/-- The Gamma pair for the Appendix A test is twice its real spatial term. -/
theorem refined_appendix_gamma_pair_re {S K : ℝ} (hc : Continuous (refinedAppendixZetaTest S))
    (hK : 0 ≤ K)
    (hF : ∀ t : ℝ, ‖splineAngularFourier (refinedAppendixZetaTest S) t‖ ≤ K / (1 / 4 + t ^ 2)) :
    ((1 / (2 * Real.pi) : ℝ) •
          AnalyticNumberTheory.RiemannXi.zetaGammaPair (fun x ↦ (refinedAppendixZetaTest S x : ℂ))
            (1 / 2)).re =
      2 *
        refinedAppendixZetaGamma ((Complex.digamma ((1 / 4 : ℝ) : ℂ)).re - Real.log Real.pi) S := by
  have hI : MeasureTheory.Integrable (fun x ↦ (refinedAppendixZetaTest S x : ℂ)) :=
    (Complex.continuous_ofReal.comp hc).integrable_of_hasCompactSupport
      ((compact_support_refined_appendix_zeta_test S).comp_left Complex.ofReal_zero)
  rw [spline_gamma_pair_re_spatial (refined_appendix_zeta_test_even S) hc hI hK hF]
  have hInt :
    (∫ y in Set.Ioi (0 : ℝ),
        refinedZetaGammaKernel y * (refinedAppendixZetaTest S 0 - refinedAppendixZetaTest S y)) =
      ∫ y in Set.Ioi (0 : ℝ),
        Real.exp (-y / 2) / (1 - Real.exp (-2 * y)) *
          (refinedAppendixRemainder S - refinedAppendixRemainder (S - y)) := by
    apply MeasureTheory.setIntegral_congr_fun measurableSet_Ioi
    intro y hy
    simp only [refinedZetaGammaKernel, refinedAppendixZetaTest, abs_of_pos hy, abs_zero, sub_zero]
  rw [hInt, refinedAppendixZetaGamma]
  simp only [refinedAppendixZetaTest, abs_zero, sub_zero]
  ring

end PseudoPrime.PrimeTestBounds.MillerRabin
