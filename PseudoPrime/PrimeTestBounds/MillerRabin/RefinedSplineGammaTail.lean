/-
Copyright (c) 2026 Mizar. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mizar
-/

module
public import PseudoPrime.PrimeTestBounds.MillerRabin.RefinedSplineClipEnvelope
import PseudoPrime.PrimeTestBounds.MillerRabin.RefinedSplineExactNorm
import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
import all PseudoPrime.PrimeTestBounds.MillerRabin.SplineSignedFourier

/-! # Exponential decay of the real Gamma tail integral -/

public section

namespace PseudoPrime.PrimeTestBounds.MillerRabin

/-- The absolute convolution at any shift is bounded by the squared spline norm.
Reflection and translation preserve the integral of the squared spline. -/
theorem refined_kernel_abs_le_norm (e u : ℝ) :
    |refinedSplineTranslatedKernel e u| ≤ ∫ x : ℝ, refinedSplineLinear x ^ 2 := by
  let f : ℝ → ℝ := fun x ↦ refinedSplineLinear x ^ 2
  have hf : MeasureTheory.Integrable f :=
    (continuous_refined_spline_linear.pow 2).integrable_of_hasCompactSupport
      (by simpa only [pow_two] using refined_spline_compact.mul_right (f' := refinedSplineLinear))
  have hg : MeasureTheory.Integrable (fun x ↦ f (u - e - x)) :=
    (MeasureTheory.volume.measurePreserving_sub_left (u - e)).integrable_comp_of_integrable hf
  unfold refinedSplineTranslatedKernel
  rw [← Real.norm_eq_abs]
  calc
    _ ≤ ∫ x : ℝ, (f x + f (u - e - x)) / 2 := by
      apply MeasureTheory.norm_integral_le_of_norm_le ((hf.add hg).div_const 2)
      exact
        MeasureTheory.ae_of_all _ fun x ↦ by
          rw [Real.norm_eq_abs, abs_mul]
          simp only [Pi.add_apply, f]
          nlinarith only [sq_nonneg (|refinedSplineLinear x| - |refinedSplineLinear (u - e - x)|),
            sq_abs (refinedSplineLinear x), sq_abs (refinedSplineLinear (u - e - x))]
    _ = ∫ x : ℝ, f x := by
      rw [MeasureTheory.integral_div, MeasureTheory.integral_add hf hg,
        MeasureTheory.integral_sub_left_eq_self f MeasureTheory.volume (u - e)]
      ring

/-- The real gamma kernel on the positive half-line. -/
noncomputable def refinedZetaGammaKernel (y : ℝ) : ℝ :=
  Real.exp (-y / 2) / (1 - Real.exp (-2 * y))

/-- The half-line gamma kernel is nonnegative. -/
theorem refined_zeta_gamma_kernel_nonneg {y : ℝ} (hy : 0 < y) : 0 ≤ refinedZetaGammaKernel y := by
  have hd : 0 < 1 - Real.exp (-2 * y) :=
    sub_pos.mpr (Real.exp_lt_one_iff.mpr (by linarith only [hy]))
  exact div_nonneg (Real.exp_pos _).le hd.le

/-- Beyond 62, the reciprocal denominator of the Gamma kernel is at most two. -/
theorem refined_gamma_kernel_tail_le {y : ℝ} (hy : 62 < y) :
    refinedZetaGammaKernel y ≤ 2 * Real.exp (-y / 2) := by
  have hExp : (2 : ℝ) ≤ Real.exp (2 * y) :=
    (by linarith only [hy] : (2 : ℝ) ≤ 2 * y + 1).trans (Real.add_one_le_exp _)
  have hInv : Real.exp (-2 * y) ≤ 1 / 2 := by
    rw [neg_mul, Real.exp_neg, inv_le_comm₀ (Real.exp_pos _) (by norm_num only)]
    norm_num only [inv_div, div_one]
    exact hExp
  have hd : 0 < 1 - Real.exp (-2 * y) := by linarith only [hInv]
  unfold refinedZetaGammaKernel
  apply (div_le_iff₀ hd).mpr
  nlinarith only [mul_nonneg (Real.exp_pos (-y / 2)).le
      (show 0 ≤ 1 - 2 * Real.exp (-2 * y) by linarith only [hInv])]

/-- At the UKT tail the signed Gamma integral has absolute value below one.
The convolution support removes the singularity at the origin. -/
theorem refined_signed_gamma_integral_abs_lt_one {S : ℝ} (hS : 113 ≤ S) :
    |∫ y in Set.Ioi (0 : ℝ),
          refinedZetaGammaKernel y * refinedSplineTranslatedKernel (155 / 10 ^ 8) (S - y)| <
      1 := by
  let b : ℝ → ℝ := fun y ↦ 6 * Real.exp (-(1 / 2) * y)
  have hb : MeasureTheory.IntegrableOn b (Set.Ioi (62 : ℝ)) :=
    (integrableOn_exp_mul_Ioi (by norm_num only : (-(1 / 2) : ℝ) < 0) 62).const_mul 6
  have hsub : Set.Ioi (62 : ℝ) ⊆ Set.Ioi 0 := Set.Ioi_subset_Ioi (by norm_num only)
  have hi := (hb.integrable_indicator measurableSet_Ioi).integrableOn (s := Set.Ioi (0 : ℝ))
  have hN : (∫ x : ℝ, refinedSplineLinear x ^ 2) ≤ 3 := by
    rw [refined_spline_norm_exact]
    norm_num only
  rw [← Real.norm_eq_abs]
  calc
    _ ≤ ∫ y in Set.Ioi (0 : ℝ), (Set.Ioi (62 : ℝ)).indicator b y := by
      apply MeasureTheory.norm_integral_le_of_norm_le hi
      rw [MeasureTheory.ae_restrict_iff' measurableSet_Ioi]
      apply MeasureTheory.ae_of_all
      intro y hy
      by_cases hy62 : 62 < y
      · rw [Set.indicator_of_mem hy62, Real.norm_eq_abs, abs_mul,
          abs_of_nonneg (refined_zeta_gamma_kernel_nonneg hy)]
        calc
          _ ≤ (2 * Real.exp (-y / 2)) * 3 :=
            mul_le_mul (refined_gamma_kernel_tail_le hy62)
              ((refined_kernel_abs_le_norm _ _).trans hN) (abs_nonneg _)
              (mul_nonneg (by norm_num only) (Real.exp_pos _).le)
          _ = b y := by
            dsimp only [b]
            rw [show -y / 2 = -(1 / 2) * y by ring]
            ring
      · rw [Set.indicator_of_notMem hy62,
          refined_spline_translated_kernel_zero (Or.inr (by linarith only [hS, le_of_not_gt hy62])),
          mul_zero, norm_zero]
    _ = 12 * Real.exp (-31) := by
      rw [MeasureTheory.integral_indicator measurableSet_Ioi,
        MeasureTheory.Measure.restrict_restrict_of_subset hsub]
      dsimp only [b]
      rw [MeasureTheory.integral_const_mul,
        integral_exp_mul_Ioi (by norm_num only : (-(1 / 2) : ℝ) < 0)]
      norm_num only
      ring
    _ < 1 := by
      rw [Real.exp_neg, ← div_eq_mul_inv, div_lt_iff₀ (Real.exp_pos _), one_mul]
      exact (by norm_num only : (12 : ℝ) < 31 + 1).trans_le (Real.add_one_le_exp _)

end PseudoPrime.PrimeTestBounds.MillerRabin
