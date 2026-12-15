/-
Copyright (c) 2026 Mizar. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mizar
-/

module
public import PseudoPrime.PrimeTestBounds.MillerRabin.SplineSignedFourier
public import PseudoPrime.PrimeTestBounds.MillerRabin.RefinedSplineAppendixEnvelope
import all PseudoPrime.PrimeTestBounds.MillerRabin.SplineSignedFourier
import all PseudoPrime.PrimeTestBounds.MillerRabin.RefinedSplineAppendixEnvelope

/-! # Finite cosine representation of the Appendix A Fourier transform -/

namespace PseudoPrime.PrimeTestBounds.MillerRabin

private theorem angular_fourier_even_cos (G : ℝ → ℝ) (hc : Continuous G)
    (hcompact : HasCompactSupport G) (he : Function.Even G) (t : ℝ) :
    splineAngularFourier G t = ((2 * ∫ y in Set.Ioi (0 : ℝ), G y * Real.cos (y * t) : ℝ) : ℂ) := by
  let f (y : ℝ) := Complex.exp ((-(y * t) : ℝ) * Complex.I) * (G y : ℂ)
  let g (y : ℝ) := Complex.exp ((y * t : ℝ) * Complex.I) * (G y : ℂ)
  have hcG : Continuous (fun y ↦ (G y : ℂ)) := Complex.continuous_ofReal.comp hc
  have hcmp : HasCompactSupport (fun y ↦ (G y : ℂ)) := hcompact.comp_left Complex.ofReal_zero
  have hf : MeasureTheory.Integrable f := by
    apply Continuous.integrable_of_hasCompactSupport
    · exact
        (Complex.continuous_exp.comp
              ((Complex.continuous_ofReal.comp (continuous_id.mul_const t).neg).mul_const _)).mul
          hcG
    · exact hcmp.mul_left
  have hg : MeasureTheory.Integrable g := by
    apply Continuous.integrable_of_hasCompactSupport
    · exact
        (Complex.continuous_exp.comp
              ((Complex.continuous_ofReal.comp (continuous_id.mul_const t)).mul_const _)).mul
          hcG
    · exact hcmp.mul_left
  have hreflect : (fun y : ℝ ↦ f (-y)) = g := by
    funext y
    simp only [f, g, neg_mul, neg_neg, he y]
  have hsplit := MeasureTheory.integral_add_compl (s := Set.Ioi (0 : ℝ)) measurableSet_Ioi hf
  have hneg := integral_comp_neg_Ioi 0 f
  rw [neg_zero, hreflect] at hneg
  rw [Set.compl_Ioi, ← hneg, ← MeasureTheory.integral_add hf.integrableOn hg.integrableOn] at hsplit
  rw [spline_angular_integral]
  change (∫ y : ℝ, f y) = _
  rw [← hsplit]
  have hpoint (y : ℝ) : f y + g y = ((2 * (G y * Real.cos (y * t)) : ℝ) : ℂ) := by
    simp only [f, g, Complex.exp_mul_I, Complex.ofReal_neg, Complex.cos_neg, Complex.sin_neg,
      Complex.ofReal_cos, Complex.ofReal_mul, Complex.ofReal_ofNat]
    ring
  simp_rw [hpoint]
  rw [integral_complex_ofReal, MeasureTheory.integral_const_mul]

public section

/-- The angular Fourier transform of the reflected zeta test is a real
cosine integral over the positive half-line. -/
theorem refined_zeta_angular_cos (S t : ℝ)
    (hcontrols :
      refinedSplineControls 66559 =
        (63133706173457548083536370178480405, 63135521918439741270570670135080546,
          63137337658093746726095595679475616, 63139153392409262845109844402159978)) :
    splineAngularFourier (refinedAppendixZetaTest S) t =
      ((2 * ∫ y in Set.Ioi (0 : ℝ), refinedAppendixRemainder (S - y) * Real.cos (y * t) : ℝ) :
        ℂ) := by
  rw [angular_fourier_even_cos _ (continuous_refined_appendix_zeta_test S hcontrols)
      (compact_support_refined_appendix_zeta_test S) (refined_appendix_zeta_test_even S)]
  congr 2
  apply MeasureTheory.setIntegral_congr_fun measurableSet_Ioi
  intro y hy
  change refinedAppendixRemainder (S - |y|) * Real.cos (y * t) = _
  rw [abs_of_nonneg hy.le]

/-- The exact right endpoint of the positive support gives a finite
interval for integration by parts in the cosine representation. -/
theorem refined_zeta_angular_cos_interval (S t : ℝ) (hS : 0 ≤ S)
    (hcontrols :
      refinedSplineControls 66559 =
        (63133706173457548083536370178480405, 63135521918439741270570670135080546,
          63137337658093746726095595679475616, 63139153392409262845109844402159978)) :
    splineAngularFourier (refinedAppendixZetaTest S) t =
      ((2 *
            ∫ y in (0 : ℝ)..(S + 13 / 2 - 155 / 10 ^ 8),
              refinedAppendixRemainder (S - y) * Real.cos (y * t) :
          ℝ) :
        ℂ) := by
  let R : ℝ := S + 13 / 2 - 155 / 10 ^ 8
  have hR : 0 ≤ R := by
    dsimp only [R]; linarith only [hS]
  rw [refined_zeta_angular_cos S t hcontrols, intervalIntegral.integral_of_le hR]
  congr 2
  have hsub : Set.Ioc (0 : ℝ) R ⊆ Set.Ioi 0 := fun _ h ↦ h.1
  apply MeasureTheory.setIntegral_eq_of_subset_of_forall_sdiff_eq_zero measurableSet_Ioi hsub
  intro y hy
  have hyR : R < y := lt_of_not_ge fun hh ↦ hy.2 ⟨hy.1, hh⟩
  rw [refined_appendix_remainder_zero_left
      (by
        dsimp only [R] at hyR; linarith only [hyR]),
    zero_mul]

/-- A bound for the reflected cosine integral and one for its product with
the squared frequency together give the required angular decay. -/
theorem refined_angular_fourier_of_cos_bounds {S M D : ℝ} (hS : 0 ≤ S)
    (hcontrols :
      refinedSplineControls 66559 =
        (63133706173457548083536370178480405, 63135521918439741270570670135080546,
          63137337658093746726095595679475616, 63139153392409262845109844402159978))
    (hbudget : D + M / 4 ≤ 1900 / 231)
    (hCos :
      ∀ t : ℝ,
        let I :=
          ∫ y in (0 : ℝ)..(S + 13 / 2 - 155 / 10 ^ 8),
            refinedAppendixRemainder (S - y) * Real.cos (y * t)
        |I| ≤ M ∧ t ^ 2 * |I| ≤ D) :
    ∀ t : ℝ,
      ‖splineAngularFourier (refinedAppendixZetaTest S) t‖ ≤ (3800 / 231) / (1 / 4 + t ^ 2) := by
  intro t
  obtain ⟨hm, hd⟩ := hCos t
  rw [refined_zeta_angular_cos_interval S t hS hcontrols, Complex.norm_real, Real.norm_eq_abs,
    abs_mul, abs_of_nonneg (by norm_num only : (0 : ℝ) ≤ 2)]
  apply (le_div_iff₀ (add_pos_of_pos_of_nonneg (by norm_num only) (sq_nonneg t))).mpr
  linarith only [hm, hd, hbudget]

end

end PseudoPrime.PrimeTestBounds.MillerRabin
