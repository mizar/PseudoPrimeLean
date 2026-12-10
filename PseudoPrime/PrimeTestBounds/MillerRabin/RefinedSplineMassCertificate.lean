/-
Copyright (c) 2026 Mizar. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mizar
-/

module

public import PseudoPrime.PrimeTestBounds.MillerRabin.RefinedSplineMassHorner
import all PseudoPrime.PrimeTestBounds.MillerRabin.RefinedSplineMassHorner
public import PseudoPrime.PrimeTestBounds.MillerRabin.RefinedSplineExactNorm
public import PseudoPrime.PrimeTestBounds.MillerRabin.RefinedSplineNormCertificate
public import PseudoPrime.PrimeTestBounds.MillerRabin.RefinedSplineTranslatedRatio
public import PseudoPrime.PrimeTestBounds.MillerRabin.RefinedSplineAppendixMass

/-! # Certified mass bounds for the translated refined spline -/

namespace PseudoPrime.PrimeTestBounds.MillerRabin

/-- The integer Horner endpoint and gain certificate imply the unshifted
ratio by comparing the two rational contributions to the norm bound. -/
private theorem refined_unshifted_ratio_of_ticks {N : ℝ}
    (hN : N ≤ 10937248049524429650639079311813681 / 5120000000000000000000000000000000)
    (hI :
      51723523545312997465139082311149135573165037202879513383892016714214039770393059 ≤
        refinedMassFixedInterval.lower)
    (hgain :
      (1.28285503593114652655 - 1.2828550359261136745165261 : ℝ) *
          (10937248049524429650639079311813681 / 5120000000000000000000000000000000) ≤
        (refinedSplineMassGain : ℝ)) :
    1.28285503593114652655 * N ≤
      (refinedMassFixedInterval.lower : ℝ) / refinedMassScale / (18 * 10240 ^ 2 * (10 ^ 15) ^ 2) +
        (refinedSplineMassGain : ℝ) := by
  have hround := (Int.cast_le (R := ℝ)).mpr hI
  have hden₁ : (0 : ℝ) ≤ refinedMassScale := by
    norm_num only [refinedMassScale, Int.cast_pow, Int.cast_ofNat]
  have hden₂ : (0 : ℝ) ≤ 18 * 10240 ^ 2 * (10 ^ 15) ^ 2 := by norm_num only
  have hlo := div_le_div_of_nonneg_right (div_le_div_of_nonneg_right hround hden₁) hden₂
  calc
    _ =
        (1.2828550359261136745165261 + (1.28285503593114652655 - 1.2828550359261136745165261)) *
          N :=
      by norm_num only
    _ = _ := add_mul _ _ _
    _ ≤ _ := add_le_add ?_ ((mul_le_mul_of_nonneg_left hN (by norm_num only)).trans hgain)
  calc
    _ ≤
        1.2828550359261136745165261 *
          (10937248049524429650639079311813681 / 5120000000000000000000000000000000) :=
      mul_le_mul_of_nonneg_left hN (by norm_num only)
    _ ≤
        (51723523545312997465139082311149135573165037202879513383892016714214039770393059 : ℝ) /
          refinedMassScale /
          (18 * 10240 ^ 2 * (10 ^ 15) ^ 2) :=
      by norm_num only [refinedMassScale, Int.cast_pow, Int.cast_ofNat]
    _ ≤ _ := hlo

public section

/-- The Appendix A squared norm bound, Horner endpoint, gain bound and
boundary controls imply the translated mass ratio for the refined spline. The proof combines
the fixed-point and refinement bounds before applying the boundary translation correction. -/
theorem refined_translated_mass_of_certificates
    (hN :
      (∫ u : ℝ, refinedSplineLinear u ^ 2) ≤
        10937248049524429650639079311813681 / 5120000000000000000000000000000000)
    (hI :
      51723523545312997465139082311149135573165037202879513383892016714214039770393059 ≤
        refinedMassFixedInterval.lower)
    (hgain :
      (1.28285503593114652655 - 1.2828550359261136745165261 : ℝ) *
          (10937248049524429650639079311813681 / 5120000000000000000000000000000000) ≤
        (refinedSplineMassGain : ℝ))
    (hcontrols :
      refinedSplineControls 66559 =
        (63133706173457548083536370178480405, 63135521918439741270570670135080546,
          63137337658093746726095595679475616, 63139153392409262845109844402159978)) :
    1.2828550359318288975508 * (∫ u : ℝ, refinedSplineLinear u ^ 2) <
      splineTranslatedMass (fun u ↦ ∫ t : ℝ, refinedSplineLinear t * refinedSplineLinear (u - t))
        (-13 / 2) 50 (155 / 10 ^ 8) := by
  have hmax :=
    hN.trans
      (by norm_num only :
        (10937248049524429650639079311813681 : ℝ) / 5120000000000000000000000000000000 ≤
          2.136181259672741)
  have hnonneg := (by norm_num only : (0 : ℝ) ≤ 2).trans refined_spline_norm_ge_two
  exact
    refined_translated_ratio_lower hnonneg hmax hcontrols
      ((refined_unshifted_ratio_of_ticks hN hI hgain).trans refined_mass_fixed_add_gain)

/-- Use the exact squared norm to obtain the Appendix A translated mass ratio
from the Horner endpoint, refinement gain and boundary controls alone. -/
theorem refined_translated_mass_of_numeric_bounds
    (hI :
      51723523545312997465139082311149135573165037202879513383892016714214039770393059 ≤
        refinedMassFixedInterval.lower)
    (hgain :
      (1.28285503593114652655 - 1.2828550359261136745165261 : ℝ) *
          (10937248049524429650639079311813681 / 5120000000000000000000000000000000) ≤
        (refinedSplineMassGain : ℝ))
    (hcontrols :
      refinedSplineControls 66559 =
        (63133706173457548083536370178480405, 63135521918439741270570670135080546,
          63137337658093746726095595679475616, 63139153392409262845109844402159978)) :
    1.2828550359318288975508 * (∫ u : ℝ, refinedSplineLinear u ^ 2) <
      splineTranslatedMass (fun u ↦ ∫ t : ℝ, refinedSplineLinear t * refinedSplineLinear (u - t))
        (-13 / 2) 50 (155 / 10 ^ 8) :=
  refined_translated_mass_of_certificates refined_spline_norm_exact.le hI hgain hcontrols

/-- The Horner endpoint, refinement gain and boundary controls give the
required lower bound on the mass in the Appendix A explicit formula. -/
theorem refined_appendix_mass_of_numeric_bounds
    (hI :
      51723523545312997465139082311149135573165037202879513383892016714214039770393059 ≤
        refinedMassFixedInterval.lower)
    (hgain :
      (1.28285503593114652655 - 1.2828550359261136745165261 : ℝ) *
          (10937248049524429650639079311813681 / 5120000000000000000000000000000000) ≤
        (refinedSplineMassGain : ℝ))
    (hcontrols :
      refinedSplineControls 66559 =
        (63133706173457548083536370178480405, 63135521918439741270570670135080546,
          63137337658093746726095595679475616, 63139153392409262845109844402159978)) :
    1.2828550359318288975508 * (∫ u : ℝ, refinedSplineLinear u ^ 2) < refinedAppendixMass := by
  have hN := refined_spline_norm_exact.le
  have hmax :=
    hN.trans
      (by norm_num only :
        (10937248049524429650639079311813681 : ℝ) / 5120000000000000000000000000000000 ≤
          2.136181259672741)
  have hnonneg := (by norm_num only : (0 : ℝ) ≤ 2).trans refined_spline_norm_ge_two
  exact
    refined_appendix_translated_ratio_lower hnonneg hmax hcontrols
      ((refined_unshifted_ratio_of_ticks hN hI hgain).trans refined_appendix_unshifted_mass_lower)

end

end PseudoPrime.PrimeTestBounds.MillerRabin
