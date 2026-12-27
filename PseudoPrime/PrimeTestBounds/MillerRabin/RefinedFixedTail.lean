/-
Copyright (c) 2026 Mizar. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mizar
-/

module

public import PseudoPrime.PrimeTestBounds.MillerRabin.RefinedSplineAppendixMass
public import PseudoPrime.PrimeTestBounds.MillerRabin.RefinedSplineExactNorm
public import PseudoPrime.PrimeTestBounds.MillerRabin.RefinedSplineNormCertificate
public import PseudoPrime.PrimeTestBounds.MillerRabin.SplineSignedFourier
import PseudoPrime.PrimeTestBounds.MillerRabin.RefinedSampleMassTickCertificate
import PseudoPrime.PrimeTestBounds.MillerRabin.RefinedClipMassTickCertificate
import PseudoPrime.PrimeTestBounds.MillerRabin.RefinedNegativePoleFromSamples
import PseudoPrime.PrimeTestBounds.MillerRabin.RefinedPositivePoleCertificate
import PseudoPrime.PrimeTestBounds.MillerRabin.RefinedSplineGainCertificate
import PseudoPrime.PrimeTestBounds.MillerRabin.RefinedBoundaryCertificate
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-! # Certified GRH Miller–Rabin witnesses beyond the fixed tail endpoint -/

public section

namespace PseudoPrime.PrimeTestBounds.MillerRabin

/-- Combine the unclipped mass lower bound with the upper bound on the
clipping correction, the certified gain, and the final translation. -/
private theorem appendix_mass_of_factor_bounds
    (hbase : 3.94084724550966469291689080649 ≤ refinedUnclippedMass)
    (hclip :
      (∑ j ∈ Finset.range 66560, (refinedBaseCell false j - refinedBaseCell true j)) ≤
        1.20043635888750084270802117383) :
    1.2828550359318288975508 * (∫ u : ℝ, refinedSplineLinear u ^ 2) < refinedAppendixMass := by
  let N := ∫ u : ℝ, refinedSplineLinear u ^ 2
  have hN := refined_spline_norm_exact.le
  have hmax :=
    hN.trans
      (by norm_num only :
        (10937248049524429650639079311813681 : ℝ) / 5120000000000000000000000000000000 ≤
          2.136181259672741)
  have hnonneg := (by norm_num only : (0 : ℝ) ≤ 2).trans refined_spline_norm_ge_two
  have hlo :
    1.2828550359261136745165261 * N ≤
      (3.94084724550966469291689080649 : ℝ) - 1.20043635888750084270802117383 :=
    (mul_le_mul_of_nonneg_left hN (by norm_num only)).trans (by norm_num only)
  have hg :
    ((1.28285503593114652655 - 1.2828550359261136745165261 : ℝ) * N) ≤
      (refinedSplineMassGain : ℝ) :=
    (mul_le_mul_of_nonneg_left hN (by norm_num only)).trans refined_spline_mass_gain_certified
  have hsum :
    1.28285503593114652655 * N ≤
      (3.94084724550966469291689080649 : ℝ) - 1.20043635888750084270802117383 +
        (refinedSplineMassGain : ℝ) := by
    calc
      _ =
          (1.2828550359261136745165261 : ℝ) * N +
            (1.28285503593114652655 - 1.2828550359261136745165261 : ℝ) * N :=
        by ring
      _ ≤ _ := add_le_add hlo hg
  apply refined_appendix_translated_ratio_lower hnonneg hmax refined_boundary_controls_certified
  rw [refined_appendix_unshifted_mass_eq, ← refined_appendix_gain_parent_eq,
    refined_coarse_mass_factorized]
  exact hsum.trans (add_le_add (sub_le_sub hbase hclip) refined_appendix_mass_gain_le)

/-- The ratio required by the fixed endpoint is a lower bound for the actual
translated mass, using the certified sample and clipping enclosures. -/
theorem refined_appendix_mass_certified :
    1.2828550359318288975508 * (∫ u : ℝ, refinedSplineLinear u ^ 2) < refinedAppendixMass :=
  appendix_mass_of_factor_bounds (refined_unclipped_mass_of_sample_ticks sample_weight_certified)
    (refined_clip_bound_of_ticks refined_clip_score_certified)

/-- The product of the certified positive and negative exponential moments
gives the strict lower bound needed for the correlation pole. -/
theorem refined_correlation_pole_certified :
    (154.19 : ℝ) <
      2 *
        (AnalyticNumberTheory.General.fourierLaplace (fun x ↦ (refinedSplineCorrelation x : ℂ))
            (Complex.I * ((1 / (4 * Real.pi) : ℝ) : ℂ))).re :=
  refined_pole_lower_of_cubic (refined_negative_pole_of_sample_ticks sample_weight_certified)
    refined_positive_cubic_moment_certified

end PseudoPrime.PrimeTestBounds.MillerRabin
