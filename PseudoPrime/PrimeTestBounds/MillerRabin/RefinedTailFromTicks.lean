/-
Copyright (c) 2026 Mizar. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mizar
-/

module

public import PseudoPrime.PrimeTestBounds.MillerRabin.RefinedTailWitness
public import PseudoPrime.PrimeTestBounds.MillerRabin.RefinedSampleMassCertificate
public import PseudoPrime.PrimeTestBounds.MillerRabin.RefinedClipMassCertificate
import PseudoPrime.PrimeTestBounds.MillerRabin.RefinedNegativePoleFromSamples
import PseudoPrime.PrimeTestBounds.MillerRabin.RefinedPositivePoleCertificate
import PseudoPrime.PrimeTestBounds.MillerRabin.RefinedSplineGainCertificate
import PseudoPrime.PrimeTestBounds.MillerRabin.RefinedBoundaryCertificate
import PseudoPrime.PrimeTestBounds.MillerRabin.RefinedSplineAppendixMass
import PseudoPrime.PrimeTestBounds.MillerRabin.RefinedSplineExactNorm
import PseudoPrime.PrimeTestBounds.MillerRabin.RefinedSplineNormCertificate
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-! # Use the two fixed-point enclosures required by the all-type tail -/

namespace PseudoPrime.PrimeTestBounds.MillerRabin

/-- Combine the unclipped mass lower bound with the upper bound on the
clipping correction, the certified gain, and the final translation. -/
private theorem appendix_mass_of_factor_bounds
    (hbase : 3.94084724550966469291689080649 ≤ refinedUnclippedMass)
    (hclip : (∑ j ∈ Finset.range 66560, (refinedBaseCell false j - refinedBaseCell true j)) ≤
      1.20043635888750084270802117383) :
    1.2828550359318288975508 * (∫ u : ℝ, refinedSplineLinear u ^ 2) < refinedAppendixMass := by
  let N := ∫ u : ℝ, refinedSplineLinear u ^ 2
  have hN := refined_spline_norm_exact.le
  have hmax := hN.trans (by norm_num only : (10937248049524429650639079311813681 : ℝ) /
    5120000000000000000000000000000000 ≤ 2.136181259672741)
  have hnonneg := (by norm_num only : (0 : ℝ) ≤ 2).trans refined_spline_norm_ge_two
  have hlo : 1.2828550359261136745165261 * N ≤
      (3.94084724550966469291689080649 : ℝ) - 1.20043635888750084270802117383 :=
    (mul_le_mul_of_nonneg_left hN (by norm_num only)).trans (by norm_num only)
  have hg : ((1.28285503593114652655 - 1.2828550359261136745165261 : ℝ) * N) ≤
      (refinedSplineMassGain : ℝ) :=
    (mul_le_mul_of_nonneg_left hN (by norm_num only)).trans refined_spline_mass_gain_certified
  have hsum : 1.28285503593114652655 * N ≤
      (3.94084724550966469291689080649 : ℝ) - 1.20043635888750084270802117383 +
        (refinedSplineMassGain : ℝ) := by
    calc
      _ = (1.2828550359261136745165261 : ℝ) * N +
          (1.28285503593114652655 - 1.2828550359261136745165261 : ℝ) * N := by ring
      _ ≤ _ := add_le_add hlo hg
  apply refined_appendix_translated_ratio_lower hnonneg hmax refined_boundary_controls_certified
  rw [refined_appendix_unshifted_mass_eq, ← refined_appendix_gain_parent_eq,
    refined_coarse_mass_factorized]
  exact hsum.trans (add_le_add (sub_le_sub hbase hclip) refined_appendix_mass_gain_le)

public section

/-- The verified weighted sample enclosure supplies both the unclipped mass and
negative pole moment. Together with the clipping enclosure it gives the strict
fixed-endpoint rejecting-prime bound for all odd composites under GRH. -/
theorem refined_tail_strict_of_ticks {n : ℕ}
    (hGRH : AnalyticNumberTheory.GRH.GeneralizedRiemannHypothesis)
    (hn : 1 < n) (ho : Odd n) (hc : ¬ n.Prime) (hL : 10 ^ 25 ≤ Real.log n)
    (hSample : Analysis.IntegerInterval.Contains
      ⟨40030169571013607249714148986365615983982503830158237744643,
        40030169571013607249714148986365616142102120091431907413057⟩
      refinedMassScale (refinedSampleWeight 0 289279))
    (hClip : Analysis.IntegerInterval.Contains
      ⟨878525745336074993690284477349940800377033877479123003450778510970301329510965,
        878525745336074993690284477349940805705022226059739833305771167659208112905952⟩
      refinedMassScale (refinedClipWeight 0 66560)) :
    ∃ p : ℕ, p.Prime ∧ (p : ℝ) < 0.2700612758898217516112 * Real.log n ^ 2 ∧
      ¬ PrimeTest.StrongMillerRabinPass n (p : ZMod n) := by
  have hm := (appendix_mass_of_factor_bounds (refined_unclipped_mass_of_sample_ticks hSample)
    (refined_clip_bound_of_ticks hClip)).le
  rw [mul_comm] at hm
  exact refined_tail_strict_of_mass_pole hGRH hn ho hc hL hm
    (refined_pole_lower_of_cubic (refined_negative_pole_of_sample_ticks hSample)
      refined_positive_cubic_moment_certified)

end

end PseudoPrime.PrimeTestBounds.MillerRabin
