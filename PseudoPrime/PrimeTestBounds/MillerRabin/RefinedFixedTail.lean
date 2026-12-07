/-
Copyright (c) 2026 Mizar. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mizar
-/

module

public import PseudoPrime.PrimeTestBounds.MillerRabin.RefinedTailWitness
public import PseudoPrime.PrimeTestBounds.MillerRabin.RefinedSplineAppendixMass
import PseudoPrime.PrimeTestBounds.MillerRabin.RefinedSampleMassTickCertificate
import PseudoPrime.PrimeTestBounds.MillerRabin.RefinedClipMassTickCertificate
import PseudoPrime.PrimeTestBounds.MillerRabin.RefinedNegativePoleFromSamples
import PseudoPrime.PrimeTestBounds.MillerRabin.RefinedPositivePoleCertificate
import PseudoPrime.PrimeTestBounds.MillerRabin.RefinedSplineGainCertificate
import PseudoPrime.PrimeTestBounds.MillerRabin.RefinedBoundaryCertificate
import PseudoPrime.PrimeTestBounds.MillerRabin.RefinedSplineExactNorm
import PseudoPrime.PrimeTestBounds.MillerRabin.RefinedSplineNormCertificate
import PseudoPrime.PrimeTestBounds.MillerRabin.LeastRejectingPrime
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

/-- Under GRH, every odd composite with `log n ≥ 10 ^ 25` has a prime strong
Miller–Rabin rejecting base strictly below the fixed rational bound. -/
theorem refined_tail_witness_strict {n : ℕ}
    (hGRH : AnalyticNumberTheory.GRH.GeneralizedRiemannHypothesis) (hn : 1 < n) (ho : Odd n)
    (hc : ¬n.Prime) (hL : 10 ^ 25 ≤ Real.log n) :
    ∃ p : ℕ,
      p.Prime ∧
        (p : ℝ) < 0.2700612758898217516112 * Real.log n ^ 2 ∧
        ¬PrimeTest.StrongMillerRabinPass n (p : ZMod n) := by
  have hm := refined_appendix_mass_certified.le
  rw [mul_comm] at hm
  exact refined_tail_strict_of_mass_pole hGRH hn ho hc hL hm refined_correlation_pole_certified

/-- Every real coefficient at least as large as the fixed rational bound
admits the same strict witness on the certified tail. -/
theorem refined_tail_strict_of_le {n : ℕ} {c : ℝ}
    (hGRH : AnalyticNumberTheory.GRH.GeneralizedRiemannHypothesis) (hn : 1 < n) (ho : Odd n)
    (hc : ¬n.Prime) (hL : 10 ^ 25 ≤ Real.log n) (hd : 0.2700612758898217516112 ≤ c) :
    ∃ p : ℕ,
      p.Prime ∧ (p : ℝ) < c * Real.log n ^ 2 ∧ ¬PrimeTest.StrongMillerRabinPass n (p : ZMod n) := by
  obtain ⟨p, hp, hcut, hf⟩ := refined_tail_witness_strict hGRH hn ho hc hL
  exact ⟨p, hp, hcut.trans_le (mul_le_mul_of_nonneg_right hd (sq_nonneg _)), hf⟩

/-- The critical refined-spline coefficient has a strict witness at the same
threshold, since it is greater than the certified rational endpoint. -/
theorem refined_tail_critical_witness {n : ℕ}
    (hGRH : AnalyticNumberTheory.GRH.GeneralizedRiemannHypothesis) (hn : 1 < n) (ho : Odd n)
    (hc : ¬n.Prime) (hL : 10 ^ 25 ≤ Real.log n) :
    ∃ p : ℕ,
      p.Prime ∧
        (p : ℝ) < (4 / (9 * (1.28285503593182889755 : ℝ) ^ 2)) * Real.log n ^ 2 ∧
        ¬PrimeTest.StrongMillerRabinPass n (p : ZMod n) :=
  refined_tail_strict_of_le hGRH hn ho hc hL (by norm_num only)

/-- The least prime rejecting base exists on the fixed tail and satisfies the
same strict bound, by comparison with the witness supplied by the certificate. -/
theorem refined_tail_least_rejecting_prime {n : ℕ}
    (hGRH : AnalyticNumberTheory.GRH.GeneralizedRiemannHypothesis) (hn : 1 < n) (ho : Odd n)
    (hc : ¬n.Prime) (hL : 10 ^ 25 ≤ Real.log n) :
    ∃ p : ℕ,
      p.Prime ∧
        (p : ℝ) < 0.2700612758898217516112 * Real.log n ^ 2 ∧
        ¬PrimeTest.StrongMillerRabinPass n (p : ZMod n) ∧
        ∀ q : ℕ, q.Prime → ¬PrimeTest.StrongMillerRabinPass n (q : ZMod n) → p ≤ q := by
  obtain ⟨r, hr, hlt, hreject⟩ := refined_tail_witness_strict hGRH hn ho hc hL
  have hw : HasRejectingPrime n (0.2700612758898217516112 * Real.log n ^ 2) :=
    ⟨r, hr, hlt.le, hreject⟩
  obtain ⟨p, hp, hf, _, hmin⟩ := hw.exists_least
  exact ⟨p, hp, (Nat.cast_le.mpr (hmin r hr hreject)).trans_lt hlt, hf, hmin⟩

end PseudoPrime.PrimeTestBounds.MillerRabin
