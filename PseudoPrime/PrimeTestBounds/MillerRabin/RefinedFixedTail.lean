/-
Copyright (c) 2026 Mizar. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mizar
-/

module

public import PseudoPrime.PrimeTestBounds.MillerRabin.RefinedTailFromTicks
import all PseudoPrime.PrimeTestBounds.MillerRabin.RefinedTailFromTicks
import PseudoPrime.PrimeTestBounds.MillerRabin.RefinedSampleMassTickCertificate
import PseudoPrime.PrimeTestBounds.MillerRabin.RefinedClipMassTickCertificate
import PseudoPrime.PrimeTestBounds.MillerRabin.RefinedNegativePoleFromSamples
import PseudoPrime.PrimeTestBounds.MillerRabin.RefinedPositivePoleCertificate
import PseudoPrime.PrimeTestBounds.MillerRabin.LeastRejectingPrime
import Mathlib.Tactic.NormNum

/-! # Certified GRH Miller–Rabin witnesses beyond the fixed tail endpoint -/

public section
namespace PseudoPrime.PrimeTestBounds.MillerRabin

/-- The ratio required by the fixed endpoint is a lower bound for the actual
translated mass, using the certified sample and clipping enclosures. -/
theorem refined_appendix_mass_certified :
    1.2828550359318288975508 * (∫ u : ℝ, refinedSplineLinear u ^ 2) < refinedAppendixMass :=
  appendix_mass_of_factor_bounds
    (refined_unclipped_mass_of_sample_ticks sample_weight_certified)
    (refined_clip_bound_of_ticks refined_clip_score_certified)

/-- The product of the certified positive and negative exponential moments
gives the strict lower bound needed for the correlation pole. -/
theorem refined_correlation_pole_certified :
    (154.19 : ℝ) < 2 * (AnalyticNumberTheory.General.fourierLaplace
      (fun x ↦ (refinedSplineCorrelation x : ℂ))
      (Complex.I * ((1 / (4 * Real.pi) : ℝ) : ℂ))).re :=
  refined_pole_lower_of_cubic (refined_negative_pole_of_sample_ticks sample_weight_certified)
    refined_positive_cubic_moment_certified

/-- Under GRH, every odd composite with `log n ≥ 10 ^ 25` has a prime strong
Miller–Rabin rejecting base strictly below the fixed rational bound. -/
theorem refined_tail_witness_strict {n : ℕ}
    (hGRH : AnalyticNumberTheory.GRH.GeneralizedRiemannHypothesis)
    (hn : 1 < n) (ho : Odd n) (hc : ¬ n.Prime) (hL : 10 ^ 25 ≤ Real.log n) :
    ∃ p : ℕ, p.Prime ∧ (p : ℝ) < 0.2700612758898217516112 * Real.log n ^ 2 ∧
      ¬ PrimeTest.StrongMillerRabinPass n (p : ZMod n) := by
  have hm := refined_appendix_mass_certified.le
  rw [mul_comm] at hm
  exact refined_tail_strict_of_mass_pole hGRH hn ho hc hL hm refined_correlation_pole_certified

/-- Every real coefficient at least as large as the fixed rational bound
admits the same strict witness on the certified tail. -/
theorem refined_tail_strict_of_le {n : ℕ} {c : ℝ}
    (hGRH : AnalyticNumberTheory.GRH.GeneralizedRiemannHypothesis)
    (hn : 1 < n) (ho : Odd n) (hc : ¬ n.Prime) (hL : 10 ^ 25 ≤ Real.log n)
    (hd : 0.2700612758898217516112 ≤ c) :
    ∃ p : ℕ, p.Prime ∧ (p : ℝ) < c * Real.log n ^ 2 ∧
      ¬ PrimeTest.StrongMillerRabinPass n (p : ZMod n) := by
  obtain ⟨p, hp, hcut, hf⟩ := refined_tail_witness_strict hGRH hn ho hc hL
  exact ⟨p, hp, hcut.trans_le (mul_le_mul_of_nonneg_right hd (sq_nonneg _)), hf⟩

/-- The critical refined-spline coefficient has a strict witness at the same
threshold, since it is greater than the certified rational endpoint. -/
theorem refined_tail_critical_witness {n : ℕ}
    (hGRH : AnalyticNumberTheory.GRH.GeneralizedRiemannHypothesis)
    (hn : 1 < n) (ho : Odd n) (hc : ¬ n.Prime) (hL : 10 ^ 25 ≤ Real.log n) :
    ∃ p : ℕ, p.Prime ∧ (p : ℝ) <
      (4 / (9 * (1.28285503593182889755 : ℝ) ^ 2)) * Real.log n ^ 2 ∧
      ¬ PrimeTest.StrongMillerRabinPass n (p : ZMod n) :=
  refined_tail_strict_of_le hGRH hn ho hc hL (by norm_num only)

/-- The least prime rejecting base exists on the fixed tail and satisfies the
same strict bound, by comparison with the witness supplied by the certificate. -/
theorem refined_tail_least_rejecting_prime {n : ℕ}
    (hGRH : AnalyticNumberTheory.GRH.GeneralizedRiemannHypothesis)
    (hn : 1 < n) (ho : Odd n) (hc : ¬ n.Prime) (hL : 10 ^ 25 ≤ Real.log n) :
    ∃ p : ℕ, p.Prime ∧ (p : ℝ) < 0.2700612758898217516112 * Real.log n ^ 2 ∧
      ¬ PrimeTest.StrongMillerRabinPass n (p : ZMod n) ∧
      ∀ q : ℕ, q.Prime → ¬ PrimeTest.StrongMillerRabinPass n (q : ZMod n) → p ≤ q := by
  obtain ⟨r, hr, hlt, hreject⟩ := refined_tail_witness_strict hGRH hn ho hc hL
  have hw : HasRejectingPrime n (0.2700612758898217516112 * Real.log n ^ 2) :=
    ⟨r, hr, hlt.le, hreject⟩
  obtain ⟨p, hp, hf, _, hmin⟩ := hw.exists_least
  exact ⟨p, hp, (Nat.cast_le.mpr (hmin r hr hreject)).trans_lt hlt, hf, hmin⟩

end PseudoPrime.PrimeTestBounds.MillerRabin
