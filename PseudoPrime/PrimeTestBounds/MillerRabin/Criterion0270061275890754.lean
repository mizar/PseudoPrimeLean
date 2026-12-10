/-
Copyright (c) 2026 Mizar. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mizar
-/

module

public import PseudoPrime.AnalyticNumberTheory.GRH.Definition
public import PseudoPrime.PrimeTest.MillerRabin.Decomposition
import PseudoPrime.PrimeTestBounds.MillerRabin.QuarterCriterion
import PseudoPrime.PrimeTestBounds.MillerRabin.QuarterSmallInputs
import PseudoPrime.PrimeTestBounds.MillerRabin.RefinedGlobalWitness
import Mathlib.Tactic.NormNum

/-! # Miller–Rabin with the refined quadratic cutoff -/

public section

namespace PseudoPrime.PrimeTestBounds.MillerRabin

/-- Under GRH, an odd composite greater than one has a rejecting prime at most
`max 2 (0.270061275890754 * (log n)^2)`. Join the refined bound at
`log n ≥ 8` with the small-input quarter-square bound. -/
private theorem refined_witness_with_small {n : ℕ} (hn : 1 < n) (ho : Odd n) (hc : ¬n.Prime)
    (hGRH : AnalyticNumberTheory.GRH.GeneralizedRiemannHypothesis) :
    HasRejectingPrime n (max 2 (0.270061275890754 * Real.log n ^ 2)) := by
  by_cases hL : 8 ≤ Real.log n
  · obtain ⟨p, hp, hb, hf⟩ := refined_global_witness hGRH hn ho hc hL
    exact ⟨p, hp, hb.le.trans (le_max_right _ _), hf⟩
  exact
    (quarter_witness_log_le_eight hn ho hc (le_of_not_ge hL)).mono
      (max_le_max_left _ (mul_le_mul_of_nonneg_right (by norm_num only) (sq_nonneg _)))

/-- Under GRH, an odd natural number `n > 1` is prime exactly when it passes the
strong Miller–Rabin test for every prime base up to
`max 2 (0.270061275890754 * (log n)^2)`. The refined and small-input witnesses
exclude composites, and prime inputs pass throughout the larger log-square cutoff. -/
theorem prime_millerRabin_0270061275890754_criterion
    (hGRH : AnalyticNumberTheory.GRH.GeneralizedRiemannHypothesis) {n : ℕ} (hn : 1 < n)
    (ho : Odd n) :
    (∀ p : ℕ,
        p.Prime →
          (p : ℝ) ≤ max 2 (0.270061275890754 * Real.log n ^ 2) →
          PrimeTest.StrongMillerRabinPass n (p : ZMod n)) ↔
      n.Prime := by
  refine ⟨fun hpass ↦ Classical.byContradiction fun hc ↦ ?_, fun hp p hprime hb ↦ ?_⟩
  · obtain ⟨p, hp, hb, hf⟩ := refined_witness_with_small hn ho hc hGRH
    exact hf (hpass p hp hb)
  · exact
      prime_pass_of_log_sq ho hp hprime
        (hb.trans (max_le_max_left _ (mul_le_of_le_one_left (sq_nonneg _) (by norm_num only))))

end PseudoPrime.PrimeTestBounds.MillerRabin
