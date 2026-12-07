/-
Copyright (c) 2026 Mizar. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mizar
-/

module

public import PseudoPrime.PrimeTestBounds.MillerRabin.GaussianK186CheckedBudget
import PseudoPrime.PrimeTestBounds.MillerRabin.QuarterCriterion
import PseudoPrime.PrimeTestBounds.MillerRabin.QuarterNonuniformLog8

/-! # Refined quadratic prime-base criteria near 0.2700615 -/

public section

namespace PseudoPrime.PrimeTestBounds.MillerRabin

/-- Under GRH every odd composite has a rejecting prime through the
quadratic cutoff with coefficient 0.27006149813. Translate the middle
cutoffs and use the existing K186 scale on the two upper ranges. -/
theorem witness_027006149813 {n : ℕ} (hn : 1 < n) (ho : Odd n) (hc : ¬n.Prime)
    (hGRH : AnalyticNumberTheory.GRH.GeneralizedRiemannHypothesis) :
    HasRejectingPrime n (max 2 (0.27006149813 * Real.log n ^ 2)) := by
  let L := Real.log n
  by_cases hm : L ≤ 7000000
  · exact witness_27006149813_to7000000 hn ho hc hGRH hm
  by_cases hu : UniformKorseltTriple n
  · have hfarScale : (gaussianK186FarScale * L) ^ 2 ≤ max 2 (0.27006149813 * L ^ 2) := by
      rw [mul_pow]
      exact
        (mul_le_mul_of_nonneg_right (by norm_num only [gaussianK186FarScale]) (sq_nonneg L)).trans
          (le_max_right _ _)
    by_cases hf : 30000000000000 ≤ L
    · exact (uniform_k186_far_raw hn ho hu hGRH hf).mono hfarScale
    · exact
        (uniform_k186_finite_raw k186_finite_budget hn ho hu hGRH (lt_of_not_ge hm).le
              (lt_of_not_ge hf).le).mono
          hfarScale
  exact
    (quarter_nonuniform_witness hn ho hc hu hGRH).mono
      (max_le_max_left _ (mul_le_mul_of_nonneg_right (by norm_num only) (sq_nonneg _)))

/-- Under GRH, testing prime bases through the quadratic cutoff with
coefficient 0.27006149813 characterizes odd primes greater than one. -/
theorem prime_millerRabin_027006149813_criterion
    (hGRH : AnalyticNumberTheory.GRH.GeneralizedRiemannHypothesis) {n : ℕ} (hn : 1 < n)
    (ho : Odd n) :
    let (s, d) := Nat.maxPowDvdDiv 2 (n - 1)
    (∀ p : ℕ,
        p.Prime →
          (p : ℝ) ≤ max 2 (0.27006149813 * Real.log n ^ 2) →
          ((p : ZMod n) ^ d = 1 ∨ ∃ j : ℕ, j < s ∧ (p : ZMod n) ^ (2 ^ j * d) = -1)) ↔
      n.Prime := by
  refine
    ⟨fun hpass ↦ ?_, fun hp p hprime hbound ↦
      prime_pass_of_log_sq ho hp hprime
        (hbound.trans (max_le_max_left _ (by nlinarith only [sq_nonneg (Real.log (n : ℝ))])))⟩
  by_contra hc
  obtain ⟨p, hp, hb, hf⟩ := witness_027006149813 hn ho hc hGRH
  exact hf (hpass p hp hb)

end PseudoPrime.PrimeTestBounds.MillerRabin
