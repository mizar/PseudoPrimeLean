/-
Copyright (c) 2026 Mizar. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mizar
-/

module

public import PseudoPrime.PrimeTestBounds.MillerRabin.UniformKorseltTriple
public import PseudoPrime.PrimeTest.MillerRabin.Decomposition
public import PseudoPrime.AnalyticNumberTheory.GRH.Definition
import PseudoPrime.PrimeTestBounds.MillerRabin.QuarterFactorCases
import PseudoPrime.PrimeTestBounds.MillerRabin.CompositeFactorPartition

/-! # Factor classification for quarter-bound witnesses -/

@[expose] public section

namespace PseudoPrime.PrimeTestBounds.MillerRabin

/-- Under GRH, witnesses for uniform triples, square divisors, and distinct
prime pairs imply a witness for every odd composite. The remaining factor
patterns are handled by the existing quarter-bound factor theorems; an
arbitrary cutoff above the quarter-square bound is allowed. -/
theorem quarter_of_factor_cases {n : ℕ} (hn : 1 < n) (ho : Odd n) (hc : ¬n.Prime)
    (hGRH : AnalyticNumberTheory.GRH.GeneralizedRiemannHypothesis) {X : ℝ}
    (h_uniform :
      UniformKorseltTriple n →
        ∃ r : ℕ, r.Prime ∧ (r : ℝ) ≤ X ∧ ¬PrimeTest.StrongMillerRabinPass n (r : ZMod n))
    (h_square :
      ∀ p : ℕ,
        p.Prime →
          p ^ 2 ∣ n →
          ∃ r : ℕ, r.Prime ∧ (r : ℝ) ≤ X ∧ ¬PrimeTest.StrongMillerRabinPass n (r : ZMod n))
    (h_pair :
      ∀ p q : ℕ,
        p.Prime →
          q.Prime →
          p < q →
          n = p * q →
          ∃ r : ℕ, r.Prime ∧ (r : ℝ) ≤ X ∧ ¬PrimeTest.StrongMillerRabinPass n (r : ZMod n))
    (hX : (1 / 4 : ℝ) * Real.log n ^ 2 ≤ X) :
    ∃ r : ℕ, r.Prime ∧ (r : ℝ) ≤ X ∧ ¬PrimeTest.StrongMillerRabinPass n (r : ZMod n) := by
  rcases composite_factor_cases hn hc with hpair | hsq | h4 | h3 | hu
  · obtain ⟨p, q, hp, hq, hpq, hprod⟩ := hpair
    exact h_pair p q hp hq hpq hprod
  · obtain ⟨p, hp, hd⟩ := hsq
    exact h_square p hp hd
  · obtain ⟨r, hr, hb, hf⟩ := exists_prime_reject_quarter_four_factors hn ho hc h4 hGRH
    exact ⟨r, hr, hb.trans hX, hf⟩
  · obtain ⟨hsf, hk, hnu⟩ := h3
    obtain ⟨r, hr, hb, hf⟩ := exists_prime_reject_quarter_nonuniform_three hn ho hsf hk hnu hGRH
    exact ⟨r, hr, hb.trans hX, hf⟩
  · exact h_uniform hu

end PseudoPrime.PrimeTestBounds.MillerRabin
