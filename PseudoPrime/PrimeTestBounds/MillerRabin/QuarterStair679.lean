/-
Copyright (c) 2026 Mizar. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mizar
-/

module

public import PseudoPrime.AnalyticNumberTheory.GRH.Definition
public import PseudoPrime.PrimeTestBounds.MillerRabin.HasRejectingPrime
import PseudoPrime.PrimeTestBounds.MillerRabin.QuarterCriterion
import PseudoPrime.PrimeTestBounds.MillerRabin.QuarterNonuniformLog8
import PseudoPrime.PrimeTestBounds.MillerRabin.QuarterStairUKT
import PseudoPrime.PrimeTestBounds.MillerRabin.RejectingPrimeStrict

/-! # The quarter-square Miller–Rabin criterion through 679.09025 -/

namespace PseudoPrime.PrimeTestBounds.MillerRabin

/-- Under GRH, an odd composite greater than one with log at most 679.09025
has a prime witness through the quarter-square cutoff or base two.
The UKT extension joins the unrestricted non-UKT bound. -/
public theorem quarter_witness_to67909025 {n : ℕ} (hn : 1 < n) (ho : Odd n) (hnp : ¬n.Prime)
    (hGRH : AnalyticNumberTheory.GRH.GeneralizedRiemannHypothesis) (hL : Real.log n ≤ 679.09025) :
    HasRejectingPrime n (max 2 ((1 / 4 : ℝ) * Real.log n ^ 2)) :=
  quarter_witness_of_ukt hn ho hnp hGRH fun hu ↦ quarter_ukt_witness_to67909025 hn ho hnp hu hGRH hL

/-- On `[8,679.09025]` under GRH, an odd composite has a prime strong
witness strictly below the quarter-square cutoff. The cutoff exceeds two
and transcendence rules out equality. -/
public theorem quarter_stair_witness_67909025 {n : ℕ} (hn : 1 < n) (ho : Odd n) (hnp : ¬n.Prime)
    (hGRH : AnalyticNumberTheory.GRH.GeneralizedRiemannHypothesis) (h8 : 8 ≤ Real.log n)
    (hL : Real.log n ≤ 679.09025) :
    ∃ p : ℕ,
      p.Prime ∧
        (p : ℝ) < (1 / 4 : ℝ) * Real.log n ^ 2 ∧
        ¬PrimeTest.StrongMillerRabinPass n (p : ZMod n) := by
  have hw := quarter_witness_to67909025 hn ho hnp hGRH hL
  have hcut : (2 : ℝ) ≤ (1 / 4 : ℝ) * Real.log n ^ 2 := by
    have hsq := pow_le_pow_left₀ (by norm_num only : (0 : ℝ) ≤ 8) h8 2
    linarith only [hsq]
  have heq : (((1 / 4 : ℚ) : ℝ)) = 1 / 4 := by norm_num only
  rw [max_eq_right hcut, ← heq] at hw
  rw [← heq]
  exact hw.exists_strict_rat hn (by norm_num only)

/-- For odd inputs greater than one with log at most 679.09025, GRH
makes passing every prime through the quarter-square cutoff or base two
equivalent to primality. The extended witness supplies the composite direction. -/
public theorem prime_millerRabin_025_L67909025_criterion
    (hGRH : AnalyticNumberTheory.GRH.GeneralizedRiemannHypothesis) {n : ℕ} (hn : 1 < n)
    (hL : Real.log n ≤ 679.09025) (ho : Odd n) :
    (∀ p : ℕ,
        p.Prime →
          (p : ℝ) ≤ max 2 ((1 / 4 : ℝ) * Real.log n ^ 2) →
          PrimeTest.StrongMillerRabinPass n (p : ZMod n)) ↔
      n.Prime :=
  quarter_criterion_of_witness ho fun hnp ↦ quarter_witness_to67909025 hn ho hnp hGRH hL

end PseudoPrime.PrimeTestBounds.MillerRabin
