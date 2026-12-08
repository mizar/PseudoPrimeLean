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

/-! # The quarter-square Miller–Rabin criterion through 679.082 -/

namespace PseudoPrime.PrimeTestBounds.MillerRabin

/-- Under GRH, every odd composite greater than one with logarithm at most
679.082 has a rejecting prime base through the quarter-square cutoff or
base two. UKT inputs use the finite interval proof and non-UKT inputs
use their unrestricted bound. -/
public theorem quarter_witness_to679082 {n : ℕ} (hn : 1 < n) (ho : Odd n) (hnp : ¬n.Prime)
    (hGRH : AnalyticNumberTheory.GRH.GeneralizedRiemannHypothesis) (hln : Real.log n ≤ 679.082) :
    HasRejectingPrime n (max 2 ((1 / 4 : ℝ) * Real.log n ^ 2)) := by
  by_cases hu : UniformKorseltTriple n
  · exact quarter_ukt_witness_to679082 hn ho hnp hu hGRH hln
  · exact quarter_nonuniform_witness hn ho hnp hu hGRH

/-- On the closed logarithmic interval `[8,679.082]`, the quarter-square
bound yields a strict prime witness. The cutoff is transcendental and
cannot coincide with a prime base. -/
public theorem quarter_stair_witness_679082 {n : ℕ} (hn : 1 < n) (ho : Odd n) (hnp : ¬n.Prime)
    (hGRH : AnalyticNumberTheory.GRH.GeneralizedRiemannHypothesis)
    (h8 : 8 ≤ Real.log n) (hL : Real.log n ≤ 679.082) :
    ∃ p : ℕ, p.Prime ∧ (p : ℝ) < (1 / 4 : ℝ) * Real.log n ^ 2 ∧
      ¬PrimeTest.StrongMillerRabinPass n (p : ZMod n) := by
  have hcut : (2 : ℝ) ≤ (1 / 4 : ℝ) * Real.log n ^ 2 := by
    have hsq := pow_le_pow_left₀ (by norm_num only : (0 : ℝ) ≤ 8) h8 2
    linarith only [hsq]
  have hw := quarter_witness_to679082 hn ho hnp hGRH hL
  have heq : (((1 / 4 : ℚ) : ℝ)) = 1 / 4 := by norm_num only
  rw [max_eq_right hcut, ← heq] at hw
  rw [← heq]
  exact hw.exists_strict_rat hn (by norm_num only)

/-- Under GRH, passing every prime base at most `max 2 ((log n)^2 / 4)`
characterizes primality for odd `n > 1` with `log n ≤ 679.082`. The reverse
direction uses the prime criterion at the larger log-square cutoff. -/
public theorem prime_millerRabin_025_L679082_criterion
    (hGRH : AnalyticNumberTheory.GRH.GeneralizedRiemannHypothesis) {n : ℕ} (hn : 1 < n)
    (hln : Real.log n ≤ 679.082) (ho : Odd n) :
    (∀ p : ℕ,
        p.Prime →
          (p : ℝ) ≤ max 2 ((1 / 4 : ℝ) * Real.log n ^ 2) →
          PrimeTest.StrongMillerRabinPass n (p : ZMod n)) ↔
      n.Prime :=
  quarter_criterion_of_witness ho fun hnp ↦ quarter_witness_to679082 hn ho hnp hGRH hln

end PseudoPrime.PrimeTestBounds.MillerRabin
