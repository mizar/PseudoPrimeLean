/-
Copyright (c) 2026 Mizar. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mizar
-/

module

public import PseudoPrime.PrimeTestBounds.MillerRabin.QuarterCriterion
public import PseudoPrime.PrimeTestBounds.MillerRabin.QuarterNonuniformLog8
public import PseudoPrime.PrimeTestBounds.MillerRabin.QuarterUniformTo663
import PseudoPrime.PrimeTestBounds.MillerRabin.QuarterStair679
import PseudoPrime.PrimeTestBounds.MillerRabin.QuarterStairUKT

/-! # Compatibility bounds at logarithm 663 derived from the log-679.082 criterion -/

public section

namespace PseudoPrime.PrimeTestBounds.MillerRabin

/-- Compare the endpoints to restrict the log-679.082 results to log 663. -/
private theorem log663_le_log679082 : (663 : ℝ) ≤ 679.082 := by
  norm_num only

/-- Under GRH, the quarter-square cutoff supplies a prime witness through
log 663 and for every nonuniform odd composite. Restrict the witness bound
through log 679.082 on the bounded branch and use the global non-UKT bound
on the other branch. -/
theorem quarter_witness_to663 {n : ℕ} (hn : 1 < n) (ho : Odd n) (hc : ¬n.Prime)
    (hGRH : AnalyticNumberTheory.GRH.GeneralizedRiemannHypothesis)
    (hrange : Real.log n ≤ 663 ∨ ¬UniformKorseltTriple n) :
    HasRejectingPrime n (max 2 ((1 / 4 : ℝ) * Real.log n ^ 2)) :=
  quarter_witness_of_ukt hn ho hc hGRH fun hu ↦
    quarter_ukt_witness_to679082 hn ho hc hu hGRH
      ((hrange.resolve_right (not_not_intro hu)).trans log663_le_log679082)

/-- Under GRH, prime bases through the quarter-square cutoff characterize
odd primes through logarithm 663. This restricts the criterion through logarithm 679.082. -/
theorem prime_millerRabin_025_L663_criterion
    (hGRH : AnalyticNumberTheory.GRH.GeneralizedRiemannHypothesis) {n : ℕ} (hn : 1 < n)
    (hln : Real.log n ≤ 663) (ho : Odd n) :
    (∀ p : ℕ,
        p.Prime →
          (p : ℝ) ≤ max 2 ((1 / 4 : ℝ) * Real.log n ^ 2) →
          PrimeTest.StrongMillerRabinPass n (p : ZMod n)) ↔
      n.Prime :=
  prime_millerRabin_025_L679082_criterion hGRH hn (hln.trans log663_le_log679082) ho

end PseudoPrime.PrimeTestBounds.MillerRabin
