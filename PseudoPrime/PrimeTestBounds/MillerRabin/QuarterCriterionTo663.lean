/-
Copyright (c) 2026 Mizar. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mizar
-/

module

public import PseudoPrime.PrimeTestBounds.MillerRabin.QuarterCriterion
public import PseudoPrime.PrimeTestBounds.MillerRabin.QuarterNonuniformLog8
public import PseudoPrime.PrimeTestBounds.MillerRabin.QuarterUniformTo663

/-! # Quarter-square witness and primality bounds through logarithm 663 -/

public section

namespace PseudoPrime.PrimeTestBounds.MillerRabin

/-- Under GRH, the quarter-square cutoff supplies a prime witness through
log 663 and for every nonuniform odd composite. The bounded branch combines
the low UKT bound with the global non-UKT bound. -/
theorem quarter_witness_to663 {n : ℕ} (hn : 1 < n) (ho : Odd n) (hc : ¬n.Prime)
    (hGRH : AnalyticNumberTheory.GRH.GeneralizedRiemannHypothesis)
    (hrange : Real.log n ≤ 663 ∨ ¬UniformKorseltTriple n) :
    HasRejectingPrime n (max 2 ((1 / 4 : ℝ) * Real.log n ^ 2)) :=
  hrange.elim
    (fun hln ↦
      quarter_witness_of_ukt hn ho hc hGRH fun hu ↦ quarter_ukt_witness_to663 hn ho hc hu hGRH hln)
    (fun hu ↦ quarter_nonuniform_witness hn ho hc hu hGRH)

/-- Under GRH, prime bases through the quarter-square cutoff characterize
odd primes through logarithm 663. The disjunctive witness theorem supplies
the composite direction on this bounded interval. -/
theorem prime_millerRabin_025_L663_criterion
    (hGRH : AnalyticNumberTheory.GRH.GeneralizedRiemannHypothesis) {n : ℕ} (hn : 1 < n)
    (hln : Real.log n ≤ 663) (ho : Odd n) :
    (∀ p : ℕ,
        p.Prime →
          (p : ℝ) ≤ max 2 ((1 / 4 : ℝ) * Real.log n ^ 2) →
          PrimeTest.StrongMillerRabinPass n (p : ZMod n)) ↔
      n.Prime :=
  quarter_criterion_of_witness ho fun hc ↦ quarter_witness_to663 hn ho hc hGRH (Or.inl hln)

end PseudoPrime.PrimeTestBounds.MillerRabin
