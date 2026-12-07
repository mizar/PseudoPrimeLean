/-
Copyright (c) 2026 Mizar. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mizar
-/

module

public import PseudoPrime.PrimeTestBounds.MillerRabin.HasRejectingPrime
import PseudoPrime.PrimeTestBounds.MillerRabin.PairSumWitness
public import PseudoPrime.PrimeTestBounds.MillerRabin.QuarterCriterion
public import PseudoPrime.PrimeTestBounds.MillerRabin.QuarterNonuniformLog8
public import PseudoPrime.PrimeTestBounds.MillerRabin.QuarterUniformTo663

/-! # Quarter-square witnesses through logarithm 663 and for nonuniform inputs -/

public section

namespace PseudoPrime.PrimeTestBounds.MillerRabin

/-- Under GRH, the quarter-square cutoff supplies a prime witness through
log 663 and for every nonuniform odd composite. -/
theorem quarter_witness_to663 {n : ℕ} (hn : 1 < n) (ho : Odd n) (hc : ¬n.Prime)
    (hGRH : AnalyticNumberTheory.GRH.GeneralizedRiemannHypothesis)
    (hrange : Real.log n ≤ 663 ∨ ¬UniformKorseltTriple n) :
    HasRejectingPrime n (max 2 ((1 / 4 : ℝ) * Real.log n ^ 2)) := by
  by_cases hu : UniformKorseltTriple n
  · exact quarter_ukt_witness_to663 hn ho hc hu hGRH (hrange.resolve_right (not_not_intro hu))
  exact quarter_nonuniform_witness hn ho hc hu hGRH

/-- Under GRH, combine the established quarter range with inputs having an
actual strict quarter witness, such as a prime from the pair-sum criterion. -/
theorem quarter_witness_to663_or_strict {n : ℕ} (hn : 1 < n) (ho : Odd n) (hc : ¬n.Prime)
    (hGRH : AnalyticNumberTheory.GRH.GeneralizedRiemannHypothesis)
    (h : (Real.log n ≤ 663 ∨ ¬UniformKorseltTriple n) ∨
      ∃ p : ℕ, p.Prime ∧ (p : ℝ) < (1 / 4 : ℝ) * Real.log n ^ 2 ∧
        ¬PrimeTest.StrongMillerRabinPass n (p : ZMod n)) :
    HasRejectingPrime n (max 2 ((1 / 4 : ℝ) * Real.log n ^ 2)) :=
  h.elim (quarter_witness_to663 hn ho hc hGRH)
    (fun hw ↦ (hasRejectingPrime_of_strict_quarter hw).mono (le_max_right _ _))

/-- Under GRH, prime bases through the quarter-square cutoff characterize
odd primes through logarithm 663. This specializes the common criterion
to the established witness bound at that endpoint. -/
theorem prime_millerRabin_025_L663_criterion
    (hGRH : AnalyticNumberTheory.GRH.GeneralizedRiemannHypothesis) {n : ℕ} (hn : 1 < n)
    (hln : Real.log n ≤ 663) (ho : Odd n) :
    (∀ p : ℕ, p.Prime → (p : ℝ) ≤ max 2 ((1 / 4 : ℝ) * Real.log n ^ 2) →
      PrimeTest.StrongMillerRabinPass n (p : ZMod n)) ↔ n.Prime :=
  quarter_criterion_of_witness ho fun hc ↦ quarter_witness_to663 hn ho hc hGRH (Or.inl hln)

end PseudoPrime.PrimeTestBounds.MillerRabin
