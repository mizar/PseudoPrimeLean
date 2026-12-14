/-
Copyright (c) 2026 Mizar. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mizar
-/

module

import OAI.NumberTheory.ExtendedRiemannHypothesis.FormalConjectures
import PseudoPrime.AnalyticNumberTheory.GRH.EquivalentForms
import PseudoPrime.PseudoSquare.Bounds.PointwiseWitness
import PseudoPrime.PseudoSquare.Bounds.RefinedElementaryBounds
public import Mathlib.NumberTheory.LegendreSymbol.JacobiSymbol
public import Mathlib.Analysis.SpecialFunctions.Log.Basic

/-! # Prime quadratic witness solutions -/

@[expose] public section

namespace ComparatorChallenges.PrimeQuadraticWitness

/-- Convert OAI’s theorem for primitive characters to the GRH formulation used by both
library witness bounds, including the character of modulus one. -/
private theorem grh : PseudoPrime.AnalyticNumberTheory.GRH.GeneralizedRiemannHypothesis :=
  PseudoPrime.AnalyticNumberTheory.GRH.oai_grh_iff_grh.mp
    OAI.NumberTheory.GRH.generalized_riemann_hypothesis

/-- Every odd nonsquare has an odd-prime Jacobi witness different from one,
bounded by the maximum of five and the squared logarithm. This states the first challenge. -/
def PrimeNeOneWitnessBound : Prop :=
  ∀ n : ℕ,
    Odd n →
      ¬IsSquare n →
      ∃ p : ℕ, p.Prime ∧ Odd p ∧ (p : ℝ) ≤ max 5 (Real.log (n : ℝ) ^ 2) ∧ jacobiSym n p ≠ 1

/-- Every odd nonsquare has an odd-prime Jacobi witness equal to
negative one, bounded by the displayed squared logarithmic expression. This states the second
challenge. -/
def PrimeNegOneWitnessBound : Prop :=
  ∀ n : ℕ,
    Odd n →
      ¬IsSquare n →
      ∃ p : ℕ,
        p.Prime ∧
          Odd p ∧
          (p : ℝ) ≤
            (Real.log (4 * (n : ℝ)) + (24 / 5 : ℝ) * Real.log (Real.log (4 * (n : ℝ))) + 2) ^ 2 ∧
          jacobiSym n p = -1

/-- The non-one witness bound follows from the library theorem for every odd nonsquare. -/
theorem prime_ne_one_witness_bound : PrimeNeOneWitnessBound := fun n hn hns ↦
  PseudoPrime.PseudoSquare.exists_ne_one_witness_of_odd (n := n) grh hn hns

/-- The negative-one witness bound follows from the library theorem for every odd
nonsquare. -/
theorem prime_neg_one_witness_bound : PrimeNegOneWitnessBound := fun n hn hns ↦
  PseudoPrime.PseudoSquare.exists_neg_one_witness_of_odd (n := n) grh hn hns

end ComparatorChallenges.PrimeQuadraticWitness
