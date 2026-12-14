/-
Copyright (c) 2026 Mizar. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mizar
-/

module

public import Mathlib.NumberTheory.LegendreSymbol.JacobiSymbol
public import Mathlib.Analysis.SpecialFunctions.Log.Basic

/-! # Prime quadratic witness challenges -/

@[expose] public section

namespace ComparatorChallenges.PrimeQuadraticWitness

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

/-- The non-one witness bound, to be established by a comparator solution. -/
theorem prime_ne_one_witness_bound : PrimeNeOneWitnessBound := by sorry

/-- The negative-one witness bound, to be established by a comparator solution. -/
theorem prime_neg_one_witness_bound : PrimeNegOneWitnessBound := by sorry

end ComparatorChallenges.PrimeQuadraticWitness
