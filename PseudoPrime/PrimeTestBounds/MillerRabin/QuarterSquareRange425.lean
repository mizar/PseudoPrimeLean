/-
Copyright (c) 2026 Mizar. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mizar
-/

module

public import PseudoPrime.PrimeTest.MillerRabin.Decomposition
public import PseudoPrime.PrimeTestBounds.MillerRabin.HasRejectingPrime
import PseudoPrime.PrimeTestBounds.MillerRabin.QuarterSquareLow
import PseudoPrime.PrimeTestBounds.MillerRabin.QuarterSquareFourth
import PseudoPrime.PrimeTestBounds.MillerRabin.QuarterSquare425

/-! # Unconditional quarter bound for square divisors through logarithm 42.5 -/

public section

namespace PseudoPrime.PrimeTestBounds.MillerRabin

/-- An odd input divisible by a prime square admits a rejecting prime at most one
quarter of its squared logarithm for logarithms in [8, 42.5]. Join the unconditional
intervals at 9.6 and 20 for the quarter and three-tenths bounds. -/
theorem quarter_square_8_425 {n p : ℕ} (hn : 1 < n) (ho : Odd n) (hp : p.Prime) (hdiv : p ^ 2 ∣ n)
    (hL : (8 : ℝ) ≤ Real.log n) (hU : Real.log n ≤ 85 / 2) :
    HasRejectingPrime n ((1 / 4 : ℝ) * Real.log n ^ 2) := by
  by_cases h96 : Real.log n ≤ 48 / 5
  · exact quarter_square_8_96 hn ho hp hdiv hL h96
  by_cases h20 : Real.log n ≤ 20
  · exact quarter_square_fourth hn ho hp hdiv (le_of_not_ge h96) h20
  exact quarter_square_20_425 hn ho hp hdiv (le_of_not_ge h20) hU

end PseudoPrime.PrimeTestBounds.MillerRabin
