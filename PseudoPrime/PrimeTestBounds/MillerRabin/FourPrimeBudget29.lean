/-
Copyright (c) 2026 Mizar. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mizar
-/

module

public import PseudoPrime.PrimeTestBounds.MillerRabin.WeightedPrimeCount
import PseudoPrime.PrimeTestBounds.MillerRabin.WeightedPrimeTable

/-! # Four-prime weighted budgets through 29 -/

public section

namespace PseudoPrime.PrimeTestBounds.MillerRabin

/-- Counts for the weights 3, 4, 5 and 6 through budget 29. -/
private def fourPrimeRow : Array ℕ :=
  #[1, 1, 1, 2, 3, 4, 6, 7, 9, 12, 15, 18, 23, 27, 32, 39, 46,
      53, 63, 72, 83, 96, 109, 123, 141, 158, 177, 199, 222, 246]

/-- Successive counts after removing the first remaining weight. -/
private def fourPrimeTail : List (Array ℕ) :=
  [#[1, 1, 1, 1, 2, 3, 4, 4, 5, 6, 8, 9, 11, 12, 14, 16, 19,
      21, 24, 26, 30, 33, 37, 40, 45, 49, 54, 58, 64, 69],
    #[1, 1, 1, 1, 1, 2, 3, 3, 3, 3, 4, 5, 6, 6, 6, 7, 8,
      9, 10, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20],
    #[1, 1, 1, 1, 1, 1, 2, 2, 2, 2, 2, 2, 3, 3, 3, 3, 3,
      3, 4, 4, 4, 4, 4, 4, 5, 5, 5, 5, 5, 5],
    #[1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1,
      1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]]

/-- Verify the 150 entries with the standard weighted-count recurrence checker. -/
private theorem four_prime_check :
    weightedPrimeTableCheck 29 [3, 4, 5, 6] (fourPrimeRow :: fourPrimeTail) = true := by
  decide +kernel

/-- The checked first row computes the mathematical recurrence through budget 29. -/
private theorem four_prime_count (h : ℕ) (hh : h ≤ 29) :
    weightedPrimeCount id [3, 4, 5, 6] h = fourPrimeRow.getD h 0 := by
  exact (weightedPrimeTableCheck_sound 29 [3, 4, 5, 6] fourPrimeRow fourPrimeTail
    four_prime_check h hh).symm

/-- The four-prime weighted supply at budget 12 has exactly 23 products. -/
theorem four_prime_count_12 : weightedPrimeCount id [3, 4, 5, 6] 12 = 23 := by
  exact (four_prime_count 12 (by decide)).trans (by decide +kernel)

/-- The four-prime weighted supply at budget 13 has exactly 27 products. -/
theorem four_prime_count_13 : weightedPrimeCount id [3, 4, 5, 6] 13 = 27 := by
  exact (four_prime_count 13 (by decide)).trans (by decide +kernel)

/-- The four-prime weighted supply at budget 21 has exactly 96 products. -/
theorem four_prime_count_21 : weightedPrimeCount id [3, 4, 5, 6] 21 = 96 := by
  exact (four_prime_count 21 (by decide)).trans (by decide +kernel)

/-- The four-prime weighted supply at budget 29 has exactly 246 products. -/
theorem four_prime_count_29 : weightedPrimeCount id [3, 4, 5, 6] 29 = 246 := by
  exact (four_prime_count 29 (by decide)).trans (by decide +kernel)

end PseudoPrime.PrimeTestBounds.MillerRabin
