/-
Copyright (c) 2026 Mizar. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mizar
-/

module

public import PseudoPrime.PrimeTestBounds.MillerRabin.RefinedControlLookup
public import PseudoPrime.PrimeTestBounds.MillerRabin.RefinedNegativeCostBlocks
import all PseudoPrime.PrimeTestBounds.MillerRabin.RefinedControlLookup
import PseudoPrime.PrimeTestBounds.MillerRabin.RefinedPackedPrefixWindow

/-! # Transfer local control windows to negative spline costs -/

public section

namespace PseudoPrime.PrimeTestBounds.MillerRabin

/-- Once the input and square agree with the packed spline, the local
coefficient window supplies the controls for a negative block and its final join. -/
theorem refined_neg_budget_of_window {word square : ℕ} (start count : ℕ)
    (hInput : refinedBinaryInput = word) (hSq : word ^ 2 = square) :
    let origin := start - 3
    let table := refinedCoeffWindow word square origin (count + 4)
    refinedNegBudgetSums start count =
      refinedNegDecode (refinedNegIntBlock start count (refinedLocalControls table origin)) := by
  exact
    refined_neg_budget_sums_eq start count _
      (fun _ hj hend ↦ refined_local_controls_eq hj hend hInput hSq)

/-- Verify that candidate windows and prefix seeds suffice to obtain the
negative integer cost of the block and its join to the next parent. -/
theorem refined_neg_budget_of_digits {word square : ℕ} (start count bits lowBits highBits : ℕ)
    (lowSeed highSeed : ℤ) (hInput : refinedBinaryInput = word) (hSq : word ^ 2 = square)
    (hSquare : refinedDigitWindow square (start - 3) (count + 4) = bits)
    (hLow : refinedDigitWindow word (start - 3 - 289278) (count + 4) = lowBits)
    (hHigh : refinedDigitWindow word (min (start - 3) 289278 + 1) (count + 4) = highBits)
    (hLowSeed : refinedPrefixFromWord word (start - 3 - 289278) = lowSeed)
    (hHighSeed : refinedPrefixFromWord word (min (start - 3) 289278 + 1) = highSeed) :
    refinedNegBudgetSums start count =
      refinedNegDecode
        (refinedNegIntBlock start count
          (refinedLocalControls
            (refinedCoeffWindowFromDigits (start - 3) (count + 4) bits lowBits highBits lowSeed
              highSeed)
            (start - 3))) := by
  have h := refined_neg_budget_of_window start count hInput hSq
  simpa only [refinedCoeffWindow, hSquare, hLow, hHigh, hLowSeed, hHighSeed] using h

/-- A certified input prefix suffices to compute a negative-side cost block
when all three digit windows end within the prefix. The checker also reads
its two signed prefix seeds from the same packed remainder. -/
theorem refined_neg_budget_of_residue {low n : ℕ} (start count : ℕ)
    (h : refinedBinaryInput % (2 ^ 128) ^ n = low) (hSquare : start - 3 + (count + 4) ≤ n)
    (hLow : start - 3 - 289278 + (count + 4) ≤ n)
    (hHigh : min (start - 3) 289278 + 1 + (count + 4) ≤ n) :
    refinedNegBudgetSums start count =
      refinedNegDecode
        (refinedNegIntBlock start count
          (refinedLocalControls (refinedCoeffWindow low (low ^ 2) (start - 3) (count + 4))
            (start - 3))) := by
  exact
    refined_neg_budget_of_digits start count _ _ _ _ _ rfl rfl
      (refined_square_window_of_residue h hSquare) (refined_digit_window_of_residue h hLow)
      (refined_digit_window_of_residue h hHigh)
      (refined_prefix_of_residue h ((Nat.le_add_right _ _).trans hLow))
      (refined_prefix_of_residue h ((Nat.le_add_right _ _).trans hHigh))

end PseudoPrime.PrimeTestBounds.MillerRabin
