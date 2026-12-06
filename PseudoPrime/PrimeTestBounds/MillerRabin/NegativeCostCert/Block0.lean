/-
Copyright (c) 2026 Mizar. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mizar
-/
module

public import PseudoPrime.PrimeTestBounds.MillerRabin.RefinedLocalControlWindow
import all PseudoPrime.PrimeTestBounds.MillerRabin.RefinedLocalControlWindow
import all PseudoPrime.PrimeTestBounds.MillerRabin.RefinedCurvatureWindow
import all PseudoPrime.PrimeTestBounds.MillerRabin.RefinedConvolutionWindow
import all PseudoPrime.PrimeTestBounds.MillerRabin.RefinedBinaryConvolution
import all PseudoPrime.PrimeTestBounds.MillerRabin.RefinedNegativeCostBlocks
import all PseudoPrime.PrimeTestBounds.MillerRabin.RefinedAppendixIntegerCosts
import all PseudoPrime.PrimeTestBounds.MillerRabin.RefinedNegativeCellBounds
import all PseudoPrime.PrimeTestBounds.MillerRabin.SplineTailComparison

import PseudoPrime.PrimeTestBounds.MillerRabin.RefinedPackedPrefixWindow
import all PseudoPrime.PrimeTestBounds.MillerRabin.CubicCert.Block0
import all PseudoPrime.PrimeTestBounds.MillerRabin.RefinedPackedCubic
import all PseudoPrime.PrimeTestBounds.MillerRabin.RefinedBoundaryPieces

/-! # Exact negative costs of the first 256 spline cells -/

namespace PseudoPrime.PrimeTestBounds.MillerRabin.NegativeCostCert

/-- The first 133 shifted samples are all in the initial cubic piece. -/
private def inputPrefix : ℕ := refinedCubicLoopPiece 0 133 0

/-- Identify the shared input for the first block with the certified cubic samples. -/
private theorem input_prefix_eq : refinedPackInterval 0 133 = inputPrefix :=
  refined_cubic_interval_eq (by decide) (by decide +kernel) (by decide +kernel)

-- Kernel reduction traverses 133 input digits and 128 parent cells.
set_option maxRecDepth 8192 in
/-- Evaluate the initial block directly from its certified input prefix. -/
private theorem first_negative_cost :
    refinedNegIntBlock 0 128
      (refinedLocalControls
        (refinedCoeffWindowFromDigits 0 132 (refinedDigitWindow (inputPrefix ^ 2) 0 132)
          (refinedDigitWindow inputPrefix 0 132) (refinedDigitWindow inputPrefix 1 132)
          0 754651876) 0) =
      (1526412989019610753799530, 105013774013327077212928, 469876441564435298575462657224448) := by
  decide +kernel

/-- Check the first negative mass, curvature and jump block against the formal spline. -/
public theorem first_negative_block_certified :
    refinedNegBudgetSums 0 128 =
      refinedNegDecode (1526412989019610753799530, 105013774013327077212928,
        469876441564435298575462657224448) := by
  have hInput := (refined_input_low_digits (n := 133) (by decide)).trans input_prefix_eq
  have h0 : refinedPrefixFromWord refinedBinaryInput 0 = 0 := by
    rw [refined_prefix_from_word_eq (by decide)]
    simp only [refinedSignedPrefix, Finset.sum_range_zero]
  have h1 : refinedPrefixFromWord refinedBinaryInput 1 = 754651876 := by
    rw [refined_prefix_from_word_eq (by decide)]
    simp only [refinedSignedPrefix, Finset.sum_range_one, Nat.zero_add]
    decide +kernel
  exact (refined_neg_budget_of_digits 0 128 _ _ _ 0 754651876
    rfl rfl (refined_square_window_of_residue hInput (by decide))
    (refined_digit_window_of_residue hInput (by decide))
    (refined_digit_window_of_residue hInput (by decide)) h0 h1).trans
      (congrArg refinedNegDecode first_negative_cost)

/-- A signed prefix within the certified interval is preserved by truncation. -/
private theorem seed_of_residue {word low k n : ℕ}
    (h : word % (2 ^ 128) ^ n = low) (hk : k ≤ n) :
    refinedPrefixFromWord word k = refinedPrefixFromWord low k := by
  unfold refinedPrefixFromWord
  rw [← h, Nat.mod_mod_of_dvd _ (pow_dvd_pow _ hk)]

-- Reduction reads the first cubic interval and traverses 128 parent cells.
set_option maxRecDepth 8192 in
/-- Evaluate the second 128-cell block from the first certified cubic interval. -/
private theorem block_cost :
    refinedNegIntBlock 128 128
      (refinedLocalControls
        (refinedCoeffWindowFromDigits 125 132
          (refinedDigitWindow (CubicCert.cubicWord0 ^ 2) 125 132)
          (refinedDigitWindow CubicCert.cubicWord0 0 132)
          (refinedDigitWindow CubicCert.cubicWord0 126 132)
          (refinedPrefixFromWord CubicCert.cubicWord0 0)
          (refinedPrefixFromWord CubicCert.cubicWord0 126)) 125) =
      (1950496730404910561263616, 0, 2961149131240784974717998029864960) := by
  decide +kernel

/-- Decode the computed costs for cells 128 through 255. -/
private theorem second_negative_block :
    refinedNegBudgetSums 128 128 =
      refinedNegDecode (1950496730404910561263616, 0, 2961149131240784974717998029864960) := by
  have h := (refined_input_low_digits (n := 1024) (by decide)).trans CubicCert.cubic_interval_0
  exact (refined_neg_budget_of_digits 128 128 _ _ _ _ _ rfl rfl
    (refined_square_window_of_residue h (by decide))
    (refined_digit_window_of_residue h (by decide))
    (refined_digit_window_of_residue h (by decide))
    (seed_of_residue h (by decide)) (seed_of_residue h (by decide))).trans
      (congrArg refinedNegDecode block_cost)

/-- Exact accumulated costs for the first 256 negative-side cells. -/
public theorem negative_prefix_256 :
    refinedNegBudgetSums 0 256 =
      refinedNegDecode (3476909719424521315063146, 105013774013327077212928,
        3431025572805220273293460687089408) := by
  exact (refined_neg_budget_join first_negative_block_certified second_negative_block).trans
    (congrArg refinedNegDecode (by decide +kernel))

end PseudoPrime.PrimeTestBounds.MillerRabin.NegativeCostCert
