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
import all PseudoPrime.PrimeTestBounds.MillerRabin.RefinedPackedCubic
import all PseudoPrime.PrimeTestBounds.MillerRabin.RefinedBoundaryPieces

/-! # Exact negative costs of the first 128 spline cells -/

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

end PseudoPrime.PrimeTestBounds.MillerRabin.NegativeCostCert
