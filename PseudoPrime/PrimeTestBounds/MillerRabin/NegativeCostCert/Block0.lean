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
import all PseudoPrime.PrimeTestBounds.MillerRabin.CubicCert.Block1024
import all PseudoPrime.PrimeTestBounds.MillerRabin.RefinedPackedCubic
import all PseudoPrime.PrimeTestBounds.MillerRabin.RefinedBoundaryPieces

/-! # Exact negative costs of the first 1024 spline cells -/

namespace PseudoPrime.PrimeTestBounds.MillerRabin.NegativeCostCert

/-- The first 133 shifted samples are all in the initial cubic piece. -/
private def inputPrefix : ℕ :=
  refinedCubicLoopPiece 0 133 0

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
            (refinedDigitWindow inputPrefix 0 132) (refinedDigitWindow inputPrefix 1 132) 0
            754651876)
          0) =
      (1526412989019610753799530, 105013774013327077212928, 469876441564435298575462657224448) := by
  decide +kernel

/-- Check the first negative mass, curvature and jump block against the formal spline. -/
public theorem first_negative_block_certified :
    refinedNegBudgetSums 0 128 =
      refinedNegDecode
        (1526412989019610753799530, 105013774013327077212928,
          469876441564435298575462657224448) := by
  have hInput := (refined_input_low_digits (n := 133) (by decide)).trans input_prefix_eq
  have h0 : refinedPrefixFromWord refinedBinaryInput 0 = 0 := by
    rw [refined_prefix_from_word_eq (by decide)]
    simp only [refinedSignedPrefix, Finset.sum_range_zero]
  have h1 : refinedPrefixFromWord refinedBinaryInput 1 = 754651876 := by
    rw [refined_prefix_from_word_eq (by decide)]
    simp only [refinedSignedPrefix, Finset.sum_range_one, Nat.zero_add]
    decide +kernel
  exact
    (refined_neg_budget_of_digits 0 128 _ _ _ 0 754651876 rfl rfl
          (refined_square_window_of_residue hInput (by decide))
          (refined_digit_window_of_residue hInput (by decide))
          (refined_digit_window_of_residue hInput (by decide)) h0 h1).trans
      (congrArg refinedNegDecode first_negative_cost)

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
            (refinedPrefixFromWord CubicCert.cubicWord0 126))
          125) =
      (1950496730404910561263616, 0, 2961149131240784974717998029864960) := by
  decide +kernel

/-- Decode the computed costs for cells 128 through 255. -/
private theorem second_negative_block :
    refinedNegBudgetSums 128 128 =
      refinedNegDecode (1950496730404910561263616, 0, 2961149131240784974717998029864960) := by
  have h := (refined_input_low_digits (n := 1024) (by decide)).trans CubicCert.cubic_interval_0
  exact
    (refined_neg_budget_of_residue 128 128 h (by decide) (by decide) (by decide)).trans
      (congrArg refinedNegDecode block_cost)

/-- Exact accumulated costs for the first 256 negative-side cells. -/
public theorem negative_prefix_256 :
    refinedNegBudgetSums 0 256 =
      refinedNegDecode
        (3476909719424521315063146, 105013774013327077212928,
          3431025572805220273293460687089408) := by
  exact
    (refined_neg_budget_join first_negative_block_certified second_negative_block).trans
      (congrArg refinedNegDecode (by decide +kernel))

-- Kernel reduction checks 128 cells independently.
set_option maxRecDepth 8192 in
/-- Evaluate the costs for negative-side cells 256 through 383. -/
private theorem cost256 :
    refinedNegIntBlock 256 128
        (refinedLocalControls
          (refinedCoeffWindow CubicCert.cubicWord0 (CubicCert.cubicWord0 ^ 2) 253 132) 253) =
      (4338559630439500205850048, 4050570304334891206052480,
        1905579723366099225415947544042112) := by
  decide +kernel

/-- Decode the verified curvature, jump and mass totals for cells 256 through 383. -/
private theorem block256 :
    refinedNegBudgetSums 256 128 =
      refinedNegDecode
        (4338559630439500205850048, 4050570304334891206052480,
          1905579723366099225415947544042112) := by
  have h := (refined_input_low_digits (n := 1024) (by decide)).trans CubicCert.cubic_interval_0
  exact
    (refined_neg_budget_of_residue 256 128 h (by decide) (by decide) (by decide)).trans
      (congrArg refinedNegDecode cost256)

-- Kernel reduction checks 128 cells independently.
set_option maxRecDepth 8192 in
/-- Evaluate the costs for negative-side cells 384 through 511. -/
private theorem cost384 :
    refinedNegIntBlock 384 128
        (refinedLocalControls
          (refinedCoeffWindow CubicCert.cubicWord0 (CubicCert.cubicWord0 ^ 2) 381 132) 381) =
      (2917018428219182964965376, 0, 8246871626096551962822598440517632) := by
  decide +kernel

/-- Decode the verified curvature, jump and mass totals for cells 384 through 511. -/
private theorem block384 :
    refinedNegBudgetSums 384 128 =
      refinedNegDecode (2917018428219182964965376, 0, 8246871626096551962822598440517632) := by
  have h := (refined_input_low_digits (n := 1024) (by decide)).trans CubicCert.cubic_interval_0
  exact
    (refined_neg_budget_of_residue 384 128 h (by decide) (by decide) (by decide)).trans
      (congrArg refinedNegDecode cost384)

/-- Join the exact costs for the two 128-cell blocks starting at cell 256. -/
private theorem next_negative_block :
    refinedNegBudgetSums 256 256 =
      refinedNegDecode
        (7255578058658683170815424, 4050570304334891206052480,
          10152451349462651188238545984559744) :=
  (refined_neg_budget_join block256 block384).trans (congrArg refinedNegDecode (by decide +kernel))

/-- Exact curvature, jump and mass costs of the first 512 negative-side cells. -/
public theorem negative_prefix_512 :
    refinedNegBudgetSums 0 512 =
      refinedNegDecode
        (10732487778083204485878570, 4155584078348218283265408,
          13583476922267871461532006671649152) :=
  (refined_neg_budget_join negative_prefix_256 next_negative_block).trans
    (congrArg refinedNegDecode (by decide +kernel))

/-- Pack the first two certified cubic intervals in sample order. -/
private def twoCubicWords : ℕ :=
  CubicCert.cubicWord0 + (2 ^ 128) ^ 1024 * CubicCert.cubicWord1024

-- The packed join normalizes the 1024-digit displacement.
set_option maxRecDepth 4096 in
/-- The packed join gives the first 2048 formal samples. -/
private theorem two_cubic_words_eq : refinedPackInterval 0 2048 = twoCubicWords :=
  (refined_pack_interval_add 0 1024 1024).trans
    (congrArg₂ (fun x y : ℕ ↦ x + (2 ^ 128) ^ 1024 * y) CubicCert.cubic_interval_0
      CubicCert.cubic_interval_1024)

-- Kernel reduction traverses 132 coefficients and 128 parent cells.
set_option maxRecDepth 8192 in
/-- Compute the integer costs beginning at cell 512. -/
private theorem cost512 :
    refinedNegIntBlock 512 128
        (refinedLocalControls
          (refinedCoeffWindow CubicCert.cubicWord0 (CubicCert.cubicWord0 ^ 2) 509 132) 509) =
      (888158994773646074609664, 0, 11377741460121580088248603168997376) := by
  decide +kernel

/-- Decode the verified costs beginning at cell 512. -/
private theorem block512 :
    refinedNegBudgetSums 512 128 =
      refinedNegDecode (888158994773646074609664, 0, 11377741460121580088248603168997376) := by
  have h := (refined_input_low_digits (n := 1024) (by decide)).trans CubicCert.cubic_interval_0
  exact
    (refined_neg_budget_of_residue 512 128 h (by decide) (by decide) (by decide)).trans
      (congrArg refinedNegDecode cost512)

-- Kernel reduction traverses 132 coefficients and 128 parent cells.
set_option maxRecDepth 8192 in
/-- Compute the integer costs beginning at cell 640. -/
private theorem cost640 :
    refinedNegIntBlock 640 128
        (refinedLocalControls
          (refinedCoeffWindow CubicCert.cubicWord0 (CubicCert.cubicWord0 ^ 2) 637 132) 637) =
      (1581692545239599941484544, 0, 10762194025948816540390878213046272) := by
  decide +kernel

/-- Decode the verified costs beginning at cell 640. -/
private theorem block640 :
    refinedNegBudgetSums 640 128 =
      refinedNegDecode (1581692545239599941484544, 0, 10762194025948816540390878213046272) := by
  have h := (refined_input_low_digits (n := 1024) (by decide)).trans CubicCert.cubic_interval_0
  exact
    (refined_neg_budget_of_residue 640 128 h (by decide) (by decide) (by decide)).trans
      (congrArg refinedNegDecode cost640)

-- Kernel reduction traverses 132 coefficients and 128 parent cells.
set_option maxRecDepth 8192 in
/-- Compute the integer costs beginning at cell 768. -/
private theorem cost768 :
    refinedNegIntBlock 768 128
        (refinedLocalControls
          (refinedCoeffWindow CubicCert.cubicWord0 (CubicCert.cubicWord0 ^ 2) 765 132) 765) =
      (550630509359583561154560, 0, 5619234116193115899466795003674624) := by
  decide +kernel

/-- Decode the verified costs beginning at cell 768. -/
private theorem block768 :
    refinedNegBudgetSums 768 128 =
      refinedNegDecode (550630509359583561154560, 0, 5619234116193115899466795003674624) := by
  have h := (refined_input_low_digits (n := 1024) (by decide)).trans CubicCert.cubic_interval_0
  exact
    (refined_neg_budget_of_residue 768 128 h (by decide) (by decide) (by decide)).trans
      (congrArg refinedNegDecode cost768)

-- Kernel reduction traverses 132 coefficients and 128 parent cells.
set_option maxRecDepth 8192 in
/-- Compute the integer costs beginning at cell 896. -/
private theorem cost896 :
    refinedNegIntBlock 896 128
        (refinedLocalControls (refinedCoeffWindow twoCubicWords (twoCubicWords ^ 2) 893 132) 893) =
      (3039015487525287751367388, 45642249199834631531184, 909118536272459533708777647745440) := by
  decide +kernel

/-- Decode the verified costs beginning at cell 896. -/
private theorem block896 :
    refinedNegBudgetSums 896 128 =
      refinedNegDecode
        (3039015487525287751367388, 45642249199834631531184,
          909118536272459533708777647745440) := by
  have h := (refined_input_low_digits (n := 2048) (by decide)).trans two_cubic_words_eq
  exact
    (refined_neg_budget_of_residue 896 128 h (by decide) (by decide) (by decide)).trans
      (congrArg refinedNegDecode cost896)

/-- Exact curvature, jump and mass costs for the first 640 negative-side cells. -/
private theorem negative_prefix_640 :
    refinedNegBudgetSums 0 640 =
      refinedNegDecode
        (11620646772856850560488234, 4155584078348218283265408,
          24961218382389451549780609840646528) :=
  (refined_neg_budget_join negative_prefix_512 block512).trans
    (congrArg refinedNegDecode (by decide +kernel))

/-- Exact curvature, jump and mass costs for the first 768 negative-side cells. -/
private theorem negative_prefix_768 :
    refinedNegBudgetSums 0 768 =
      refinedNegDecode
        (13202339318096450501972778, 4155584078348218283265408,
          35723412408338268090171488053692800) :=
  (refined_neg_budget_join negative_prefix_640 block640).trans
    (congrArg refinedNegDecode (by decide +kernel))

/-- Exact curvature, jump and mass costs for the first 896 negative-side cells. -/
private theorem negative_prefix_896 :
    refinedNegBudgetSums 0 896 =
      refinedNegDecode
        (13752969827456034063127338, 4155584078348218283265408,
          41342646524531383989638283057367424) :=
  (refined_neg_budget_join negative_prefix_768 block768).trans
    (congrArg refinedNegDecode (by decide +kernel))

/-- Exact curvature, jump and mass costs for the first 1024 negative-side cells. -/
public theorem negative_prefix_1024 :
    refinedNegBudgetSums 0 1024 =
      refinedNegDecode
        (16791985314981321814494726, 4201226327548052914796592,
          42251765060803843523347060705112864) :=
  (refined_neg_budget_join negative_prefix_896 block896).trans
    (congrArg refinedNegDecode (by decide +kernel))

end PseudoPrime.PrimeTestBounds.MillerRabin.NegativeCostCert
