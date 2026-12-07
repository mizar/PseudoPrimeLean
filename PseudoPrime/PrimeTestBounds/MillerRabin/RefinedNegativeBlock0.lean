/-
Copyright (c) 2026 Mizar. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mizar
-/

module

public import PseudoPrime.PrimeTestBounds.MillerRabin.RefinedNegativeCostBlocks
public import PseudoPrime.PrimeTestBounds.MillerRabin.RefinedLocalControlWindow
import all PseudoPrime.PrimeTestBounds.MillerRabin.RefinedNegativeCheck
import all PseudoPrime.PrimeTestBounds.MillerRabin.RefinedNegativePacked
import all PseudoPrime.PrimeTestBounds.MillerRabin.RefinedPositiveSigns
import all PseudoPrime.PrimeTestBounds.MillerRabin.RefinedNegativeOrdinary
import all PseudoPrime.PrimeTestBounds.MillerRabin.RefinedComputedInput
import all PseudoPrime.PrimeTestBounds.MillerRabin.PackedLaneMask
import all PseudoPrime.PrimeTestBounds.MillerRabin.RefinedLocalControlWindow
import all PseudoPrime.PrimeTestBounds.MillerRabin.RefinedNegativeCostBlocks
import all PseudoPrime.PrimeTestBounds.MillerRabin.RefinedAppendixIntegerCosts
import all PseudoPrime.PrimeTestBounds.MillerRabin.RefinedNegativeCellBounds
import all PseudoPrime.PrimeTestBounds.MillerRabin.RefinedCurvatureWindow
import all PseudoPrime.PrimeTestBounds.MillerRabin.RefinedConvolutionWindow
import all PseudoPrime.PrimeTestBounds.MillerRabin.RefinedBinaryConvolution
import all PseudoPrime.PrimeTestBounds.MillerRabin.SplineTailComparison
import PseudoPrime.PrimeTestBounds.MillerRabin.NegativeCostCert.Block0

/-! # Certify a contiguous interval of negative spline parents -/

noncomputable section
namespace PseudoPrime.PrimeTestBounds.MillerRabin

/-- Check the common sign of the contributing coefficients. -/
private theorem coeff1024 :
    refinedNegCoeffMask (1024 - 3) (651 + 4) = refinedNegSignMask true (651 + 4) := by
  decide +kernel

/-- Check the common sign of the contributing second differences. -/
private theorem delta1024 :
    refinedNegDeltaMask (1024 - 3) (651 + 1) = refinedNegSignMask false (651 + 1) := by
  decide +kernel

/-- Reduce the three packed integer totals for this interval. -/
private theorem value1024 : refinedNegRegularNums 1024 651 true false =
    (1318400843741105105223680, 0,
        16815090241050007474025418295607296) := by
  decide +kernel

/-- Verify the ordinary negative parents starting at 1024 and their right endpoint. -/
private theorem negative_ordinary_1024 :
    refinedNegBudgetSums 1024 651 = refinedNegDecode
      (1318400843741105105223680, 0,
        16815090241050007474025418295607296) :=
  (refined_neg_regular_checked (start := 1024) (count := 651) (s := true) (t := false)
    (by decide) (by decide) (by decide) (by decide +kernel) coeff1024 delta1024).trans
    (congrArg refinedNegDecode value1024)

-- A short block may contain a parent divided into 128 subcells.
set_option maxRecDepth 16384 in
/-- Reduce the local integer check including the right join. -/
private theorem check1675 :
    refinedNegIntBlock 1675 1
      (refinedLocalControls (refinedCoeffWindow refinedNegativeInput (refinedNegativeInput ^ 2)
        1672 5) 1672) =
      (4882662020651532288, 0,
        6497609026644684972328801533952) := by
  decide +kernel

/-- Check the exceptional parent cells beginning at 1675, including their right join. -/
private theorem negative_exception_1675 :
    refinedNegBudgetSums 1675 1 = refinedNegDecode
      (4882662020651532288, 0,
        6497609026644684972328801533952) :=
  (refined_neg_budget_of_residue 1675 1 refined_negative_input_residue
    (by decide) (by decide) (by decide)).trans (congrArg refinedNegDecode check1675)

/-- Check the common sign of the contributing coefficients. -/
private theorem coeff1676 :
    refinedNegCoeffMask (1676 - 3) (50 + 4) = refinedNegSignMask true (50 + 4) := by
  decide +kernel

/-- Check the common sign of the contributing second differences. -/
private theorem delta1676 :
    refinedNegDeltaMask (1676 - 3) (50 + 1) = refinedNegSignMask true (50 + 1) := by
  decide +kernel

/-- Reduce the three packed integer totals for this interval. -/
private theorem value1676 : refinedNegRegularNums 1676 50 true true =
    (11215074760815986868224, 0,
        167282485691558899064250564608000) := by
  decide +kernel

/-- Verify the ordinary negative parents starting at 1676 and their right endpoint. -/
private theorem negative_ordinary_1676 :
    refinedNegBudgetSums 1676 50 = refinedNegDecode
      (11215074760815986868224, 0,
        167282485691558899064250564608000) :=
  (refined_neg_regular_checked (start := 1676) (count := 50) (s := true) (t := true)
    (by decide) (by decide) (by decide) (by decide +kernel) coeff1676 delta1676).trans
    (congrArg refinedNegDecode value1676)

-- A short block may contain a parent divided into 128 subcells.
set_option maxRecDepth 16384 in
/-- Reduce the local integer check including the right join. -/
private theorem check1726 :
    refinedNegIntBlock 1726 4
      (refinedLocalControls (refinedCoeffWindow refinedNegativeInput (refinedNegativeInput ^ 2)
        1723 8) 1723) =
      (2476980919407776305496048, 0,
        864907571102454343072003096576) := by
  decide +kernel

/-- Check the exceptional parent cells beginning at 1726, including their right join. -/
private theorem negative_exception_1726 :
    refinedNegBudgetSums 1726 4 = refinedNegDecode
      (2476980919407776305496048, 0,
        864907571102454343072003096576) :=
  (refined_neg_budget_of_residue 1726 4 refined_negative_input_residue
    (by decide) (by decide) (by decide)).trans (congrArg refinedNegDecode check1726)

/-- Check the common sign of the contributing coefficients. -/
private theorem coeff1730 :
    refinedNegCoeffMask (1730 - 3) (834 + 4) = refinedNegSignMask false (834 + 4) := by
  decide +kernel

/-- Check the common sign of the contributing second differences. -/
private theorem delta1730 :
    refinedNegDeltaMask (1730 - 3) (834 + 1) = refinedNegSignMask true (834 + 1) := by
  decide +kernel

/-- Reduce the three packed integer totals for this interval. -/
private theorem value1730 : refinedNegRegularNums 1730 834 false true =
    (3094800949085496603672576, 0,
        56054970485119992186817581164789760) := by
  decide +kernel

/-- Verify the ordinary negative parents starting at 1730 and their right endpoint. -/
private theorem negative_ordinary_1730 :
    refinedNegBudgetSums 1730 834 = refinedNegDecode
      (3094800949085496603672576, 0,
        56054970485119992186817581164789760) :=
  (refined_neg_regular_checked (start := 1730) (count := 834) (s := false) (t := true)
    (by decide) (by decide) (by decide) (by decide +kernel) coeff1730 delta1730).trans
    (congrArg refinedNegDecode value1730)

-- A short block may contain a parent divided into 128 subcells.
set_option maxRecDepth 16384 in
/-- Reduce the local integer check including the right join. -/
private theorem check2564 :
    refinedNegIntBlock 2564 1
      (refinedLocalControls (refinedCoeffWindow refinedNegativeInput (refinedNegativeInput ^ 2)
        2561 5) 2561) =
      (8915432484502781952, 0,
        34235607173024999917011804880896) := by
  decide +kernel

/-- Check the exceptional parent cells beginning at 2564, including their right join. -/
private theorem negative_exception_2564 :
    refinedNegBudgetSums 2564 1 = refinedNegDecode
      (8915432484502781952, 0,
        34235607173024999917011804880896) :=
  (refined_neg_budget_of_residue 2564 1 refined_negative_input_residue
    (by decide) (by decide) (by decide)).trans (congrArg refinedNegDecode check2564)

/-- Check the common sign of the contributing coefficients. -/
private theorem coeff2565 :
    refinedNegCoeffMask (2565 - 3) (142 + 4) = refinedNegSignMask false (142 + 4) := by
  decide +kernel

/-- Check the common sign of the contributing second differences. -/
private theorem delta2565 :
    refinedNegDeltaMask (2565 - 3) (142 + 1) = refinedNegSignMask false (142 + 1) := by
  decide +kernel

/-- Reduce the three packed integer totals for this interval. -/
private theorem value2565 : refinedNegRegularNums 2565 142 false false =
    (110788003429877293400064, 0,
        2427805731681173879824650652876800) := by
  decide +kernel

/-- Verify the ordinary negative parents starting at 2565 and their right endpoint. -/
private theorem negative_ordinary_2565 :
    refinedNegBudgetSums 2565 142 = refinedNegDecode
      (110788003429877293400064, 0,
        2427805731681173879824650652876800) :=
  (refined_neg_regular_checked (start := 2565) (count := 142) (s := false) (t := false)
    (by decide) (by decide) (by decide) (by decide +kernel) coeff2565 delta2565).trans
    (congrArg refinedNegDecode value2565)

-- A short block may contain a parent divided into 128 subcells.
set_option maxRecDepth 16384 in
/-- Reduce the local integer check including the right join. -/
private theorem check2707 :
    refinedNegIntBlock 2707 4
      (refinedLocalControls (refinedCoeffWindow refinedNegativeInput (refinedNegativeInput ^ 2)
        2704 8) 2704) =
      (1507552988838233715881658, 0,
        931676367478429670578856835840) := by
  decide +kernel

/-- Check the exceptional parent cells beginning at 2707, including their right join. -/
private theorem negative_exception_2707 :
    refinedNegBudgetSums 2707 4 = refinedNegDecode
      (1507552988838233715881658, 0,
        931676367478429670578856835840) :=
  (refined_neg_budget_of_residue 2707 4 refined_negative_input_residue
    (by decide) (by decide) (by decide)).trans (congrArg refinedNegDecode check2707)

/-- Check the common sign of the contributing coefficients. -/
private theorem coeff2711 :
    refinedNegCoeffMask (2711 - 3) (1285 + 4) = refinedNegSignMask true (1285 + 4) := by
  decide +kernel

/-- Check the common sign of the contributing second differences. -/
private theorem delta2711 :
    refinedNegDeltaMask (2711 - 3) (1285 + 1) = refinedNegSignMask false (1285 + 1) := by
  decide +kernel

/-- Reduce the three packed integer totals for this interval. -/
private theorem value2711 : refinedNegRegularNums 2711 1285 true false =
    (765361895511316121485312, 0,
        21696375914489221635542869851766784) := by
  decide +kernel

/-- Verify the ordinary negative parents starting at 2711 and their right endpoint. -/
private theorem negative_ordinary_2711 :
    refinedNegBudgetSums 2711 1285 = refinedNegDecode
      (765361895511316121485312, 0,
        21696375914489221635542869851766784) :=
  (refined_neg_regular_checked (start := 2711) (count := 1285) (s := true) (t := false)
    (by decide) (by decide) (by decide) (by decide +kernel) coeff2711 delta2711).trans
    (congrArg refinedNegDecode value2711)

-- A short block may contain a parent divided into 128 subcells.
set_option maxRecDepth 16384 in
/-- Reduce the local integer check including the right join. -/
private theorem check3996 :
    refinedNegIntBlock 3996 4
      (refinedLocalControls (refinedCoeffWindow refinedNegativeInput (refinedNegativeInput ^ 2)
        3993 8) 3993) =
      (1570228424581315920236178, 0,
        487602573086530948102308971456) := by
  decide +kernel

/-- Check the exceptional parent cells beginning at 3996, including their right join. -/
private theorem negative_exception_3996 :
    refinedNegBudgetSums 3996 4 = refinedNegDecode
      (1570228424581315920236178, 0,
        487602573086530948102308971456) :=
  (refined_neg_budget_of_residue 3996 4 refined_negative_input_residue
    (by decide) (by decide) (by decide)).trans (congrArg refinedNegDecode check3996)

/-- Check the common sign of the contributing coefficients. -/
private theorem coeff4000 :
    refinedNegCoeffMask (4000 - 3) (97 + 4) = refinedNegSignMask false (97 + 4) := by
  decide +kernel

/-- Check the common sign of the contributing second differences. -/
private theorem delta4000 :
    refinedNegDeltaMask (4000 - 3) (97 + 1) = refinedNegSignMask false (97 + 1) := by
  decide +kernel

/-- Reduce the three packed integer totals for this interval. -/
private theorem value4000 : refinedNegRegularNums 4000 97 false false =
    (88693313624798552408064, 0,
        1162137394878871055116566106472448) := by
  decide +kernel

/-- Verify the ordinary negative parents starting at 4000 and their right endpoint. -/
private theorem negative_ordinary_4000 :
    refinedNegBudgetSums 4000 97 = refinedNegDecode
      (88693313624798552408064, 0,
        1162137394878871055116566106472448) :=
  (refined_neg_regular_checked (start := 4000) (count := 97) (s := false) (t := false)
    (by decide) (by decide) (by decide) (by decide +kernel) coeff4000 delta4000).trans
    (congrArg refinedNegDecode value4000)

-- A short block may contain a parent divided into 128 subcells.
set_option maxRecDepth 16384 in
/-- Reduce the local integer check including the right join. -/
private theorem check4097 :
    refinedNegIntBlock 4097 1
      (refinedLocalControls (refinedCoeffWindow refinedNegativeInput (refinedNegativeInput ^ 2)
        4094 5) 4094) =
      (2404381218411528192, 0,
        24040462295816896289528881348608) := by
  decide +kernel

/-- Check the exceptional parent cells beginning at 4097, including their right join. -/
private theorem negative_exception_4097 :
    refinedNegBudgetSums 4097 1 = refinedNegDecode
      (2404381218411528192, 0,
        24040462295816896289528881348608) :=
  (refined_neg_budget_of_residue 4097 1 refined_negative_input_residue
    (by decide) (by decide) (by decide)).trans (congrArg refinedNegDecode check4097)

/-- Check the common sign of the contributing coefficients. -/
private theorem coeff4098 :
    refinedNegCoeffMask (4098 - 3) (1122 + 4) = refinedNegSignMask false (1122 + 4) := by
  decide +kernel

/-- Check the common sign of the contributing second differences. -/
private theorem delta4098 :
    refinedNegDeltaMask (4098 - 3) (1122 + 1) = refinedNegSignMask true (1122 + 1) := by
  decide +kernel

/-- Reduce the three packed integer totals for this interval. -/
private theorem value4098 : refinedNegRegularNums 4098 1122 false true =
    (3865640978885980377612288, 0,
        102721203570476513902958107240169472) := by
  decide +kernel

/-- Verify the ordinary negative parents starting at 4098 and their right endpoint. -/
private theorem negative_ordinary_4098 :
    refinedNegBudgetSums 4098 1122 = refinedNegDecode
      (3865640978885980377612288, 0,
        102721203570476513902958107240169472) :=
  (refined_neg_regular_checked (start := 4098) (count := 1122) (s := false) (t := true)
    (by decide) (by decide) (by decide) (by decide +kernel) coeff4098 delta4098).trans
    (congrArg refinedNegDecode value4098)

-- A short block may contain a parent divided into 128 subcells.
set_option maxRecDepth 16384 in
/-- Reduce the local integer check including the right join. -/
private theorem check5220 :
    refinedNegIntBlock 5220 4
      (refinedLocalControls (refinedCoeffWindow refinedNegativeInput (refinedNegativeInput ^ 2)
        5217 8) 5217) =
      (3429748537277867412553984, 51269795791860459800064,
        1931027606600199787709131351552) := by
  decide +kernel

/-- Check the exceptional parent cells beginning at 5220, including their right join. -/
private theorem negative_exception_5220 :
    refinedNegBudgetSums 5220 4 = refinedNegDecode
      (3429748537277867412553984, 51269795791860459800064,
        1931027606600199787709131351552) :=
  (refined_neg_budget_of_residue 5220 4 refined_negative_input_residue
    (by decide) (by decide) (by decide)).trans (congrArg refinedNegDecode check5220)

/-- Check the common sign of the contributing coefficients. -/
private theorem coeff5224 :
    refinedNegCoeffMask (5224 - 3) (98 + 4) = refinedNegSignMask true (98 + 4) := by
  decide +kernel

/-- Check the common sign of the contributing second differences. -/
private theorem delta5224 :
    refinedNegDeltaMask (5224 - 3) (98 + 1) = refinedNegSignMask true (98 + 1) := by
  decide +kernel

/-- Reduce the three packed integer totals for this interval. -/
private theorem value5224 : refinedNegRegularNums 5224 98 true true =
    (36575634343746492170240, 0,
        860966418365921221688297730867200) := by
  decide +kernel

/-- Verify the ordinary negative parents starting at 5224 and their right endpoint. -/
private theorem negative_ordinary_5224 :
    refinedNegBudgetSums 5224 98 = refinedNegDecode
      (36575634343746492170240, 0,
        860966418365921221688297730867200) :=
  (refined_neg_regular_checked (start := 5224) (count := 98) (s := true) (t := true)
    (by decide) (by decide) (by decide) (by decide +kernel) coeff5224 delta5224).trans
    (congrArg refinedNegDecode value5224)

-- A short block may contain a parent divided into 128 subcells.
set_option maxRecDepth 16384 in
/-- Reduce the local integer check including the right join. -/
private theorem check5322 :
    refinedNegIntBlock 5322 1
      (refinedLocalControls (refinedCoeffWindow refinedNegativeInput (refinedNegativeInput ^ 2)
        5319 5) 5319) =
      (3815166851298590720, 0,
        17544018076073711508170190356480) := by
  decide +kernel

/-- Check the exceptional parent cells beginning at 5322, including their right join. -/
private theorem negative_exception_5322 :
    refinedNegBudgetSums 5322 1 = refinedNegDecode
      (3815166851298590720, 0,
        17544018076073711508170190356480) :=
  (refined_neg_budget_of_residue 5322 1 refined_negative_input_residue
    (by decide) (by decide) (by decide)).trans (congrArg refinedNegDecode check5322)

/-- Check the common sign of the contributing coefficients. -/
private theorem coeff5323 :
    refinedNegCoeffMask (5323 - 3) (1020 + 4) = refinedNegSignMask true (1020 + 4) := by
  decide +kernel

/-- Check the common sign of the contributing second differences. -/
private theorem delta5323 :
    refinedNegDeltaMask (5323 - 3) (1020 + 1) = refinedNegSignMask false (1020 + 1) := by
  decide +kernel

/-- Reduce the three packed integer totals for this interval. -/
private theorem value5323 : refinedNegRegularNums 5323 1020 true false =
    (2265560273359702778150912, 0,
        54874798467963698524005188793008128) := by
  decide +kernel

/-- Verify the ordinary negative parents starting at 5323 and their right endpoint. -/
private theorem negative_ordinary_5323 :
    refinedNegBudgetSums 5323 1020 = refinedNegDecode
      (2265560273359702778150912, 0,
        54874798467963698524005188793008128) :=
  (refined_neg_regular_checked (start := 5323) (count := 1020) (s := true) (t := false)
    (by decide) (by decide) (by decide) (by decide +kernel) coeff5323 delta5323).trans
    (congrArg refinedNegDecode value5323)

-- A short block may contain a parent divided into 128 subcells.
set_option maxRecDepth 16384 in
/-- Reduce the local integer check including the right join. -/
private theorem check6343 :
    refinedNegIntBlock 6343 4
      (refinedLocalControls (refinedCoeffWindow refinedNegativeInput (refinedNegativeInput ^ 2)
        6340 8) 6340) =
      (5452650189490871034012672, 0,
        1613974467774984760251963914240) := by
  decide +kernel

/-- Check the exceptional parent cells beginning at 6343, including their right join. -/
private theorem negative_exception_6343 :
    refinedNegBudgetSums 6343 4 = refinedNegDecode
      (5452650189490871034012672, 0,
        1613974467774984760251963914240) :=
  (refined_neg_budget_of_residue 6343 4 refined_negative_input_residue
    (by decide) (by decide) (by decide)).trans (congrArg refinedNegDecode check6343)

/-- Check the common sign of the contributing coefficients. -/
private theorem coeff6347 :
    refinedNegCoeffMask (6347 - 3) (67 + 4) = refinedNegSignMask false (67 + 4) := by
  decide +kernel

/-- Check the common sign of the contributing second differences. -/
private theorem delta6347 :
    refinedNegDeltaMask (6347 - 3) (67 + 1) = refinedNegSignMask false (67 + 1) := by
  decide +kernel

/-- Reduce the three packed integer totals for this interval. -/
private theorem value6347 : refinedNegRegularNums 6347 67 false false =
    (82712658836031325323264, 0,
        1882742030379176698962378441621504) := by
  decide +kernel

/-- Verify the ordinary negative parents starting at 6347 and their right endpoint. -/
private theorem negative_ordinary_6347 :
    refinedNegBudgetSums 6347 67 = refinedNegDecode
      (82712658836031325323264, 0,
        1882742030379176698962378441621504) :=
  (refined_neg_regular_checked (start := 6347) (count := 67) (s := false) (t := false)
    (by decide) (by decide) (by decide) (by decide +kernel) coeff6347 delta6347).trans
    (congrArg refinedNegDecode value6347)

-- A short block may contain a parent divided into 128 subcells.
set_option maxRecDepth 16384 in
/-- Reduce the local integer check including the right join. -/
private theorem check6414 :
    refinedNegIntBlock 6414 1
      (refinedLocalControls (refinedCoeffWindow refinedNegativeInput (refinedNegativeInput ^ 2)
        6411 5) 6411) =
      (18433729152880459776, 0,
        55891636942663822903759129804800) := by
  decide +kernel

/-- Check the exceptional parent cells beginning at 6414, including their right join. -/
private theorem negative_exception_6414 :
    refinedNegBudgetSums 6414 1 = refinedNegDecode
      (18433729152880459776, 0,
        55891636942663822903759129804800) :=
  (refined_neg_budget_of_residue 6414 1 refined_negative_input_residue
    (by decide) (by decide) (by decide)).trans (congrArg refinedNegDecode check6414)

/-- Check the common sign of the contributing coefficients. -/
private theorem coeff6415 :
    refinedNegCoeffMask (6415 - 3) (1087 + 4) = refinedNegSignMask false (1087 + 4) := by
  decide +kernel

/-- Check the common sign of the contributing second differences. -/
private theorem delta6415 :
    refinedNegDeltaMask (6415 - 3) (1087 + 1) = refinedNegSignMask true (1087 + 1) := by
  decide +kernel

/-- Reduce the three packed integer totals for this interval. -/
private theorem value6415 : refinedNegRegularNums 6415 1087 false true =
    (8773286882300185166364672, 0,
        251851729837717958041427051028676608) := by
  decide +kernel

/-- Verify the ordinary negative parents starting at 6415 and their right endpoint. -/
private theorem negative_ordinary_6415 :
    refinedNegBudgetSums 6415 1087 = refinedNegDecode
      (8773286882300185166364672, 0,
        251851729837717958041427051028676608) :=
  (refined_neg_regular_checked (start := 6415) (count := 1087) (s := false) (t := true)
    (by decide) (by decide) (by decide) (by decide +kernel) coeff6415 delta6415).trans
    (congrArg refinedNegDecode value6415)

-- A short block may contain a parent divided into 128 subcells.
set_option maxRecDepth 16384 in
/-- Reduce the local integer check including the right join. -/
private theorem check7502 :
    refinedNegIntBlock 7502 1
      (refinedLocalControls (refinedCoeffWindow refinedNegativeInput (refinedNegativeInput ^ 2)
        7499 5) 7499) =
      (42934435110413942784, 0,
        39758955181415684953635217735680) := by
  decide +kernel

/-- Check the exceptional parent cells beginning at 7502, including their right join. -/
private theorem negative_exception_7502 :
    refinedNegBudgetSums 7502 1 = refinedNegDecode
      (42934435110413942784, 0,
        39758955181415684953635217735680) :=
  (refined_neg_budget_of_residue 7502 1 refined_negative_input_residue
    (by decide) (by decide) (by decide)).trans (congrArg refinedNegDecode check7502)

/-- Check the common sign of the contributing coefficients. -/
private theorem coeff7503 :
    refinedNegCoeffMask (7503 - 3) (41 + 4) = refinedNegSignMask false (41 + 4) := by
  decide +kernel

/-- Check the common sign of the contributing second differences. -/
private theorem delta7503 :
    refinedNegDeltaMask (7503 - 3) (41 + 1) = refinedNegSignMask false (41 + 1) := by
  decide +kernel

/-- Reduce the three packed integer totals for this interval. -/
private theorem value7503 : refinedNegRegularNums 7503 41 false false =
    (70413876104605913923584, 0,
        853091451286107179810171771682816) := by
  decide +kernel

/-- Verify the ordinary negative parents starting at 7503 and their right endpoint. -/
private theorem negative_ordinary_7503 :
    refinedNegBudgetSums 7503 41 = refinedNegDecode
      (70413876104605913923584, 0,
        853091451286107179810171771682816) :=
  (refined_neg_regular_checked (start := 7503) (count := 41) (s := false) (t := false)
    (by decide) (by decide) (by decide) (by decide +kernel) coeff7503 delta7503).trans
    (congrArg refinedNegDecode value7503)

-- A short block may contain a parent divided into 128 subcells.
set_option maxRecDepth 16384 in
/-- Reduce the local integer check including the right join. -/
private theorem check7544 :
    refinedNegIntBlock 7544 4
      (refinedLocalControls (refinedCoeffWindow refinedNegativeInput (refinedNegativeInput ^ 2)
        7541 8) 7541) =
      (6040895244739868277086552, 0,
        3492827110588588285203404114000) := by
  decide +kernel

/-- Check the exceptional parent cells beginning at 7544, including their right join. -/
private theorem negative_exception_7544 :
    refinedNegBudgetSums 7544 4 = refinedNegDecode
      (6040895244739868277086552, 0,
        3492827110588588285203404114000) :=
  (refined_neg_budget_of_residue 7544 4 refined_negative_input_residue
    (by decide) (by decide) (by decide)).trans (congrArg refinedNegDecode check7544)

/-- Check the common sign of the contributing coefficients. -/
private theorem coeff7548 :
    refinedNegCoeffMask (7548 - 3) (435 + 4) = refinedNegSignMask true (435 + 4) := by
  decide +kernel

/-- Check the common sign of the contributing second differences. -/
private theorem delta7548 :
    refinedNegDeltaMask (7548 - 3) (435 + 1) = refinedNegSignMask false (435 + 1) := by
  decide +kernel

/-- Reduce the three packed integer totals for this interval. -/
private theorem value7548 : refinedNegRegularNums 7548 435 true false =
    (812986643323100536520704, 0,
        23484729238772310193632769256456192) := by
  decide +kernel

/-- Verify the ordinary negative parents starting at 7548 and their right endpoint. -/
private theorem negative_ordinary_7548 :
    refinedNegBudgetSums 7548 435 = refinedNegDecode
      (812986643323100536520704, 0,
        23484729238772310193632769256456192) :=
  (refined_neg_regular_checked (start := 7548) (count := 435) (s := true) (t := false)
    (by decide) (by decide) (by decide) (by decide +kernel) coeff7548 delta7548).trans
    (congrArg refinedNegDecode value7548)

-- A short block may contain a parent divided into 128 subcells.
set_option maxRecDepth 16384 in
/-- Reduce the local integer check including the right join. -/
private theorem check7983 :
    refinedNegIntBlock 7983 1
      (refinedLocalControls (refinedCoeffWindow refinedNegativeInput (refinedNegativeInput ^ 2)
        7980 5) 7980) =
      (38103440209038983168, 0,
        97294135404108870380711466500096) := by
  decide +kernel

/-- Check the exceptional parent cells beginning at 7983, including their right join. -/
private theorem negative_exception_7983 :
    refinedNegBudgetSums 7983 1 = refinedNegDecode
      (38103440209038983168, 0,
        97294135404108870380711466500096) :=
  (refined_neg_budget_of_residue 7983 1 refined_negative_input_residue
    (by decide) (by decide) (by decide)).trans (congrArg refinedNegDecode check7983)

/-- Check the common sign of the contributing coefficients. -/
private theorem coeff7984 :
    refinedNegCoeffMask (7984 - 3) (112 + 4) = refinedNegSignMask true (112 + 4) := by
  decide +kernel

/-- Check the common sign of the contributing second differences. -/
private theorem delta7984 :
    refinedNegDeltaMask (7984 - 3) (112 + 1) = refinedNegSignMask true (112 + 1) := by
  decide +kernel

/-- Reduce the three packed integer totals for this interval. -/
private theorem value7984 : refinedNegRegularNums 7984 112 true true =
    (216249515621419899781120, 0,
        11830406500592614896912875860787200) := by
  decide +kernel

/-- Verify the ordinary negative parents starting at 7984 and their right endpoint. -/
private theorem negative_ordinary_7984 :
    refinedNegBudgetSums 7984 112 = refinedNegDecode
      (216249515621419899781120, 0,
        11830406500592614896912875860787200) :=
  (refined_neg_regular_checked (start := 7984) (count := 112) (s := true) (t := true)
    (by decide) (by decide) (by decide) (by decide +kernel) coeff7984 delta7984).trans
    (congrArg refinedNegDecode value7984)

-- A short block may contain a parent divided into 128 subcells.
set_option maxRecDepth 16384 in
/-- Reduce the local integer check including the right join. -/
private theorem check8096 :
    refinedNegIntBlock 8096 1
      (refinedLocalControls (refinedCoeffWindow refinedNegativeInput (refinedNegativeInput ^ 2)
        8093 5) 8093) =
      (51095083366216171520, 0,
        114934262565000254060563164823552) := by
  decide +kernel

/-- Check the exceptional parent cells beginning at 8096, including their right join. -/
private theorem negative_exception_8096 :
    refinedNegBudgetSums 8096 1 = refinedNegDecode
      (51095083366216171520, 0,
        114934262565000254060563164823552) :=
  (refined_neg_budget_of_residue 8096 1 refined_negative_input_residue
    (by decide) (by decide) (by decide)).trans (congrArg refinedNegDecode check8096)

/-- Check the common sign of the contributing coefficients. -/
private theorem coeff8097 :
    refinedNegCoeffMask (8097 - 3) (169 + 4) = refinedNegSignMask true (169 + 4) := by
  decide +kernel

/-- Check the common sign of the contributing second differences. -/
private theorem delta8097 :
    refinedNegDeltaMask (8097 - 3) (169 + 1) = refinedNegSignMask false (169 + 1) := by
  decide +kernel

/-- Reduce the three packed integer totals for this interval. -/
private theorem value8097 : refinedNegRegularNums 8097 169 true false =
    (606471047059742962941952, 0,
        21484036949011897829787036079357952) := by
  decide +kernel

/-- Verify the ordinary negative parents starting at 8097 and their right endpoint. -/
private theorem negative_ordinary_8097 :
    refinedNegBudgetSums 8097 169 = refinedNegDecode
      (606471047059742962941952, 0,
        21484036949011897829787036079357952) :=
  (refined_neg_regular_checked (start := 8097) (count := 169) (s := true) (t := false)
    (by decide) (by decide) (by decide) (by decide +kernel) coeff8097 delta8097).trans
    (congrArg refinedNegDecode value8097)

-- A short block may contain a parent divided into 128 subcells.
set_option maxRecDepth 16384 in
/-- Reduce the local integer check including the right join. -/
private theorem check8266 :
    refinedNegIntBlock 8266 1
      (refinedLocalControls (refinedCoeffWindow refinedNegativeInput (refinedNegativeInput ^ 2)
        8263 5) 8263) =
      (41854349560185470976, 0,
        135131101015659881856745884090368) := by
  decide +kernel

/-- Check the exceptional parent cells beginning at 8266, including their right join. -/
private theorem negative_exception_8266 :
    refinedNegBudgetSums 8266 1 = refinedNegDecode
      (41854349560185470976, 0,
        135131101015659881856745884090368) :=
  (refined_neg_budget_of_residue 8266 1 refined_negative_input_residue
    (by decide) (by decide) (by decide)).trans (congrArg refinedNegDecode check8266)

/-- Check the common sign of the contributing coefficients. -/
private theorem coeff8267 :
    refinedNegCoeffMask (8267 - 3) (156 + 4) = refinedNegSignMask true (156 + 4) := by
  decide +kernel

/-- Check the common sign of the contributing second differences. -/
private theorem delta8267 :
    refinedNegDeltaMask (8267 - 3) (156 + 1) = refinedNegSignMask true (156 + 1) := by
  decide +kernel

/-- Reduce the three packed integer totals for this interval. -/
private theorem value8267 : refinedNegRegularNums 8267 156 true true =
    (423259919857113888702464, 0,
        22094337299354632444793577292169216) := by
  decide +kernel

/-- Verify the ordinary negative parents starting at 8267 and their right endpoint. -/
private theorem negative_ordinary_8267 :
    refinedNegBudgetSums 8267 156 = refinedNegDecode
      (423259919857113888702464, 0,
        22094337299354632444793577292169216) :=
  (refined_neg_regular_checked (start := 8267) (count := 156) (s := true) (t := true)
    (by decide) (by decide) (by decide) (by decide +kernel) coeff8267 delta8267).trans
    (congrArg refinedNegDecode value8267)

-- A short block may contain a parent divided into 128 subcells.
set_option maxRecDepth 16384 in
/-- Reduce the local integer check including the right join. -/
private theorem check8423 :
    refinedNegIntBlock 8423 1
      (refinedLocalControls (refinedCoeffWindow refinedNegativeInput (refinedNegativeInput ^ 2)
        8420 5) 8420) =
      (55209011971176202240, 0,
        150760553254884212881605833785344) := by
  decide +kernel

/-- Check the exceptional parent cells beginning at 8423, including their right join. -/
private theorem negative_exception_8423 :
    refinedNegBudgetSums 8423 1 = refinedNegDecode
      (55209011971176202240, 0,
        150760553254884212881605833785344) :=
  (refined_neg_budget_of_residue 8423 1 refined_negative_input_residue
    (by decide) (by decide) (by decide)).trans (congrArg refinedNegDecode check8423)

/-- Check the common sign of the contributing coefficients. -/
private theorem coeff8424 :
    refinedNegCoeffMask (8424 - 3) (365 + 4) = refinedNegSignMask true (365 + 4) := by
  decide +kernel

/-- Check the common sign of the contributing second differences. -/
private theorem delta8424 :
    refinedNegDeltaMask (8424 - 3) (365 + 1) = refinedNegSignMask false (365 + 1) := by
  decide +kernel

/-- Reduce the three packed integer totals for this interval. -/
private theorem value8424 : refinedNegRegularNums 8424 365 true false =
    (4763208700154783941476352, 0,
        46983089284373745691615046414630912) := by
  decide +kernel

/-- Verify the ordinary negative parents starting at 8424 and their right endpoint. -/
private theorem negative_ordinary_8424 :
    refinedNegBudgetSums 8424 365 = refinedNegDecode
      (4763208700154783941476352, 0,
        46983089284373745691615046414630912) :=
  (refined_neg_regular_checked (start := 8424) (count := 365) (s := true) (t := false)
    (by decide) (by decide) (by decide) (by decide +kernel) coeff8424 delta8424).trans
    (congrArg refinedNegDecode value8424)

/-- The exact curvature, jump, and mass numerators of parents `[0, 8789)`. -/
public theorem refined_negative_block_0 :
    refinedNegBudgetSums 0 8789 = refinedNegDecode
      (64575935477009022201450906, 4252496123339913374596656,
        680181968718641169486849875293804592) :=
  (refined_neg_budget_join (start := 0) (m := 5323) (n := 3466)
    (refined_neg_budget_join (start := 0) (m := 2707) (n := 2616)
      (refined_neg_budget_join (start := 0) (m := 1726) (n := 981)
        (refined_neg_budget_join (start := 0) (m := 1675) (n := 51)
          (refined_neg_budget_join (start := 0) (m := 1024) (n := 651)
            NegativeCostCert.negative_prefix_1024
            negative_ordinary_1024)
          (refined_neg_budget_join (start := 1675) (m := 1) (n := 50)
            negative_exception_1675
            negative_ordinary_1676))
        (refined_neg_budget_join (start := 1726) (m := 838) (n := 143)
          (refined_neg_budget_join (start := 1726) (m := 4) (n := 834)
            negative_exception_1726
            negative_ordinary_1730)
          (refined_neg_budget_join (start := 2564) (m := 1) (n := 142)
            negative_exception_2564
            negative_ordinary_2565)))
      (refined_neg_budget_join (start := 2707) (m := 1390) (n := 1226)
        (refined_neg_budget_join (start := 2707) (m := 1289) (n := 101)
          (refined_neg_budget_join (start := 2707) (m := 4) (n := 1285)
            negative_exception_2707
            negative_ordinary_2711)
          (refined_neg_budget_join (start := 3996) (m := 4) (n := 97)
            negative_exception_3996
            negative_ordinary_4000))
        (refined_neg_budget_join (start := 4097) (m := 1123) (n := 103)
          (refined_neg_budget_join (start := 4097) (m := 1) (n := 1122)
            negative_exception_4097
            negative_ordinary_4098)
          (refined_neg_budget_join (start := 5220) (m := 4) (n := 99)
            negative_exception_5220
            (refined_neg_budget_join (start := 5224) (m := 98) (n := 1)
              negative_ordinary_5224
              negative_exception_5322)))))
    (refined_neg_budget_join (start := 5323) (m := 2225) (n := 1241)
      (refined_neg_budget_join (start := 5323) (m := 1092) (n := 1133)
        (refined_neg_budget_join (start := 5323) (m := 1024) (n := 68)
          (refined_neg_budget_join (start := 5323) (m := 1020) (n := 4)
            negative_ordinary_5323
            negative_exception_6343)
          (refined_neg_budget_join (start := 6347) (m := 67) (n := 1)
            negative_ordinary_6347
            negative_exception_6414))
        (refined_neg_budget_join (start := 6415) (m := 1088) (n := 45)
          (refined_neg_budget_join (start := 6415) (m := 1087) (n := 1)
            negative_ordinary_6415
            negative_exception_7502)
          (refined_neg_budget_join (start := 7503) (m := 41) (n := 4)
            negative_ordinary_7503
            negative_exception_7544)))
      (refined_neg_budget_join (start := 7548) (m := 549) (n := 692)
        (refined_neg_budget_join (start := 7548) (m := 436) (n := 113)
          (refined_neg_budget_join (start := 7548) (m := 435) (n := 1)
            negative_ordinary_7548
            negative_exception_7983)
          (refined_neg_budget_join (start := 7984) (m := 112) (n := 1)
            negative_ordinary_7984
            negative_exception_8096))
        (refined_neg_budget_join (start := 8097) (m := 170) (n := 522)
          (refined_neg_budget_join (start := 8097) (m := 169) (n := 1)
            negative_ordinary_8097
            negative_exception_8266)
          (refined_neg_budget_join (start := 8267) (m := 156) (n := 366)
            negative_ordinary_8267
            (refined_neg_budget_join (start := 8423) (m := 1) (n := 365)
              negative_exception_8423
              negative_ordinary_8424)))))).trans (congrArg refinedNegDecode (by decide +kernel))

end PseudoPrime.PrimeTestBounds.MillerRabin
