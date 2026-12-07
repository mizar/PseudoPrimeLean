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

/-! # Certify a contiguous interval of negative spline parents -/

noncomputable section
namespace PseudoPrime.PrimeTestBounds.MillerRabin

-- A short block may contain a parent divided into 128 subcells.
set_option maxRecDepth 16384 in
/-- Reduce the local integer check including the right join. -/
private theorem check8789 :
    refinedNegIntBlock 8789 1
      (refinedLocalControls (refinedCoeffWindow refinedNegativeInput (refinedNegativeInput ^ 2)
        8786 5) 8786) =
      (69724137330699124736, 0,
        36091540930986852212904195784704) := by
  decide +kernel

/-- Check the exceptional parent cells beginning at 8789, including their right join. -/
private theorem negative_exception_8789 :
    refinedNegBudgetSums 8789 1 = refinedNegDecode
      (69724137330699124736, 0,
        36091540930986852212904195784704) :=
  (refined_neg_budget_of_residue 8789 1 refined_negative_input_residue
    (by decide) (by decide) (by decide)).trans (congrArg refinedNegDecode check8789)

/-- Check the common sign of the contributing coefficients. -/
private theorem coeff8790 :
    refinedNegCoeffMask (8790 - 3) (43 + 4) = refinedNegSignMask true (43 + 4) := by
  decide +kernel

/-- Check the common sign of the contributing second differences. -/
private theorem delta8790 :
    refinedNegDeltaMask (8790 - 3) (43 + 1) = refinedNegSignMask true (43 + 1) := by
  decide +kernel

/-- Reduce the three packed integer totals for this interval. -/
private theorem value8790 : refinedNegRegularNums 8790 43 true true =
    (110887053912728795332608, 0,
        804657830684238402858920844460032) := by
  decide +kernel

/-- Verify the ordinary negative parents starting at 8790 and their right endpoint. -/
private theorem negative_ordinary_8790 :
    refinedNegBudgetSums 8790 43 = refinedNegDecode
      (110887053912728795332608, 0,
        804657830684238402858920844460032) :=
  (refined_neg_regular_checked (start := 8790) (count := 43) (s := true) (t := true)
    (by decide) (by decide) (by decide) (by decide +kernel) coeff8790 delta8790).trans
    (congrArg refinedNegDecode value8790)

-- A short block may contain a parent divided into 128 subcells.
set_option maxRecDepth 16384 in
/-- Reduce the local integer check including the right join. -/
private theorem check8833 :
    refinedNegIntBlock 8833 4
      (refinedLocalControls (refinedCoeffWindow refinedNegativeInput (refinedNegativeInput ^ 2)
        8830 8) 8830) =
      (5724166622898234072452728, 9969138100315066181274192,
        5080655498344230844205777882656) := by
  decide +kernel

/-- Check the exceptional parent cells beginning at 8833, including their right join. -/
private theorem negative_exception_8833 :
    refinedNegBudgetSums 8833 4 = refinedNegDecode
      (5724166622898234072452728, 9969138100315066181274192,
        5080655498344230844205777882656) :=
  (refined_neg_budget_of_residue 8833 4 refined_negative_input_residue
    (by decide) (by decide) (by decide)).trans (congrArg refinedNegDecode check8833)

/-- Check the common sign of the contributing coefficients. -/
private theorem coeff8837 :
    refinedNegCoeffMask (8837 - 3) (155 + 4) = refinedNegSignMask false (155 + 4) := by
  decide +kernel

/-- Check the common sign of the contributing second differences. -/
private theorem delta8837 :
    refinedNegDeltaMask (8837 - 3) (155 + 1) = refinedNegSignMask true (155 + 1) := by
  decide +kernel

/-- Reduce the three packed integer totals for this interval. -/
private theorem value8837 : refinedNegRegularNums 8837 155 false true =
    (2778746918480229918081024, 0,
        25723231533731505432474924009652224) := by
  decide +kernel

/-- Verify the ordinary negative parents starting at 8837 and their right endpoint. -/
private theorem negative_ordinary_8837 :
    refinedNegBudgetSums 8837 155 = refinedNegDecode
      (2778746918480229918081024, 0,
        25723231533731505432474924009652224) :=
  (refined_neg_regular_checked (start := 8837) (count := 155) (s := false) (t := true)
    (by decide) (by decide) (by decide) (by decide +kernel) coeff8837 delta8837).trans
    (congrArg refinedNegDecode value8837)

-- A short block may contain a parent divided into 128 subcells.
set_option maxRecDepth 16384 in
/-- Reduce the local integer check including the right join. -/
private theorem check8992 :
    refinedNegIntBlock 8992 1
      (refinedLocalControls (refinedCoeffWindow refinedNegativeInput (refinedNegativeInput ^ 2)
        8989 5) 8989) =
      (218776011163571847168, 0,
        313513252813463473570414224998400) := by
  decide +kernel

/-- Check the exceptional parent cells beginning at 8992, including their right join. -/
private theorem negative_exception_8992 :
    refinedNegBudgetSums 8992 1 = refinedNegDecode
      (218776011163571847168, 0,
        313513252813463473570414224998400) :=
  (refined_neg_budget_of_residue 8992 1 refined_negative_input_residue
    (by decide) (by decide) (by decide)).trans (congrArg refinedNegDecode check8992)

/-- Check the common sign of the contributing coefficients. -/
private theorem coeff8993 :
    refinedNegCoeffMask (8993 - 3) (155 + 4) = refinedNegSignMask false (155 + 4) := by
  decide +kernel

/-- Check the common sign of the contributing second differences. -/
private theorem delta8993 :
    refinedNegDeltaMask (8993 - 3) (155 + 1) = refinedNegSignMask false (155 + 1) := by
  decide +kernel

/-- Reduce the three packed integer totals for this interval. -/
private theorem value8993 : refinedNegRegularNums 8993 155 false false =
    (1931726582904660035764224, 0,
        71231473431470291964018013312647168) := by
  decide +kernel

/-- Verify the ordinary negative parents starting at 8993 and their right endpoint. -/
private theorem negative_ordinary_8993 :
    refinedNegBudgetSums 8993 155 = refinedNegDecode
      (1931726582904660035764224, 0,
        71231473431470291964018013312647168) :=
  (refined_neg_regular_checked (start := 8993) (count := 155) (s := false) (t := false)
    (by decide) (by decide) (by decide) (by decide +kernel) coeff8993 delta8993).trans
    (congrArg refinedNegDecode value8993)

-- A short block may contain a parent divided into 128 subcells.
set_option maxRecDepth 16384 in
/-- Reduce the local integer check including the right join. -/
private theorem check9148 :
    refinedNegIntBlock 9148 1
      (refinedLocalControls (refinedCoeffWindow refinedNegativeInput (refinedNegativeInput ^ 2)
        9145 5) 9145) =
      (181367376739998007296, 0,
        617676761337056424023551717146624) := by
  decide +kernel

/-- Check the exceptional parent cells beginning at 9148, including their right join. -/
private theorem negative_exception_9148 :
    refinedNegBudgetSums 9148 1 = refinedNegDecode
      (181367376739998007296, 0,
        617676761337056424023551717146624) :=
  (refined_neg_budget_of_residue 9148 1 refined_negative_input_residue
    (by decide) (by decide) (by decide)).trans (congrArg refinedNegDecode check9148)

/-- Check the common sign of the contributing coefficients. -/
private theorem coeff9149 :
    refinedNegCoeffMask (9149 - 3) (882 + 4) = refinedNegSignMask false (882 + 4) := by
  decide +kernel

/-- Check the common sign of the contributing second differences. -/
private theorem delta9149 :
    refinedNegDeltaMask (9149 - 3) (882 + 1) = refinedNegSignMask true (882 + 1) := by
  decide +kernel

/-- Reduce the three packed integer totals for this interval. -/
private theorem value9149 : refinedNegRegularNums 9149 882 false true =
    (31282220112374246064930816, 0,
        737961698773034919835075327524077568) := by
  decide +kernel

/-- Verify the ordinary negative parents starting at 9149 and their right endpoint. -/
private theorem negative_ordinary_9149 :
    refinedNegBudgetSums 9149 882 = refinedNegDecode
      (31282220112374246064930816, 0,
        737961698773034919835075327524077568) :=
  (refined_neg_regular_checked (start := 9149) (count := 882) (s := false) (t := true)
    (by decide) (by decide) (by decide) (by decide +kernel) coeff9149 delta9149).trans
    (congrArg refinedNegDecode value9149)

-- A short block may contain a parent divided into 128 subcells.
set_option maxRecDepth 16384 in
/-- Reduce the local integer check including the right join. -/
private theorem check10031 :
    refinedNegIntBlock 10031 4
      (refinedLocalControls (refinedCoeffWindow refinedNegativeInput (refinedNegativeInput ^ 2)
        10028 8) 10028) =
      (26486269569053865630913040, 807120180535300668401952,
        10999478729192448043045441533920) := by
  decide +kernel

/-- Check the exceptional parent cells beginning at 10031, including their right join. -/
private theorem negative_exception_10031 :
    refinedNegBudgetSums 10031 4 = refinedNegDecode
      (26486269569053865630913040, 807120180535300668401952,
        10999478729192448043045441533920) :=
  (refined_neg_budget_of_residue 10031 4 refined_negative_input_residue
    (by decide) (by decide) (by decide)).trans (congrArg refinedNegDecode check10031)

/-- Check the common sign of the contributing coefficients. -/
private theorem coeff10035 :
    refinedNegCoeffMask (10035 - 3) (94 + 4) = refinedNegSignMask true (94 + 4) := by
  decide +kernel

/-- Check the common sign of the contributing second differences. -/
private theorem delta10035 :
    refinedNegDeltaMask (10035 - 3) (94 + 1) = refinedNegSignMask true (94 + 1) := by
  decide +kernel

/-- Reduce the three packed integer totals for this interval. -/
private theorem value10035 : refinedNegRegularNums 10035 94 true true =
    (236935255023368695152640, 0,
        6274888274052807875261860780441600) := by
  decide +kernel

/-- Verify the ordinary negative parents starting at 10035 and their right endpoint. -/
private theorem negative_ordinary_10035 :
    refinedNegBudgetSums 10035 94 = refinedNegDecode
      (236935255023368695152640, 0,
        6274888274052807875261860780441600) :=
  (refined_neg_regular_checked (start := 10035) (count := 94) (s := true) (t := true)
    (by decide) (by decide) (by decide) (by decide +kernel) coeff10035 delta10035).trans
    (congrArg refinedNegDecode value10035)

-- A short block may contain a parent divided into 128 subcells.
set_option maxRecDepth 16384 in
/-- Reduce the local integer check including the right join. -/
private theorem check10129 :
    refinedNegIntBlock 10129 1
      (refinedLocalControls (refinedCoeffWindow refinedNegativeInput (refinedNegativeInput ^ 2)
        10126 5) 10126) =
      (23384867571852935168, 0,
        132322299902127136488737367654400) := by
  decide +kernel

/-- Check the exceptional parent cells beginning at 10129, including their right join. -/
private theorem negative_exception_10129 :
    refinedNegBudgetSums 10129 1 = refinedNegDecode
      (23384867571852935168, 0,
        132322299902127136488737367654400) :=
  (refined_neg_budget_of_residue 10129 1 refined_negative_input_residue
    (by decide) (by decide) (by decide)).trans (congrArg refinedNegDecode check10129)

/-- Check the common sign of the contributing coefficients. -/
private theorem coeff10130 :
    refinedNegCoeffMask (10130 - 3) (991 + 4) = refinedNegSignMask true (991 + 4) := by
  decide +kernel

/-- Check the common sign of the contributing second differences. -/
private theorem delta10130 :
    refinedNegDeltaMask (10130 - 3) (991 + 1) = refinedNegSignMask false (991 + 1) := by
  decide +kernel

/-- Reduce the three packed integer totals for this interval. -/
private theorem value10130 : refinedNegRegularNums 10130 991 true false =
    (17456991275399230384652288, 0,
        395648041941520925562004660943847424) := by
  decide +kernel

/-- Verify the ordinary negative parents starting at 10130 and their right endpoint. -/
private theorem negative_ordinary_10130 :
    refinedNegBudgetSums 10130 991 = refinedNegDecode
      (17456991275399230384652288, 0,
        395648041941520925562004660943847424) :=
  (refined_neg_regular_checked (start := 10130) (count := 991) (s := true) (t := false)
    (by decide) (by decide) (by decide) (by decide +kernel) coeff10130 delta10130).trans
    (congrArg refinedNegDecode value10130)

-- A short block may contain a parent divided into 128 subcells.
set_option maxRecDepth 16384 in
/-- Reduce the local integer check including the right join. -/
private theorem check11121 :
    refinedNegIntBlock 11121 4
      (refinedLocalControls (refinedCoeffWindow refinedNegativeInput (refinedNegativeInput ^ 2)
        11118 8) 11118) =
      (41735920629204106954847578, 0,
        15021017570933131904720463465216) := by
  decide +kernel

/-- Check the exceptional parent cells beginning at 11121, including their right join. -/
private theorem negative_exception_11121 :
    refinedNegBudgetSums 11121 4 = refinedNegDecode
      (41735920629204106954847578, 0,
        15021017570933131904720463465216) :=
  (refined_neg_budget_of_residue 11121 4 refined_negative_input_residue
    (by decide) (by decide) (by decide)).trans (congrArg refinedNegDecode check11121)

/-- Check the common sign of the contributing coefficients. -/
private theorem coeff11125 :
    refinedNegCoeffMask (11125 - 3) (125 + 4) = refinedNegSignMask false (125 + 4) := by
  decide +kernel

/-- Check the common sign of the contributing second differences. -/
private theorem delta11125 :
    refinedNegDeltaMask (11125 - 3) (125 + 1) = refinedNegSignMask false (125 + 1) := by
  decide +kernel

/-- Reduce the three packed integer totals for this interval. -/
private theorem value11125 : refinedNegRegularNums 11125 125 false false =
    (1697062175440737942552576, 0,
        50757605597666473657228576507822080) := by
  decide +kernel

/-- Verify the ordinary negative parents starting at 11125 and their right endpoint. -/
private theorem negative_ordinary_11125 :
    refinedNegBudgetSums 11125 125 = refinedNegDecode
      (1697062175440737942552576, 0,
        50757605597666473657228576507822080) :=
  (refined_neg_regular_checked (start := 11125) (count := 125) (s := false) (t := false)
    (by decide) (by decide) (by decide) (by decide +kernel) coeff11125 delta11125).trans
    (congrArg refinedNegDecode value11125)

-- A short block may contain a parent divided into 128 subcells.
set_option maxRecDepth 16384 in
/-- Reduce the local integer check including the right join. -/
private theorem check11250 :
    refinedNegIntBlock 11250 1
      (refinedLocalControls (refinedCoeffWindow refinedNegativeInput (refinedNegativeInput ^ 2)
        11247 5) 11247) =
      (114559688394791141376, 0,
        811186565049399821717403837923328) := by
  decide +kernel

/-- Check the exceptional parent cells beginning at 11250, including their right join. -/
private theorem negative_exception_11250 :
    refinedNegBudgetSums 11250 1 = refinedNegDecode
      (114559688394791141376, 0,
        811186565049399821717403837923328) :=
  (refined_neg_budget_of_residue 11250 1 refined_negative_input_residue
    (by decide) (by decide) (by decide)).trans (congrArg refinedNegDecode check11250)

/-- Check the common sign of the contributing coefficients. -/
private theorem coeff11251 :
    refinedNegCoeffMask (11251 - 3) (1158 + 4) = refinedNegSignMask false (1158 + 4) := by
  decide +kernel

/-- Check the common sign of the contributing second differences. -/
private theorem delta11251 :
    refinedNegDeltaMask (11251 - 3) (1158 + 1) = refinedNegSignMask true (1158 + 1) := by
  decide +kernel

/-- Reduce the three packed integer totals for this interval. -/
private theorem value11251 : refinedNegRegularNums 11251 1158 false true =
    (82312887356026723198599168, 0,
        2583590681949446439489835636296253440) := by
  decide +kernel

/-- Verify the ordinary negative parents starting at 11251 and their right endpoint. -/
private theorem negative_ordinary_11251 :
    refinedNegBudgetSums 11251 1158 = refinedNegDecode
      (82312887356026723198599168, 0,
        2583590681949446439489835636296253440) :=
  (refined_neg_regular_checked (start := 11251) (count := 1158) (s := false) (t := true)
    (by decide) (by decide) (by decide) (by decide +kernel) coeff11251 delta11251).trans
    (congrArg refinedNegDecode value11251)

-- A short block may contain a parent divided into 128 subcells.
set_option maxRecDepth 16384 in
/-- Reduce the local integer check including the right join. -/
private theorem check12409 :
    refinedNegIntBlock 12409 4
      (refinedLocalControls (refinedCoeffWindow refinedNegativeInput (refinedNegativeInput ^ 2)
        12406 8) 12406) =
      (63714102864716673876322304, 2232723508308557994444800,
        30472382666027883523656414414848) := by
  decide +kernel

/-- Check the exceptional parent cells beginning at 12409, including their right join. -/
private theorem negative_exception_12409 :
    refinedNegBudgetSums 12409 4 = refinedNegDecode
      (63714102864716673876322304, 2232723508308557994444800,
        30472382666027883523656414414848) :=
  (refined_neg_budget_of_residue 12409 4 refined_negative_input_residue
    (by decide) (by decide) (by decide)).trans (congrArg refinedNegDecode check12409)

/-- Check the common sign of the contributing coefficients. -/
private theorem coeff12413 :
    refinedNegCoeffMask (12413 - 3) (108 + 4) = refinedNegSignMask true (108 + 4) := by
  decide +kernel

/-- Check the common sign of the contributing second differences. -/
private theorem delta12413 :
    refinedNegDeltaMask (12413 - 3) (108 + 1) = refinedNegSignMask true (108 + 1) := by
  decide +kernel

/-- Reduce the three packed integer totals for this interval. -/
private theorem value12413 : refinedNegRegularNums 12413 108 true true =
    (583476801693660769812480, 0,
        19820014861353286768831872941162496) := by
  decide +kernel

/-- Verify the ordinary negative parents starting at 12413 and their right endpoint. -/
private theorem negative_ordinary_12413 :
    refinedNegBudgetSums 12413 108 = refinedNegDecode
      (583476801693660769812480, 0,
        19820014861353286768831872941162496) :=
  (refined_neg_regular_checked (start := 12413) (count := 108) (s := true) (t := true)
    (by decide) (by decide) (by decide) (by decide +kernel) coeff12413 delta12413).trans
    (congrArg refinedNegDecode value12413)

-- A short block may contain a parent divided into 128 subcells.
set_option maxRecDepth 16384 in
/-- Reduce the local integer check including the right join. -/
private theorem check12521 :
    refinedNegIntBlock 12521 1
      (refinedLocalControls (refinedCoeffWindow refinedNegativeInput (refinedNegativeInput ^ 2)
        12518 5) 12518) =
      (51434160638082859008, 0,
        365306838672368387759209527115776) := by
  decide +kernel

/-- Check the exceptional parent cells beginning at 12521, including their right join. -/
private theorem negative_exception_12521 :
    refinedNegBudgetSums 12521 1 = refinedNegDecode
      (51434160638082859008, 0,
        365306838672368387759209527115776) :=
  (refined_neg_budget_of_residue 12521 1 refined_negative_input_residue
    (by decide) (by decide) (by decide)).trans (congrArg refinedNegDecode check12521)

/-- Check the common sign of the contributing coefficients. -/
private theorem coeff12522 :
    refinedNegCoeffMask (12522 - 3) (1203 + 4) = refinedNegSignMask true (1203 + 4) := by
  decide +kernel

/-- Check the common sign of the contributing second differences. -/
private theorem delta12522 :
    refinedNegDeltaMask (12522 - 3) (1203 + 1) = refinedNegSignMask false (1203 + 1) := by
  decide +kernel

/-- Reduce the three packed integer totals for this interval. -/
private theorem value12522 : refinedNegRegularNums 12522 1203 true false =
    (41679695719461093161566208, 0,
        1367800984689252269590399564631769088) := by
  decide +kernel

/-- Verify the ordinary negative parents starting at 12522 and their right endpoint. -/
private theorem negative_ordinary_12522 :
    refinedNegBudgetSums 12522 1203 = refinedNegDecode
      (41679695719461093161566208, 0,
        1367800984689252269590399564631769088) :=
  (refined_neg_regular_checked (start := 12522) (count := 1203) (s := true) (t := false)
    (by decide) (by decide) (by decide) (by decide +kernel) coeff12522 delta12522).trans
    (congrArg refinedNegDecode value12522)

-- A short block may contain a parent divided into 128 subcells.
set_option maxRecDepth 16384 in
/-- Reduce the local integer check including the right join. -/
private theorem check13725 :
    refinedNegIntBlock 13725 4
      (refinedLocalControls (refinedCoeffWindow refinedNegativeInput (refinedNegativeInput ^ 2)
        13722 8) 13722) =
      (12691433893754795478253504, 86097460875832880012861312,
        29160006036929191474180964996480) := by
  decide +kernel

/-- Check the exceptional parent cells beginning at 13725, including their right join. -/
private theorem negative_exception_13725 :
    refinedNegBudgetSums 13725 4 = refinedNegDecode
      (12691433893754795478253504, 86097460875832880012861312,
        29160006036929191474180964996480) :=
  (refined_neg_budget_of_residue 13725 4 refined_negative_input_residue
    (by decide) (by decide) (by decide)).trans (congrArg refinedNegDecode check13725)

/-- Check the common sign of the contributing coefficients. -/
private theorem coeff13729 :
    refinedNegCoeffMask (13729 - 3) (142 + 4) = refinedNegSignMask false (142 + 4) := by
  decide +kernel

/-- Check the common sign of the contributing second differences. -/
private theorem delta13729 :
    refinedNegDeltaMask (13729 - 3) (142 + 1) = refinedNegSignMask false (142 + 1) := by
  decide +kernel

/-- Reduce the three packed integer totals for this interval. -/
private theorem value13729 : refinedNegRegularNums 13729 142 false false =
    (3932872095086353773133824, 0,
        152938992239843162462178985994354688) := by
  decide +kernel

/-- Verify the ordinary negative parents starting at 13729 and their right endpoint. -/
private theorem negative_ordinary_13729 :
    refinedNegBudgetSums 13729 142 = refinedNegDecode
      (3932872095086353773133824, 0,
        152938992239843162462178985994354688) :=
  (refined_neg_regular_checked (start := 13729) (count := 142) (s := false) (t := false)
    (by decide) (by decide) (by decide) (by decide +kernel) coeff13729 delta13729).trans
    (congrArg refinedNegDecode value13729)

-- A short block may contain a parent divided into 128 subcells.
set_option maxRecDepth 16384 in
/-- Reduce the local integer check including the right join. -/
private theorem check13871 :
    refinedNegIntBlock 13871 1
      (refinedLocalControls (refinedCoeffWindow refinedNegativeInput (refinedNegativeInput ^ 2)
        13868 5) 13868) =
      (195142480338089017344, 0,
        2164264040157476941944000060850176) := by
  decide +kernel

/-- Check the exceptional parent cells beginning at 13871, including their right join. -/
private theorem negative_exception_13871 :
    refinedNegBudgetSums 13871 1 = refinedNegDecode
      (195142480338089017344, 0,
        2164264040157476941944000060850176) :=
  (refined_neg_budget_of_residue 13871 1 refined_negative_input_residue
    (by decide) (by decide) (by decide)).trans (congrArg refinedNegDecode check13871)

/-- Check the common sign of the contributing coefficients. -/
private theorem coeff13872 :
    refinedNegCoeffMask (13872 - 3) (1300 + 4) = refinedNegSignMask false (1300 + 4) := by
  decide +kernel

/-- Check the common sign of the contributing second differences. -/
private theorem delta13872 :
    refinedNegDeltaMask (13872 - 3) (1300 + 1) = refinedNegSignMask true (1300 + 1) := by
  decide +kernel

/-- Reduce the three packed integer totals for this interval. -/
private theorem value13872 : refinedNegRegularNums 13872 1300 false true =
    (145538057179699661658095616, 0,
        8893892978151566978461954720458080256) := by
  decide +kernel

/-- Verify the ordinary negative parents starting at 13872 and their right endpoint. -/
private theorem negative_ordinary_13872 :
    refinedNegBudgetSums 13872 1300 = refinedNegDecode
      (145538057179699661658095616, 0,
        8893892978151566978461954720458080256) :=
  (refined_neg_regular_checked (start := 13872) (count := 1300) (s := false) (t := true)
    (by decide) (by decide) (by decide) (by decide +kernel) coeff13872 delta13872).trans
    (congrArg refinedNegDecode value13872)

-- A short block may contain a parent divided into 128 subcells.
set_option maxRecDepth 16384 in
/-- Reduce the local integer check including the right join. -/
private theorem check15172 :
    refinedNegIntBlock 15172 1
      (refinedLocalControls (refinedCoeffWindow refinedNegativeInput (refinedNegativeInput ^ 2)
        15169 5) 15169) =
      (221658269452708872192, 0,
        3952515980218203182201976177819648) := by
  decide +kernel

/-- Check the exceptional parent cells beginning at 15172, including their right join. -/
private theorem negative_exception_15172 :
    refinedNegBudgetSums 15172 1 = refinedNegDecode
      (221658269452708872192, 0,
        3952515980218203182201976177819648) :=
  (refined_neg_budget_of_residue 15172 1 refined_negative_input_residue
    (by decide) (by decide) (by decide)).trans (congrArg refinedNegDecode check15172)

/-- Check the common sign of the contributing coefficients. -/
private theorem coeff15173 :
    refinedNegCoeffMask (15173 - 3) (333 + 4) = refinedNegSignMask false (333 + 4) := by
  decide +kernel

/-- Check the common sign of the contributing second differences. -/
private theorem delta15173 :
    refinedNegDeltaMask (15173 - 3) (333 + 1) = refinedNegSignMask false (333 + 1) := by
  decide +kernel

/-- Reduce the three packed integer totals for this interval. -/
private theorem value15173 : refinedNegRegularNums 15173 333 false false =
    (21946773083012847244345344, 0,
        619904261979685014279083499920031744) := by
  decide +kernel

/-- Verify the ordinary negative parents starting at 15173 and their right endpoint. -/
private theorem negative_ordinary_15173 :
    refinedNegBudgetSums 15173 333 = refinedNegDecode
      (21946773083012847244345344, 0,
        619904261979685014279083499920031744) :=
  (refined_neg_regular_checked (start := 15173) (count := 333) (s := false) (t := false)
    (by decide) (by decide) (by decide) (by decide +kernel) coeff15173 delta15173).trans
    (congrArg refinedNegDecode value15173)

-- A short block may contain a parent divided into 128 subcells.
set_option maxRecDepth 16384 in
/-- Reduce the local integer check including the right join. -/
private theorem check15506 :
    refinedNegIntBlock 15506 4
      (refinedLocalControls (refinedCoeffWindow refinedNegativeInput (refinedNegativeInput ^ 2)
        15503 8) 15503) =
      (7046629988247533214012848, 53717332826763899333256096,
        28218459972702673464834879472480) := by
  decide +kernel

/-- Check the exceptional parent cells beginning at 15506, including their right join. -/
private theorem negative_exception_15506 :
    refinedNegBudgetSums 15506 4 = refinedNegDecode
      (7046629988247533214012848, 53717332826763899333256096,
        28218459972702673464834879472480) :=
  (refined_neg_budget_of_residue 15506 4 refined_negative_input_residue
    (by decide) (by decide) (by decide)).trans (congrArg refinedNegDecode check15506)

/-- Check the common sign of the contributing coefficients. -/
private theorem coeff15510 :
    refinedNegCoeffMask (15510 - 3) (644 + 4) = refinedNegSignMask true (644 + 4) := by
  decide +kernel

/-- Check the common sign of the contributing second differences. -/
private theorem delta15510 :
    refinedNegDeltaMask (15510 - 3) (644 + 1) = refinedNegSignMask false (644 + 1) := by
  decide +kernel

/-- Reduce the three packed integer totals for this interval. -/
private theorem value15510 : refinedNegRegularNums 15510 644 true false =
    (22680113211518667738218496, 0,
        232586513254414482779851502515126272) := by
  decide +kernel

/-- Verify the ordinary negative parents starting at 15510 and their right endpoint. -/
private theorem negative_ordinary_15510 :
    refinedNegBudgetSums 15510 644 = refinedNegDecode
      (22680113211518667738218496, 0,
        232586513254414482779851502515126272) :=
  (refined_neg_regular_checked (start := 15510) (count := 644) (s := true) (t := false)
    (by decide) (by decide) (by decide) (by decide +kernel) coeff15510 delta15510).trans
    (congrArg refinedNegDecode value15510)

-- A short block may contain a parent divided into 128 subcells.
set_option maxRecDepth 16384 in
/-- Reduce the local integer check including the right join. -/
private theorem check16154 :
    refinedNegIntBlock 16154 1
      (refinedLocalControls (refinedCoeffWindow refinedNegativeInput (refinedNegativeInput ^ 2)
        16151 5) 16151) =
      (98917787450384547840, 0,
        197265272755293562479648071221248) := by
  decide +kernel

/-- Check the exceptional parent cells beginning at 16154, including their right join. -/
private theorem negative_exception_16154 :
    refinedNegBudgetSums 16154 1 = refinedNegDecode
      (98917787450384547840, 0,
        197265272755293562479648071221248) :=
  (refined_neg_budget_of_residue 16154 1 refined_negative_input_residue
    (by decide) (by decide) (by decide)).trans (congrArg refinedNegDecode check16154)

/-- Check the common sign of the contributing coefficients. -/
private theorem coeff16155 :
    refinedNegCoeffMask (16155 - 3) (142 + 4) = refinedNegSignMask true (142 + 4) := by
  decide +kernel

/-- Check the common sign of the contributing second differences. -/
private theorem delta16155 :
    refinedNegDeltaMask (16155 - 3) (142 + 1) = refinedNegSignMask true (142 + 1) := by
  decide +kernel

/-- Reduce the three packed integer totals for this interval. -/
private theorem value16155 : refinedNegRegularNums 16155 142 true true =
    (2081252630255757911408640, 0,
        13429816953116238141532435120128000) := by
  decide +kernel

/-- Verify the ordinary negative parents starting at 16155 and their right endpoint. -/
private theorem negative_ordinary_16155 :
    refinedNegBudgetSums 16155 142 = refinedNegDecode
      (2081252630255757911408640, 0,
        13429816953116238141532435120128000) :=
  (refined_neg_regular_checked (start := 16155) (count := 142) (s := true) (t := true)
    (by decide) (by decide) (by decide) (by decide +kernel) coeff16155 delta16155).trans
    (congrArg refinedNegDecode value16155)

-- A short block may contain a parent divided into 128 subcells.
set_option maxRecDepth 16384 in
/-- Reduce the local integer check including the right join. -/
private theorem check16297 :
    refinedNegIntBlock 16297 4
      (refinedLocalControls (refinedCoeffWindow refinedNegativeInput (refinedNegativeInput ^ 2)
        16294 8) 16294) =
      (3556394671994662293136512, 18680522394584246814450944,
        8253424846823701329116647259136) := by
  decide +kernel

/-- Check the exceptional parent cells beginning at 16297, including their right join. -/
private theorem negative_exception_16297 :
    refinedNegBudgetSums 16297 4 = refinedNegDecode
      (3556394671994662293136512, 18680522394584246814450944,
        8253424846823701329116647259136) :=
  (refined_neg_budget_of_residue 16297 4 refined_negative_input_residue
    (by decide) (by decide) (by decide)).trans (congrArg refinedNegDecode check16297)

/-- Check the common sign of the contributing coefficients. -/
private theorem coeff16301 :
    refinedNegCoeffMask (16301 - 3) (227 + 4) = refinedNegSignMask false (227 + 4) := by
  decide +kernel

/-- Check the common sign of the contributing second differences. -/
private theorem delta16301 :
    refinedNegDeltaMask (16301 - 3) (227 + 1) = refinedNegSignMask true (227 + 1) := by
  decide +kernel

/-- Reduce the three packed integer totals for this interval. -/
private theorem value16301 : refinedNegRegularNums 16301 227 false true =
    (38015672745496168234598400, 0,
        34164072297752166372710848590249984) := by
  decide +kernel

/-- Verify the ordinary negative parents starting at 16301 and their right endpoint. -/
private theorem negative_ordinary_16301 :
    refinedNegBudgetSums 16301 227 = refinedNegDecode
      (38015672745496168234598400, 0,
        34164072297752166372710848590249984) :=
  (refined_neg_regular_checked (start := 16301) (count := 227) (s := false) (t := true)
    (by decide) (by decide) (by decide) (by decide +kernel) coeff16301 delta16301).trans
    (congrArg refinedNegDecode value16301)

-- A short block may contain a parent divided into 128 subcells.
set_option maxRecDepth 16384 in
/-- Reduce the local integer check including the right join. -/
private theorem check16528 :
    refinedNegIntBlock 16528 4
      (refinedLocalControls (refinedCoeffWindow refinedNegativeInput (refinedNegativeInput ^ 2)
        16525 8) 16525) =
      (30551302247610115321990608, 0,
        17168447016178089427644657891104) := by
  decide +kernel

/-- Check the exceptional parent cells beginning at 16528, including their right join. -/
private theorem negative_exception_16528 :
    refinedNegBudgetSums 16528 4 = refinedNegDecode
      (30551302247610115321990608, 0,
        17168447016178089427644657891104) :=
  (refined_neg_budget_of_residue 16528 4 refined_negative_input_residue
    (by decide) (by decide) (by decide)).trans (congrArg refinedNegDecode check16528)

/-- The exact curvature, jump, and mass numerators of parents `[8789, 16532)`. -/
public theorem refined_negative_block_8789 :
    refinedNegBudgetSums 8789 7743 = refinedNegDecode
      (605772765648045202546525602, 171504297886339951004689296,
        15215264430182764708207710600817534208) :=
  (refined_neg_budget_join (start := 8789) (m := 3620) (n := 4123)
    (refined_neg_budget_join (start := 8789) (m := 1242) (n := 2378)
      (refined_neg_budget_join (start := 8789) (m := 203) (n := 1039)
        (refined_neg_budget_join (start := 8789) (m := 44) (n := 159)
          (refined_neg_budget_join (start := 8789) (m := 1) (n := 43)
            negative_exception_8789
            negative_ordinary_8790)
          (refined_neg_budget_join (start := 8833) (m := 4) (n := 155)
            negative_exception_8833
            negative_ordinary_8837))
        (refined_neg_budget_join (start := 8992) (m := 156) (n := 883)
          (refined_neg_budget_join (start := 8992) (m := 1) (n := 155)
            negative_exception_8992
            negative_ordinary_8993)
          (refined_neg_budget_join (start := 9148) (m := 1) (n := 882)
            negative_exception_9148
            negative_ordinary_9149)))
      (refined_neg_budget_join (start := 10031) (m := 1090) (n := 1288)
        (refined_neg_budget_join (start := 10031) (m := 98) (n := 992)
          (refined_neg_budget_join (start := 10031) (m := 4) (n := 94)
            negative_exception_10031
            negative_ordinary_10035)
          (refined_neg_budget_join (start := 10129) (m := 1) (n := 991)
            negative_exception_10129
            negative_ordinary_10130))
        (refined_neg_budget_join (start := 11121) (m := 129) (n := 1159)
          (refined_neg_budget_join (start := 11121) (m := 4) (n := 125)
            negative_exception_11121
            negative_ordinary_11125)
          (refined_neg_budget_join (start := 11250) (m := 1) (n := 1158)
            negative_exception_11250
            negative_ordinary_11251))))
    (refined_neg_budget_join (start := 12409) (m := 2763) (n := 1360)
      (refined_neg_budget_join (start := 12409) (m := 1316) (n := 1447)
        (refined_neg_budget_join (start := 12409) (m := 112) (n := 1204)
          (refined_neg_budget_join (start := 12409) (m := 4) (n := 108)
            negative_exception_12409
            negative_ordinary_12413)
          (refined_neg_budget_join (start := 12521) (m := 1) (n := 1203)
            negative_exception_12521
            negative_ordinary_12522))
        (refined_neg_budget_join (start := 13725) (m := 146) (n := 1301)
          (refined_neg_budget_join (start := 13725) (m := 4) (n := 142)
            negative_exception_13725
            negative_ordinary_13729)
          (refined_neg_budget_join (start := 13871) (m := 1) (n := 1300)
            negative_exception_13871
            negative_ordinary_13872)))
      (refined_neg_budget_join (start := 15172) (m := 982) (n := 378)
        (refined_neg_budget_join (start := 15172) (m := 334) (n := 648)
          (refined_neg_budget_join (start := 15172) (m := 1) (n := 333)
            negative_exception_15172
            negative_ordinary_15173)
          (refined_neg_budget_join (start := 15506) (m := 4) (n := 644)
            negative_exception_15506
            negative_ordinary_15510))
        (refined_neg_budget_join (start := 16154) (m := 143) (n := 235)
          (refined_neg_budget_join (start := 16154) (m := 1) (n := 142)
            negative_exception_16154
            negative_ordinary_16155)
          (refined_neg_budget_join (start := 16297) (m := 4) (n := 231)
            negative_exception_16297
            (refined_neg_budget_join (start := 16301) (m := 227) (n := 4)
              negative_ordinary_16301
              negative_exception_16528)))))).trans (congrArg refinedNegDecode (by decide +kernel))

end PseudoPrime.PrimeTestBounds.MillerRabin
