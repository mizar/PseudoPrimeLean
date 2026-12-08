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
private theorem check27947 :
    refinedNegIntBlock 27947 1
        (refinedLocalControls
          (refinedCoeffWindow refinedNegativeInput (refinedNegativeInput ^ 2) 27944 5) 27944) =
      (26496373597040553345024, 0, 2354736357703076277646152704431489024) := by
  decide +kernel

/-- Check the exceptional parent cells beginning at 27947, including their right join. -/
private theorem negative_exception_27947 :
    refinedNegBudgetSums 27947 1 =
      refinedNegDecode (26496373597040553345024, 0, 2354736357703076277646152704431489024) :=
  (refined_neg_budget_of_residue 27947 1 refined_negative_input_residue (by decide) (by decide)
        (by decide)).trans
    (congrArg refinedNegDecode check27947)

/-- Check the common sign of the contributing coefficients. -/
private theorem coeff27948 :
    refinedNegCoeffMask (27948 - 3) (1675 + 4) = refinedNegSignMask true (1675 + 4) := by
  decide +kernel

/-- Check the common sign of the contributing second differences. -/
private theorem delta27948 :
    refinedNegDeltaMask (27948 - 3) (1675 + 1) = refinedNegSignMask false (1675 + 1) := by
  decide +kernel

/-- Reduce the three packed integer totals for this interval. -/
private theorem value27948 :
    refinedNegRegularNums 27948 1675 true false =
      (56096471767262533509571788800, 0, 5054920558374590879140620665401284493312) := by
  decide +kernel

/-- Verify the ordinary negative parents starting at 27948 and their right endpoint. -/
private theorem negative_ordinary_27948 :
    refinedNegBudgetSums 27948 1675 =
      refinedNegDecode
        (56096471767262533509571788800, 0, 5054920558374590879140620665401284493312) :=
  (refined_neg_regular_checked (start := 27948) (count := 1675) (s := true) (t := false) (by decide)
        (by decide) (by decide) (by decide +kernel) coeff27948 delta27948).trans
    (congrArg refinedNegDecode value27948)

-- A short block may contain a parent divided into 128 subcells.
set_option maxRecDepth 16384 in
/-- Reduce the local integer check including the right join. -/
private theorem check29623 :
    refinedNegIntBlock 29623 4
        (refinedLocalControls
          (refinedCoeffWindow refinedNegativeInput (refinedNegativeInput ^ 2) 29620 8) 29620) =
      (154849256169264897821383443832, 0, 46466790664791363933759890367254928) := by
  decide +kernel

/-- Check the exceptional parent cells beginning at 29623, including their right join. -/
private theorem negative_exception_29623 :
    refinedNegBudgetSums 29623 4 =
      refinedNegDecode (154849256169264897821383443832, 0, 46466790664791363933759890367254928) :=
  (refined_neg_budget_of_residue 29623 4 refined_negative_input_residue (by decide) (by decide)
        (by decide)).trans
    (congrArg refinedNegDecode check29623)

/-- Check the common sign of the contributing coefficients. -/
private theorem coeff29627 :
    refinedNegCoeffMask (29627 - 3) (25 + 4) = refinedNegSignMask false (25 + 4) := by
  decide +kernel

/-- Check the common sign of the contributing second differences. -/
private theorem delta29627 :
    refinedNegDeltaMask (29627 - 3) (25 + 1) = refinedNegSignMask false (25 + 1) := by
  decide +kernel

/-- Reduce the three packed integer totals for this interval. -/
private theorem value29627 :
    refinedNegRegularNums 29627 25 false false =
      (158904240021188418367635456, 0, 7842450110110323791275048231256457216) := by
  decide +kernel

/-- Verify the ordinary negative parents starting at 29627 and their right endpoint. -/
private theorem negative_ordinary_29627 :
    refinedNegBudgetSums 29627 25 =
      refinedNegDecode (158904240021188418367635456, 0, 7842450110110323791275048231256457216) :=
  (refined_neg_regular_checked (start := 29627) (count := 25) (s := false) (t := false) (by decide)
        (by decide) (by decide) (by decide +kernel) coeff29627 delta29627).trans
    (congrArg refinedNegDecode value29627)

-- A short block may contain a parent divided into 128 subcells.
set_option maxRecDepth 16384 in
/-- Reduce the local integer check including the right join. -/
private theorem check29652 :
    refinedNegIntBlock 29652 1
        (refinedLocalControls
          (refinedCoeffWindow refinedNegativeInput (refinedNegativeInput ^ 2) 29649 5) 29649) =
      (254761646967393523236864, 0, 610858503426311578855222332855681024) := by
  decide +kernel

/-- Check the exceptional parent cells beginning at 29652, including their right join. -/
private theorem negative_exception_29652 :
    refinedNegBudgetSums 29652 1 =
      refinedNegDecode (254761646967393523236864, 0, 610858503426311578855222332855681024) :=
  (refined_neg_budget_of_residue 29652 1 refined_negative_input_residue (by decide) (by decide)
        (by decide)).trans
    (congrArg refinedNegDecode check29652)

/-- Check the common sign of the contributing coefficients. -/
private theorem coeff29653 :
    refinedNegCoeffMask (29653 - 3) (1027 + 4) = refinedNegSignMask false (1027 + 4) := by
  decide +kernel

/-- Check the common sign of the contributing second differences. -/
private theorem delta29653 :
    refinedNegDeltaMask (29653 - 3) (1027 + 1) = refinedNegSignMask true (1027 + 1) := by
  decide +kernel

/-- Reduce the three packed integer totals for this interval. -/
private theorem value29653 :
    refinedNegRegularNums 29653 1027 false true =
      (372672580857733392221397417984, 0, 6766073826708230327469735853075992674304) := by
  decide +kernel

/-- Verify the ordinary negative parents starting at 29653 and their right endpoint. -/
private theorem negative_ordinary_29653 :
    refinedNegBudgetSums 29653 1027 =
      refinedNegDecode
        (372672580857733392221397417984, 0, 6766073826708230327469735853075992674304) :=
  (refined_neg_regular_checked (start := 29653) (count := 1027) (s := false) (t := true) (by decide)
        (by decide) (by decide) (by decide +kernel) coeff29653 delta29653).trans
    (congrArg refinedNegDecode value29653)

-- A short block may contain a parent divided into 128 subcells.
set_option maxRecDepth 16384 in
/-- Reduce the local integer check including the right join. -/
private theorem check30680 :
    refinedNegIntBlock 30680 4
        (refinedLocalControls
          (refinedCoeffWindow refinedNegativeInput (refinedNegativeInput ^ 2) 30677 8) 30677) =
      (318095261397338542458054707088, 29164170888646234639283033664,
        221932837329868290344837991835027584) := by
  decide +kernel

/-- Check the exceptional parent cells beginning at 30680, including their right join. -/
private theorem negative_exception_30680 :
    refinedNegBudgetSums 30680 4 =
      refinedNegDecode
        (318095261397338542458054707088, 29164170888646234639283033664,
          221932837329868290344837991835027584) :=
  (refined_neg_budget_of_residue 30680 4 refined_negative_input_residue (by decide) (by decide)
        (by decide)).trans
    (congrArg refinedNegDecode check30680)

/-- Check the common sign of the contributing coefficients. -/
private theorem coeff30684 :
    refinedNegCoeffMask (30684 - 3) (1390 + 4) = refinedNegSignMask true (1390 + 4) := by
  decide +kernel

/-- Check the common sign of the contributing second differences. -/
private theorem delta30684 :
    refinedNegDeltaMask (30684 - 3) (1390 + 1) = refinedNegSignMask true (1390 + 1) := by
  decide +kernel

/-- Reduce the three packed integer totals for this interval. -/
private theorem value30684 :
    refinedNegRegularNums 30684 1390 true true =
      (332976027037304532050729140224, 0, 41803945592361197783521705477663554011136) := by
  decide +kernel

/-- Verify the ordinary negative parents starting at 30684 and their right endpoint. -/
private theorem negative_ordinary_30684 :
    refinedNegBudgetSums 30684 1390 =
      refinedNegDecode
        (332976027037304532050729140224, 0, 41803945592361197783521705477663554011136) :=
  (refined_neg_regular_checked (start := 30684) (count := 1390) (s := true) (t := true) (by decide)
        (by decide) (by decide) (by decide +kernel) coeff30684 delta30684).trans
    (congrArg refinedNegDecode value30684)

-- A short block may contain a parent divided into 128 subcells.
set_option maxRecDepth 16384 in
/-- Reduce the local integer check including the right join. -/
private theorem check32074 :
    refinedNegIntBlock 32074 1
        (refinedLocalControls
          (refinedCoeffWindow refinedNegativeInput (refinedNegativeInput ^ 2) 32071 5) 32071) =
      (343271263271656946515968, 0, 76794525608045669279607742841877430272) := by
  decide +kernel

/-- Check the exceptional parent cells beginning at 32074, including their right join. -/
private theorem negative_exception_32074 :
    refinedNegBudgetSums 32074 1 =
      refinedNegDecode (343271263271656946515968, 0, 76794525608045669279607742841877430272) :=
  (refined_neg_budget_of_residue 32074 1 refined_negative_input_residue (by decide) (by decide)
        (by decide)).trans
    (congrArg refinedNegDecode check32074)

/-- Check the common sign of the contributing coefficients. -/
private theorem coeff32075 :
    refinedNegCoeffMask (32075 - 3) (2200 + 4) = refinedNegSignMask true (2200 + 4) := by
  decide +kernel

/-- Check the common sign of the contributing second differences. -/
private theorem delta32075 :
    refinedNegDeltaMask (32075 - 3) (2200 + 1) = refinedNegSignMask false (2200 + 1) := by
  decide +kernel

/-- Reduce the three packed integer totals for this interval. -/
private theorem value32075 :
    refinedNegRegularNums 32075 2200 true false =
      (1203950832670188709511617609728, 0, 228854719881766878694980840662005960409088) := by
  decide +kernel

/-- Verify the ordinary negative parents starting at 32075 and their right endpoint. -/
private theorem negative_ordinary_32075 :
    refinedNegBudgetSums 32075 2200 =
      refinedNegDecode
        (1203950832670188709511617609728, 0, 228854719881766878694980840662005960409088) :=
  (refined_neg_regular_checked (start := 32075) (count := 2200) (s := true) (t := false) (by decide)
        (by decide) (by decide) (by decide +kernel) coeff32075 delta32075).trans
    (congrArg refinedNegDecode value32075)

-- A short block may contain a parent divided into 128 subcells.
set_option maxRecDepth 16384 in
/-- Reduce the local integer check including the right join. -/
private theorem check34275 :
    refinedNegIntBlock 34275 1
        (refinedLocalControls
          (refinedCoeffWindow refinedNegativeInput (refinedNegativeInput ^ 2) 34272 5) 34272) =
      (1132681993645796312727552, 0, 26950409151076230379900372849556193280) := by
  decide +kernel

/-- Check the exceptional parent cells beginning at 34275, including their right join. -/
private theorem negative_exception_34275 :
    refinedNegBudgetSums 34275 1 =
      refinedNegDecode (1132681993645796312727552, 0, 26950409151076230379900372849556193280) :=
  (refined_neg_budget_of_residue 34275 1 refined_negative_input_residue (by decide) (by decide)
        (by decide)).trans
    (congrArg refinedNegDecode check34275)

/-- Check the common sign of the contributing coefficients. -/
private theorem coeff34276 :
    refinedNegCoeffMask (34276 - 3) (175 + 4) = refinedNegSignMask true (175 + 4) := by
  decide +kernel

/-- Check the common sign of the contributing second differences. -/
private theorem delta34276 :
    refinedNegDeltaMask (34276 - 3) (175 + 1) = refinedNegSignMask true (175 + 1) := by
  decide +kernel

/-- Reduce the three packed integer totals for this interval. -/
private theorem value34276 :
    refinedNegRegularNums 34276 175 true true =
      (37709671940658419340934529024, 0, 2359518920027668126332245462777921011712) := by
  decide +kernel

/-- Verify the ordinary negative parents starting at 34276 and their right endpoint. -/
private theorem negative_ordinary_34276 :
    refinedNegBudgetSums 34276 175 =
      refinedNegDecode
        (37709671940658419340934529024, 0, 2359518920027668126332245462777921011712) :=
  (refined_neg_regular_checked (start := 34276) (count := 175) (s := true) (t := true) (by decide)
        (by decide) (by decide) (by decide +kernel) coeff34276 delta34276).trans
    (congrArg refinedNegDecode value34276)

-- A short block may contain a parent divided into 128 subcells.
set_option maxRecDepth 16384 in
/-- Reduce the local integer check including the right join. -/
private theorem check34451 :
    refinedNegIntBlock 34451 4
        (refinedLocalControls
          (refinedCoeffWindow refinedNegativeInput (refinedNegativeInput ^ 2) 34448 8) 34448) =
      (547895039206912095563955660648, 2439025645917022950863030312256,
        1120281198367658815775915264402063616) := by
  decide +kernel

/-- Check the exceptional parent cells beginning at 34451, including their right join. -/
private theorem negative_exception_34451 :
    refinedNegBudgetSums 34451 4 =
      refinedNegDecode
        (547895039206912095563955660648, 2439025645917022950863030312256,
          1120281198367658815775915264402063616) :=
  (refined_neg_budget_of_residue 34451 4 refined_negative_input_residue (by decide) (by decide)
        (by decide)).trans
    (congrArg refinedNegDecode check34451)

/-- Check the common sign of the contributing coefficients. -/
private theorem coeff34455 :
    refinedNegCoeffMask (34455 - 3) (951 + 4) = refinedNegSignMask false (951 + 4) := by
  decide +kernel

/-- Check the common sign of the contributing second differences. -/
private theorem delta34455 :
    refinedNegDeltaMask (34455 - 3) (951 + 1) = refinedNegSignMask true (951 + 1) := by
  decide +kernel

/-- Reduce the three packed integer totals for this interval. -/
private theorem value34455 :
    refinedNegRegularNums 34455 951 false true =
      (6295627311956037895327325159424, 0, 93171105872147204953866566849044892614656) := by
  decide +kernel

/-- Verify the ordinary negative parents starting at 34455 and their right endpoint. -/
private theorem negative_ordinary_34455 :
    refinedNegBudgetSums 34455 951 =
      refinedNegDecode
        (6295627311956037895327325159424, 0, 93171105872147204953866566849044892614656) :=
  (refined_neg_regular_checked (start := 34455) (count := 951) (s := false) (t := true) (by decide)
        (by decide) (by decide) (by decide +kernel) coeff34455 delta34455).trans
    (congrArg refinedNegDecode value34455)

-- A short block may contain a parent divided into 128 subcells.
set_option maxRecDepth 16384 in
/-- Reduce the local integer check including the right join. -/
private theorem check35406 :
    refinedNegIntBlock 35406 4
        (refinedLocalControls
          (refinedCoeffWindow refinedNegativeInput (refinedNegativeInput ^ 2) 35403 8) 35403) =
      (5489404793333789933400120255834, 0, 2457923836496295187752895585159878928) := by
  decide +kernel

/-- Check the exceptional parent cells beginning at 35406, including their right join. -/
private theorem negative_exception_35406 :
    refinedNegBudgetSums 35406 4 =
      refinedNegDecode
        (5489404793333789933400120255834, 0, 2457923836496295187752895585159878928) :=
  (refined_neg_budget_of_residue 35406 4 refined_negative_input_residue (by decide) (by decide)
        (by decide)).trans
    (congrArg refinedNegDecode check35406)

/-- Check the common sign of the contributing coefficients. -/
private theorem coeff35410 :
    refinedNegCoeffMask (35410 - 3) (2652 + 4) = refinedNegSignMask true (2652 + 4) := by
  decide +kernel

/-- Check the common sign of the contributing second differences. -/
private theorem delta35410 :
    refinedNegDeltaMask (35410 - 3) (2652 + 1) = refinedNegSignMask true (2652 + 1) := by
  decide +kernel

/-- Reduce the three packed integer totals for this interval. -/
private theorem value35410 :
    refinedNegRegularNums 35410 2652 true true =
      (17058211901113028029144413175808, 0, 5028315459866441124564584480592034720120832) := by
  decide +kernel

/-- Verify the ordinary negative parents starting at 35410 and their right endpoint. -/
private theorem negative_ordinary_35410 :
    refinedNegBudgetSums 35410 2652 =
      refinedNegDecode
        (17058211901113028029144413175808, 0, 5028315459866441124564584480592034720120832) :=
  (refined_neg_regular_checked (start := 35410) (count := 2652) (s := true) (t := true) (by decide)
        (by decide) (by decide) (by decide +kernel) coeff35410 delta35410).trans
    (congrArg refinedNegDecode value35410)

-- A short block may contain a parent divided into 128 subcells.
set_option maxRecDepth 16384 in
/-- Reduce the local integer check including the right join. -/
private theorem check38062 :
    refinedNegIntBlock 38062 1
        (refinedLocalControls
          (refinedCoeffWindow refinedNegativeInput (refinedNegativeInput ^ 2) 38059 5) 38059) =
      (6808484036500512893960192, 0, 5477513214387864084160823227843767959552) := by
  decide +kernel

/-- Check the exceptional parent cells beginning at 38062, including their right join. -/
private theorem negative_exception_38062 :
    refinedNegBudgetSums 38062 1 =
      refinedNegDecode (6808484036500512893960192, 0, 5477513214387864084160823227843767959552) :=
  (refined_neg_budget_of_residue 38062 1 refined_negative_input_residue (by decide) (by decide)
        (by decide)).trans
    (congrArg refinedNegDecode check38062)

/-- Check the common sign of the contributing coefficients. -/
private theorem coeff38063 :
    refinedNegCoeffMask (38063 - 3) (3050 + 4) = refinedNegSignMask true (3050 + 4) := by
  decide +kernel

/-- Check the common sign of the contributing second differences. -/
private theorem delta38063 :
    refinedNegDeltaMask (38063 - 3) (3050 + 1) = refinedNegSignMask false (3050 + 1) := by
  decide +kernel

/-- Reduce the three packed integer totals for this interval. -/
private theorem value38063 :
    refinedNegRegularNums 38063 3050 true false =
      (79225237913912553610280638382080, 0, 21037865138985764974794050512069503160942592) := by
  decide +kernel

/-- Verify the ordinary negative parents starting at 38063 and their right endpoint. -/
private theorem negative_ordinary_38063 :
    refinedNegBudgetSums 38063 3050 =
      refinedNegDecode
        (79225237913912553610280638382080, 0, 21037865138985764974794050512069503160942592) :=
  (refined_neg_regular_checked (start := 38063) (count := 3050) (s := true) (t := false) (by decide)
        (by decide) (by decide) (by decide +kernel) coeff38063 delta38063).trans
    (congrArg refinedNegDecode value38063)

-- A short block may contain a parent divided into 128 subcells.
set_option maxRecDepth 16384 in
/-- Reduce the local integer check including the right join. -/
private theorem check41113 :
    refinedNegIntBlock 41113 4
        (refinedLocalControls
          (refinedCoeffWindow refinedNegativeInput (refinedNegativeInput ^ 2) 41110 8) 41110) =
      (52312637314170945612245014252544, 191578888947072009323232830554112,
        71826375968643109419341407314377703424) := by
  decide +kernel

/-- Check the exceptional parent cells beginning at 41113, including their right join. -/
private theorem negative_exception_41113 :
    refinedNegBudgetSums 41113 4 =
      refinedNegDecode
        (52312637314170945612245014252544, 191578888947072009323232830554112,
          71826375968643109419341407314377703424) :=
  (refined_neg_budget_of_residue 41113 4 refined_negative_input_residue (by decide) (by decide)
        (by decide)).trans
    (congrArg refinedNegDecode check41113)

/-- Check the common sign of the contributing coefficients. -/
private theorem coeff41117 :
    refinedNegCoeffMask (41117 - 3) (1012 + 4) = refinedNegSignMask false (1012 + 4) := by
  decide +kernel

/-- Check the common sign of the contributing second differences. -/
private theorem delta41117 :
    refinedNegDeltaMask (41117 - 3) (1012 + 1) = refinedNegSignMask false (1012 + 1) := by
  decide +kernel

/-- Reduce the three packed integer totals for this interval. -/
private theorem value41117 :
    refinedNegRegularNums 41117 1012 false false =
      (72608700790444422318448389390336, 0, 21829308204192890924790116122118068421787648) := by
  decide +kernel

/-- Verify the ordinary negative parents starting at 41117 and their right endpoint. -/
private theorem negative_ordinary_41117 :
    refinedNegBudgetSums 41117 1012 =
      refinedNegDecode
        (72608700790444422318448389390336, 0, 21829308204192890924790116122118068421787648) :=
  (refined_neg_regular_checked (start := 41117) (count := 1012) (s := false) (t := false)
        (by decide) (by decide) (by decide) (by decide +kernel) coeff41117 delta41117).trans
    (congrArg refinedNegDecode value41117)

-- A short block may contain a parent divided into 128 subcells.
set_option maxRecDepth 16384 in
/-- Reduce the local integer check including the right join. -/
private theorem check42129 :
    refinedNegIntBlock 42129 1
        (refinedLocalControls
          (refinedCoeffWindow refinedNegativeInput (refinedNegativeInput ^ 2) 42126 5) 42126) =
      (98485717663949815581573120, 0, 45624372735827877725964807284867960143872) := by
  decide +kernel

/-- Check the exceptional parent cells beginning at 42129, including their right join. -/
private theorem negative_exception_42129 :
    refinedNegBudgetSums 42129 1 =
      refinedNegDecode (98485717663949815581573120, 0, 45624372735827877725964807284867960143872) :=
  (refined_neg_budget_of_residue 42129 1 refined_negative_input_residue (by decide) (by decide)
        (by decide)).trans
    (congrArg refinedNegDecode check42129)

/-- Check the common sign of the contributing coefficients. -/
private theorem coeff42130 :
    refinedNegCoeffMask (42130 - 3) (2563 + 4) = refinedNegSignMask false (2563 + 4) := by
  decide +kernel

/-- Check the common sign of the contributing second differences. -/
private theorem delta42130 :
    refinedNegDeltaMask (42130 - 3) (2563 + 1) = refinedNegSignMask true (2563 + 1) := by
  decide +kernel

/-- Reduce the three packed integer totals for this interval. -/
private theorem value42130 :
    refinedNegRegularNums 42130 2563 false true =
      (1163236169854458596820453431476224, 0, 178925570966373840636112226070513801190440960) := by
  decide +kernel

/-- Verify the ordinary negative parents starting at 42130 and their right endpoint. -/
private theorem negative_ordinary_42130 :
    refinedNegBudgetSums 42130 2563 =
      refinedNegDecode
        (1163236169854458596820453431476224, 0, 178925570966373840636112226070513801190440960) :=
  (refined_neg_regular_checked (start := 42130) (count := 2563) (s := false) (t := true) (by decide)
        (by decide) (by decide) (by decide +kernel) coeff42130 delta42130).trans
    (congrArg refinedNegDecode value42130)

-- A short block may contain a parent divided into 128 subcells.
set_option maxRecDepth 16384 in
/-- Reduce the local integer check including the right join. -/
private theorem check44693 :
    refinedNegIntBlock 44693 4
        (refinedLocalControls
          (refinedCoeffWindow refinedNegativeInput (refinedNegativeInput ^ 2) 44690 8) 44690) =
      (940971862749240354661431790276896, 276959239537327169996730757478208,
        732022644330169438315016532573979213248) := by
  decide +kernel

/-- Check the exceptional parent cells beginning at 44693, including their right join. -/
private theorem negative_exception_44693 :
    refinedNegBudgetSums 44693 4 =
      refinedNegDecode
        (940971862749240354661431790276896, 276959239537327169996730757478208,
          732022644330169438315016532573979213248) :=
  (refined_neg_budget_of_residue 44693 4 refined_negative_input_residue (by decide) (by decide)
        (by decide)).trans
    (congrArg refinedNegDecode check44693)

/-- Check the common sign of the contributing coefficients. -/
private theorem coeff44697 :
    refinedNegCoeffMask (44697 - 3) (4096 + 4) = refinedNegSignMask true (4096 + 4) := by
  decide +kernel

/-- Check the common sign of the contributing second differences. -/
private theorem delta44697 :
    refinedNegDeltaMask (44697 - 3) (4096 + 1) = refinedNegSignMask true (4096 + 1) := by
  decide +kernel

/-- Reduce the three packed integer totals for this interval. -/
private theorem value44697 :
    refinedNegRegularNums 44697 4096 true true =
      (3481748023374574523127268984471552, 0, 1866243815668166897225567073752577789870997504) := by
  decide +kernel

/-- Verify the ordinary negative parents starting at 44697 and their right endpoint. -/
private theorem negative_ordinary_44697 :
    refinedNegBudgetSums 44697 4096 =
      refinedNegDecode
        (3481748023374574523127268984471552, 0, 1866243815668166897225567073752577789870997504) :=
  (refined_neg_regular_checked (start := 44697) (count := 4096) (s := true) (t := true) (by decide)
        (by decide) (by decide) (by decide +kernel) coeff44697 delta44697).trans
    (congrArg refinedNegDecode value44697)

/-- Check the common sign of the contributing coefficients. -/
private theorem coeff48793 :
    refinedNegCoeffMask (48793 - 3) (4096 + 4) = refinedNegSignMask true (4096 + 4) := by
  decide +kernel

/-- Check the common sign of the contributing second differences. -/
private theorem delta48793 :
    refinedNegDeltaMask (48793 - 3) (4096 + 1) = refinedNegSignMask true (4096 + 1) := by
  decide +kernel

/-- Reduce the three packed integer totals for this interval. -/
private theorem value48793 :
    refinedNegRegularNums 48793 4096 true true =
      (6805157003756081300137703243005952, 0, 15287876437947408058261082339476771693974781952) := by
  decide +kernel

/-- Verify the ordinary negative parents starting at 48793 and their right endpoint. -/
private theorem negative_ordinary_48793 :
    refinedNegBudgetSums 48793 4096 =
      refinedNegDecode
        (6805157003756081300137703243005952, 0, 15287876437947408058261082339476771693974781952) :=
  (refined_neg_regular_checked (start := 48793) (count := 4096) (s := true) (t := true) (by decide)
        (by decide) (by decide) (by decide +kernel) coeff48793 delta48793).trans
    (congrArg refinedNegDecode value48793)

/-- Check the common sign of the contributing coefficients. -/
private theorem coeff52889 :
    refinedNegCoeffMask (52889 - 3) (4096 + 4) = refinedNegSignMask true (4096 + 4) := by
  decide +kernel

/-- Check the common sign of the contributing second differences. -/
private theorem delta52889 :
    refinedNegDeltaMask (52889 - 3) (4096 + 1) = refinedNegSignMask true (4096 + 1) := by
  decide +kernel

/-- Reduce the three packed integer totals for this interval. -/
private theorem value52889 :
    refinedNegRegularNums 52889 4096 true true =
      (8191737798497483214619479167336448, 0, 50610696355053375444630573653459900293661589504) := by
  decide +kernel

/-- Verify the ordinary negative parents starting at 52889 and their right endpoint. -/
private theorem negative_ordinary_52889 :
    refinedNegBudgetSums 52889 4096 =
      refinedNegDecode
        (8191737798497483214619479167336448, 0, 50610696355053375444630573653459900293661589504) :=
  (refined_neg_regular_checked (start := 52889) (count := 4096) (s := true) (t := true) (by decide)
        (by decide) (by decide) (by decide +kernel) coeff52889 delta52889).trans
    (congrArg refinedNegDecode value52889)

/-- Check the common sign of the contributing coefficients. -/
private theorem coeff56985 :
    refinedNegCoeffMask (56985 - 3) (4096 + 4) = refinedNegSignMask true (4096 + 4) := by
  decide +kernel

/-- Check the common sign of the contributing second differences. -/
private theorem delta56985 :
    refinedNegDeltaMask (56985 - 3) (4096 + 1) = refinedNegSignMask true (4096 + 1) := by
  decide +kernel

/-- Reduce the three packed integer totals for this interval. -/
private theorem value56985 :
    refinedNegRegularNums 56985 4096 true true =
      (7187714020248737902018285288357888, 0,
        112290432888155079747890571840165966783365251072) := by
  decide +kernel

/-- Verify the ordinary negative parents starting at 56985 and their right endpoint. -/
private theorem negative_ordinary_56985 :
    refinedNegBudgetSums 56985 4096 =
      refinedNegDecode
        (7187714020248737902018285288357888, 0, 112290432888155079747890571840165966783365251072) :=
  (refined_neg_regular_checked (start := 56985) (count := 4096) (s := true) (t := true) (by decide)
        (by decide) (by decide) (by decide +kernel) coeff56985 delta56985).trans
    (congrArg refinedNegDecode value56985)

/-- Check the common sign of the contributing coefficients. -/
private theorem coeff61081 :
    refinedNegCoeffMask (61081 - 3) (4096 + 4) = refinedNegSignMask true (4096 + 4) := by
  decide +kernel

/-- Check the common sign of the contributing second differences. -/
private theorem delta61081 :
    refinedNegDeltaMask (61081 - 3) (4096 + 1) = refinedNegSignMask true (4096 + 1) := by
  decide +kernel

/-- Reduce the three packed integer totals for this interval. -/
private theorem value61081 :
    refinedNegRegularNums 61081 4096 true true =
      (3697236381177461937427055433072640, 0,
        196991643709121324103417781328976134599912456192) := by
  decide +kernel

/-- Verify the ordinary negative parents starting at 61081 and their right endpoint. -/
private theorem negative_ordinary_61081 :
    refinedNegBudgetSums 61081 4096 =
      refinedNegDecode
        (3697236381177461937427055433072640, 0, 196991643709121324103417781328976134599912456192) :=
  (refined_neg_regular_checked (start := 61081) (count := 4096) (s := true) (t := true) (by decide)
        (by decide) (by decide) (by decide +kernel) coeff61081 delta61081).trans
    (congrArg refinedNegDecode value61081)

/-- Check the common sign of the contributing coefficients. -/
private theorem coeff65177 :
    refinedNegCoeffMask (65177 - 3) (866 + 4) = refinedNegSignMask true (866 + 4) := by
  decide +kernel

/-- Check the common sign of the contributing second differences. -/
private theorem delta65177 :
    refinedNegDeltaMask (65177 - 3) (866 + 1) = refinedNegSignMask true (866 + 1) := by
  decide +kernel

/-- Reduce the three packed integer totals for this interval. -/
private theorem value65177 :
    refinedNegRegularNums 65177 866 true true =
      (126565041065432134914109598351360, 0, 53894288988262734768804902823424361339776139264) := by
  decide +kernel

/-- Verify the ordinary negative parents starting at 65177 and their right endpoint. -/
private theorem negative_ordinary_65177 :
    refinedNegBudgetSums 65177 866 =
      refinedNegDecode
        (126565041065432134914109598351360, 0, 53894288988262734768804902823424361339776139264) :=
  (refined_neg_regular_checked (start := 65177) (count := 866) (s := true) (t := true) (by decide)
        (by decide) (by decide) (by decide +kernel) coeff65177 delta65177).trans
    (congrArg refinedNegDecode value65177)

-- A short block may contain a parent divided into 128 subcells.
set_option maxRecDepth 16384 in
/-- Reduce the local integer check including the right join. -/
private theorem check66043 :
    refinedNegIntBlock 66043 1
        (refinedLocalControls
          (refinedCoeffWindow refinedNegativeInput (refinedNegativeInput ^ 2) 66040 5) 66040) =
      (169385757931541985741176832, 0, 64771137560965471749821508237843518384504832) := by
  decide +kernel

/-- Check the exceptional parent cells beginning at 66043, including their right join. -/
private theorem negative_exception_66043 :
    refinedNegBudgetSums 66043 1 =
      refinedNegDecode
        (169385757931541985741176832, 0, 64771137560965471749821508237843518384504832) :=
  (refined_neg_budget_of_residue 66043 1 refined_negative_input_residue (by decide) (by decide)
        (by decide)).trans
    (congrArg refinedNegDecode check66043)

/-- Check the common sign of the contributing coefficients. -/
private theorem coeff66044 :
    refinedNegCoeffMask (66044 - 3) (515 + 4) = refinedNegSignMask true (515 + 4) := by
  decide +kernel

/-- Check the common sign of the contributing second differences. -/
private theorem delta66044 :
    refinedNegDeltaMask (66044 - 3) (515 + 1) = refinedNegSignMask false (515 + 1) := by
  decide +kernel

/-- Reduce the three packed integer totals for this interval. -/
private theorem value66044 :
    refinedNegRegularNums 66044 515 true false =
      (45051516412458954465261414957056, 0, 34135262865227717420922462245352286025722888192) := by
  decide +kernel

/-- Verify the ordinary negative parents starting at 66044 and their right endpoint. -/
private theorem negative_ordinary_66044 :
    refinedNegBudgetSums 66044 515 =
      refinedNegDecode
        (45051516412458954465261414957056, 0, 34135262865227717420922462245352286025722888192) :=
  (refined_neg_regular_checked (start := 66044) (count := 515) (s := true) (t := false) (by decide)
        (by decide) (by decide) (by decide +kernel) coeff66044 delta66044).trans
    (congrArg refinedNegDecode value66044)

/-- The exact curvature, jump, and mass numerators of parents `[27947, 66559)`. -/
public theorem refined_negative_block_27947 :
    refinedNegBudgetSums 27947 38612 =
      refinedNegDecode
        (31875432317643317289374991816390378, 471006318301204848505465901378240,
          465368467291185397144108371926826505713593610720) :=
  (refined_neg_budget_join (start := 27947) (m := 7463) (n := 31149)
        (refined_neg_budget_join (start := 27947) (m := 2737) (n := 4726)
          (refined_neg_budget_join (start := 27947) (m := 1680) (n := 1057)
            (refined_neg_budget_join (start := 27947) (m := 1) (n := 1679) negative_exception_27947
              (refined_neg_budget_join (start := 27948) (m := 1675) (n := 4) negative_ordinary_27948
                negative_exception_29623))
            (refined_neg_budget_join (start := 29627) (m := 26) (n := 1031)
              (refined_neg_budget_join (start := 29627) (m := 25) (n := 1) negative_ordinary_29627
                negative_exception_29652)
              (refined_neg_budget_join (start := 29653) (m := 1027) (n := 4) negative_ordinary_29653
                negative_exception_30680)))
          (refined_neg_budget_join (start := 30684) (m := 3592) (n := 1134)
            (refined_neg_budget_join (start := 30684) (m := 1391) (n := 2201)
              (refined_neg_budget_join (start := 30684) (m := 1390) (n := 1) negative_ordinary_30684
                negative_exception_32074)
              (refined_neg_budget_join (start := 32075) (m := 2200) (n := 1) negative_ordinary_32075
                negative_exception_34275))
            (refined_neg_budget_join (start := 34276) (m := 179) (n := 955)
              (refined_neg_budget_join (start := 34276) (m := 175) (n := 4) negative_ordinary_34276
                negative_exception_34451)
              (refined_neg_budget_join (start := 34455) (m := 951) (n := 4) negative_ordinary_34455
                negative_exception_35406))))
        (refined_neg_budget_join (start := 35410) (m := 9287) (n := 21862)
          (refined_neg_budget_join (start := 35410) (m := 5707) (n := 3580)
            (refined_neg_budget_join (start := 35410) (m := 2653) (n := 3054)
              (refined_neg_budget_join (start := 35410) (m := 2652) (n := 1) negative_ordinary_35410
                negative_exception_38062)
              (refined_neg_budget_join (start := 38063) (m := 3050) (n := 4) negative_ordinary_38063
                negative_exception_41113))
            (refined_neg_budget_join (start := 41117) (m := 1013) (n := 2567)
              (refined_neg_budget_join (start := 41117) (m := 1012) (n := 1) negative_ordinary_41117
                negative_exception_42129)
              (refined_neg_budget_join (start := 42130) (m := 2563) (n := 4) negative_ordinary_42130
                negative_exception_44693)))
          (refined_neg_budget_join (start := 44697) (m := 16384) (n := 5478)
            (refined_neg_budget_join (start := 44697) (m := 8192) (n := 8192)
              (refined_neg_budget_join (start := 44697) (m := 4096) (n := 4096)
                negative_ordinary_44697 negative_ordinary_48793)
              (refined_neg_budget_join (start := 52889) (m := 4096) (n := 4096)
                negative_ordinary_52889 negative_ordinary_56985))
            (refined_neg_budget_join (start := 61081) (m := 4962) (n := 516)
              (refined_neg_budget_join (start := 61081) (m := 4096) (n := 866)
                negative_ordinary_61081 negative_ordinary_65177)
              (refined_neg_budget_join (start := 66043) (m := 1) (n := 515) negative_exception_66043
                negative_ordinary_66044))))).trans
    (congrArg refinedNegDecode (by decide +kernel))

end PseudoPrime.PrimeTestBounds.MillerRabin
