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

/-- Check the common sign of the contributing coefficients. -/
private theorem coeff16532 :
    refinedNegCoeffMask (16532 - 3) (961 + 4) = refinedNegSignMask true (961 + 4) := by
  decide +kernel

/-- Check the common sign of the contributing second differences. -/
private theorem delta16532 :
    refinedNegDeltaMask (16532 - 3) (961 + 1) = refinedNegSignMask true (961 + 1) := by
  decide +kernel

/-- Reduce the three packed integer totals for this interval. -/
private theorem value16532 :
    refinedNegRegularNums 16532 961 true true =
      (87609455274631843533979648, 0, 3761849575536112891730611824851156992) := by
  decide +kernel

/-- Verify the ordinary negative parents starting at 16532 and their right endpoint. -/
private theorem negative_ordinary_16532 :
    refinedNegBudgetSums 16532 961 =
      refinedNegDecode (87609455274631843533979648, 0, 3761849575536112891730611824851156992) :=
  (refined_neg_regular_checked (start := 16532) (count := 961) (s := true) (t := true) (by decide)
        (by decide) (by decide) (by decide +kernel) coeff16532 delta16532).trans
    (congrArg refinedNegDecode value16532)

-- A short block may contain a parent divided into 128 subcells.
set_option maxRecDepth 16384 in
/-- Reduce the local integer check including the right join. -/
private theorem check17493 :
    refinedNegIntBlock 17493 1
        (refinedLocalControls
          (refinedCoeffWindow refinedNegativeInput (refinedNegativeInput ^ 2) 17490 5) 17490) =
      (188508540996606885888, 0, 10893883147257787205852981763244032) := by
  decide +kernel

/-- Check the exceptional parent cells beginning at 17493, including their right join. -/
private theorem negative_exception_17493 :
    refinedNegBudgetSums 17493 1 =
      refinedNegDecode (188508540996606885888, 0, 10893883147257787205852981763244032) :=
  (refined_neg_budget_of_residue 17493 1 refined_negative_input_residue (by decide) (by decide)
        (by decide)).trans
    (congrArg refinedNegDecode check17493)

/-- Check the common sign of the contributing coefficients. -/
private theorem coeff17494 :
    refinedNegCoeffMask (17494 - 3) (1484 + 4) = refinedNegSignMask true (1484 + 4) := by
  decide +kernel

/-- Check the common sign of the contributing second differences. -/
private theorem delta17494 :
    refinedNegDeltaMask (17494 - 3) (1484 + 1) = refinedNegSignMask false (1484 + 1) := by
  decide +kernel

/-- Reduce the three packed integer totals for this interval. -/
private theorem value17494 :
    refinedNegRegularNums 17494 1484 true false =
      (202308943958395428617093120, 0, 24447822794355591138550940760430084096) := by
  decide +kernel

/-- Verify the ordinary negative parents starting at 17494 and their right endpoint. -/
private theorem negative_ordinary_17494 :
    refinedNegBudgetSums 17494 1484 =
      refinedNegDecode (202308943958395428617093120, 0, 24447822794355591138550940760430084096) :=
  (refined_neg_regular_checked (start := 17494) (count := 1484) (s := true) (t := false) (by decide)
        (by decide) (by decide) (by decide +kernel) coeff17494 delta17494).trans
    (congrArg refinedNegDecode value17494)

-- A short block may contain a parent divided into 128 subcells.
set_option maxRecDepth 16384 in
/-- Reduce the local integer check including the right join. -/
private theorem check18978 :
    refinedNegIntBlock 18978 1
        (refinedLocalControls
          (refinedCoeffWindow refinedNegativeInput (refinedNegativeInput ^ 2) 18975 5) 18975) =
      (244563405259055464448, 0, 10006247398884113544431441016782848) := by
  decide +kernel

/-- Check the exceptional parent cells beginning at 18978, including their right join. -/
private theorem negative_exception_18978 :
    refinedNegBudgetSums 18978 1 =
      refinedNegDecode (244563405259055464448, 0, 10006247398884113544431441016782848) :=
  (refined_neg_budget_of_residue 18978 1 refined_negative_input_residue (by decide) (by decide)
        (by decide)).trans
    (congrArg refinedNegDecode check18978)

/-- Check the common sign of the contributing coefficients. -/
private theorem coeff18979 :
    refinedNegCoeffMask (18979 - 3) (662 + 4) = refinedNegSignMask true (662 + 4) := by
  decide +kernel

/-- Check the common sign of the contributing second differences. -/
private theorem delta18979 :
    refinedNegDeltaMask (18979 - 3) (662 + 1) = refinedNegSignMask true (662 + 1) := by
  decide +kernel

/-- Reduce the three packed integer totals for this interval. -/
private theorem value18979 :
    refinedNegRegularNums 18979 662 true true =
      (81872562584962324703920128, 0, 2692588337189079087955447448151785472) := by
  decide +kernel

/-- Verify the ordinary negative parents starting at 18979 and their right endpoint. -/
private theorem negative_ordinary_18979 :
    refinedNegBudgetSums 18979 662 =
      refinedNegDecode (81872562584962324703920128, 0, 2692588337189079087955447448151785472) :=
  (refined_neg_regular_checked (start := 18979) (count := 662) (s := true) (t := true) (by decide)
        (by decide) (by decide) (by decide +kernel) coeff18979 delta18979).trans
    (congrArg refinedNegDecode value18979)

-- A short block may contain a parent divided into 128 subcells.
set_option maxRecDepth 16384 in
/-- Reduce the local integer check including the right join. -/
private theorem check19641 :
    refinedNegIntBlock 19641 4
        (refinedLocalControls
          (refinedCoeffWindow refinedNegativeInput (refinedNegativeInput ^ 2) 19638 8) 19638) =
      (7328155036039913483932040, 93659258311161835819968064,
        37332804465569688615664331085056) := by
  decide +kernel

/-- Check the exceptional parent cells beginning at 19641, including their right join. -/
private theorem negative_exception_19641 :
    refinedNegBudgetSums 19641 4 =
      refinedNegDecode
        (7328155036039913483932040, 93659258311161835819968064, 37332804465569688615664331085056) :=
  (refined_neg_budget_of_residue 19641 4 refined_negative_input_residue (by decide) (by decide)
        (by decide)).trans
    (congrArg refinedNegDecode check19641)

/-- Check the common sign of the contributing coefficients. -/
private theorem coeff19645 :
    refinedNegCoeffMask (19645 - 3) (298 + 4) = refinedNegSignMask false (298 + 4) := by
  decide +kernel

/-- Check the common sign of the contributing second differences. -/
private theorem delta19645 :
    refinedNegDeltaMask (19645 - 3) (298 + 1) = refinedNegSignMask true (298 + 1) := by
  decide +kernel

/-- Reduce the three packed integer totals for this interval. -/
private theorem value19645 :
    refinedNegRegularNums 19645 298 false true =
      (136197429315029853896687616, 0, 208284944747924019890702093824032768) := by
  decide +kernel

/-- Verify the ordinary negative parents starting at 19645 and their right endpoint. -/
private theorem negative_ordinary_19645 :
    refinedNegBudgetSums 19645 298 =
      refinedNegDecode (136197429315029853896687616, 0, 208284944747924019890702093824032768) :=
  (refined_neg_regular_checked (start := 19645) (count := 298) (s := false) (t := true) (by decide)
        (by decide) (by decide) (by decide +kernel) coeff19645 delta19645).trans
    (congrArg refinedNegDecode value19645)

-- A short block may contain a parent divided into 128 subcells.
set_option maxRecDepth 16384 in
/-- Reduce the local integer check including the right join. -/
private theorem check19943 :
    refinedNegIntBlock 19943 4
        (refinedLocalControls
          (refinedCoeffWindow refinedNegativeInput (refinedNegativeInput ^ 2) 19940 8) 19940) =
      (34983829594749417796432864, 50235369722111280057083584,
        35701726682084440623277854640192) := by
  decide +kernel

/-- Check the exceptional parent cells beginning at 19943, including their right join. -/
private theorem negative_exception_19943 :
    refinedNegBudgetSums 19943 4 =
      refinedNegDecode
        (34983829594749417796432864, 50235369722111280057083584,
          35701726682084440623277854640192) :=
  (refined_neg_budget_of_residue 19943 4 refined_negative_input_residue (by decide) (by decide)
        (by decide)).trans
    (congrArg refinedNegDecode check19943)

/-- Check the common sign of the contributing coefficients. -/
private theorem coeff19947 :
    refinedNegCoeffMask (19947 - 3) (253 + 4) = refinedNegSignMask true (253 + 4) := by
  decide +kernel

/-- Check the common sign of the contributing second differences. -/
private theorem delta19947 :
    refinedNegDeltaMask (19947 - 3) (253 + 1) = refinedNegSignMask true (253 + 1) := by
  decide +kernel

/-- Reduce the three packed integer totals for this interval. -/
private theorem value19947 :
    refinedNegRegularNums 19947 253 true true =
      (13711868211930323655360512, 0, 178763864363003910443746605173571584) := by
  decide +kernel

/-- Verify the ordinary negative parents starting at 19947 and their right endpoint. -/
private theorem negative_ordinary_19947 :
    refinedNegBudgetSums 19947 253 =
      refinedNegDecode (13711868211930323655360512, 0, 178763864363003910443746605173571584) :=
  (refined_neg_regular_checked (start := 19947) (count := 253) (s := true) (t := true) (by decide)
        (by decide) (by decide) (by decide +kernel) coeff19947 delta19947).trans
    (congrArg refinedNegDecode value19947)

-- A short block may contain a parent divided into 128 subcells.
set_option maxRecDepth 16384 in
/-- Reduce the local integer check including the right join. -/
private theorem check20200 :
    refinedNegIntBlock 20200 1
        (refinedLocalControls
          (refinedCoeffWindow refinedNegativeInput (refinedNegativeInput ^ 2) 20197 5) 20197) =
      (208861450958008565760, 0, 1522894969569382834914484159512576) := by
  decide +kernel

/-- Check the exceptional parent cells beginning at 20200, including their right join. -/
private theorem negative_exception_20200 :
    refinedNegBudgetSums 20200 1 =
      refinedNegDecode (208861450958008565760, 0, 1522894969569382834914484159512576) :=
  (refined_neg_budget_of_residue 20200 1 refined_negative_input_residue (by decide) (by decide)
        (by decide)).trans
    (congrArg refinedNegDecode check20200)

/-- Check the common sign of the contributing coefficients. -/
private theorem coeff20201 :
    refinedNegCoeffMask (20201 - 3) (933 + 4) = refinedNegSignMask true (933 + 4) := by
  decide +kernel

/-- Check the common sign of the contributing second differences. -/
private theorem delta20201 :
    refinedNegDeltaMask (20201 - 3) (933 + 1) = refinedNegSignMask false (933 + 1) := by
  decide +kernel

/-- Reduce the three packed integer totals for this interval. -/
private theorem value20201 :
    refinedNegRegularNums 20201 933 true false =
      (77723316697119130305806336, 0, 2504551388898192523606296144149217280) := by
  decide +kernel

/-- Verify the ordinary negative parents starting at 20201 and their right endpoint. -/
private theorem negative_ordinary_20201 :
    refinedNegBudgetSums 20201 933 =
      refinedNegDecode (77723316697119130305806336, 0, 2504551388898192523606296144149217280) :=
  (refined_neg_regular_checked (start := 20201) (count := 933) (s := true) (t := false) (by decide)
        (by decide) (by decide) (by decide +kernel) coeff20201 delta20201).trans
    (congrArg refinedNegDecode value20201)

-- A short block may contain a parent divided into 128 subcells.
set_option maxRecDepth 16384 in
/-- Reduce the local integer check including the right join. -/
private theorem check21134 :
    refinedNegIntBlock 21134 1
        (refinedLocalControls
          (refinedCoeffWindow refinedNegativeInput (refinedNegativeInput ^ 2) 21131 5) 21131) =
      (244941273089436319744, 0, 962866405284483296465027019571200) := by
  decide +kernel

/-- Check the exceptional parent cells beginning at 21134, including their right join. -/
private theorem negative_exception_21134 :
    refinedNegBudgetSums 21134 1 =
      refinedNegDecode (244941273089436319744, 0, 962866405284483296465027019571200) :=
  (refined_neg_budget_of_residue 21134 1 refined_negative_input_residue (by decide) (by decide)
        (by decide)).trans
    (congrArg refinedNegDecode check21134)

/-- Check the common sign of the contributing coefficients. -/
private theorem coeff21135 :
    refinedNegCoeffMask (21135 - 3) (115 + 4) = refinedNegSignMask true (115 + 4) := by
  decide +kernel

/-- Check the common sign of the contributing second differences. -/
private theorem delta21135 :
    refinedNegDeltaMask (21135 - 3) (115 + 1) = refinedNegSignMask true (115 + 1) := by
  decide +kernel

/-- Reduce the three packed integer totals for this interval. -/
private theorem value21135 :
    refinedNegRegularNums 21135 115 true true =
      (3394386756985866343251968, 0, 55418111831943415483127851982520320) := by
  decide +kernel

/-- Verify the ordinary negative parents starting at 21135 and their right endpoint. -/
private theorem negative_ordinary_21135 :
    refinedNegBudgetSums 21135 115 =
      refinedNegDecode (3394386756985866343251968, 0, 55418111831943415483127851982520320) :=
  (refined_neg_regular_checked (start := 21135) (count := 115) (s := true) (t := true) (by decide)
        (by decide) (by decide) (by decide +kernel) coeff21135 delta21135).trans
    (congrArg refinedNegDecode value21135)

-- A short block may contain a parent divided into 128 subcells.
set_option maxRecDepth 16384 in
/-- Reduce the local integer check including the right join. -/
private theorem check21250 :
    refinedNegIntBlock 21250 4
        (refinedLocalControls
          (refinedCoeffWindow refinedNegativeInput (refinedNegativeInput ^ 2) 21247 8) 21247) =
      (146446249628370903085366352, 10790217625919823625495296,
        53466880866153690882691281422336) := by
  decide +kernel

/-- Check the exceptional parent cells beginning at 21250, including their right join. -/
private theorem negative_exception_21250 :
    refinedNegBudgetSums 21250 4 =
      refinedNegDecode
        (146446249628370903085366352, 10790217625919823625495296,
          53466880866153690882691281422336) :=
  (refined_neg_budget_of_residue 21250 4 refined_negative_input_residue (by decide) (by decide)
        (by decide)).trans
    (congrArg refinedNegDecode check21250)

/-- Check the common sign of the contributing coefficients. -/
private theorem coeff21254 :
    refinedNegCoeffMask (21254 - 3) (512 + 4) = refinedNegSignMask false (512 + 4) := by
  decide +kernel

/-- Check the common sign of the contributing second differences. -/
private theorem delta21254 :
    refinedNegDeltaMask (21254 - 3) (512 + 1) = refinedNegSignMask true (512 + 1) := by
  decide +kernel

/-- Reduce the three packed integer totals for this interval. -/
private theorem value21254 :
    refinedNegRegularNums 21254 512 false true =
      (294244747960890886499598336, 0, 1316673207655542424393096376648466432) := by
  decide +kernel

/-- Verify the ordinary negative parents starting at 21254 and their right endpoint. -/
private theorem negative_ordinary_21254 :
    refinedNegBudgetSums 21254 512 =
      refinedNegDecode (294244747960890886499598336, 0, 1316673207655542424393096376648466432) :=
  (refined_neg_regular_checked (start := 21254) (count := 512) (s := false) (t := true) (by decide)
        (by decide) (by decide) (by decide +kernel) coeff21254 delta21254).trans
    (congrArg refinedNegDecode value21254)

-- A short block may contain a parent divided into 128 subcells.
set_option maxRecDepth 16384 in
/-- Reduce the local integer check including the right join. -/
private theorem check21766 :
    refinedNegIntBlock 21766 4
        (refinedLocalControls
          (refinedCoeffWindow refinedNegativeInput (refinedNegativeInput ^ 2) 21763 8) 21763) =
      (165374834796949066583593888, 75369900664780604950414336,
        99662074564606423002107231617024) := by
  decide +kernel

/-- Check the exceptional parent cells beginning at 21766, including their right join. -/
private theorem negative_exception_21766 :
    refinedNegBudgetSums 21766 4 =
      refinedNegDecode
        (165374834796949066583593888, 75369900664780604950414336,
          99662074564606423002107231617024) :=
  (refined_neg_budget_of_residue 21766 4 refined_negative_input_residue (by decide) (by decide)
        (by decide)).trans
    (congrArg refinedNegDecode check21766)

/-- Check the common sign of the contributing coefficients. -/
private theorem coeff21770 :
    refinedNegCoeffMask (21770 - 3) (588 + 4) = refinedNegSignMask true (588 + 4) := by
  decide +kernel

/-- Check the common sign of the contributing second differences. -/
private theorem delta21770 :
    refinedNegDeltaMask (21770 - 3) (588 + 1) = refinedNegSignMask true (588 + 1) := by
  decide +kernel

/-- Reduce the three packed integer totals for this interval. -/
private theorem value21770 :
    refinedNegRegularNums 21770 588 true true =
      (118404326042967994898612224, 0, 3847163803432894606067438048656752640) := by
  decide +kernel

/-- Verify the ordinary negative parents starting at 21770 and their right endpoint. -/
private theorem negative_ordinary_21770 :
    refinedNegBudgetSums 21770 588 =
      refinedNegDecode (118404326042967994898612224, 0, 3847163803432894606067438048656752640) :=
  (refined_neg_regular_checked (start := 21770) (count := 588) (s := true) (t := true) (by decide)
        (by decide) (by decide) (by decide +kernel) coeff21770 delta21770).trans
    (congrArg refinedNegDecode value21770)

-- A short block may contain a parent divided into 128 subcells.
set_option maxRecDepth 16384 in
/-- Reduce the local integer check including the right join. -/
private theorem check22358 :
    refinedNegIntBlock 22358 1
        (refinedLocalControls
          (refinedCoeffWindow refinedNegativeInput (refinedNegativeInput ^ 2) 22355 5) 22355) =
      (509329202203974336512, 0, 15495534819720394325832628451672064) := by
  decide +kernel

/-- Check the exceptional parent cells beginning at 22358, including their right join. -/
private theorem negative_exception_22358 :
    refinedNegBudgetSums 22358 1 =
      refinedNegDecode (509329202203974336512, 0, 15495534819720394325832628451672064) :=
  (refined_neg_budget_of_residue 22358 1 refined_negative_input_residue (by decide) (by decide)
        (by decide)).trans
    (congrArg refinedNegDecode check22358)

/-- Check the common sign of the contributing coefficients. -/
private theorem coeff22359 :
    refinedNegCoeffMask (22359 - 3) (1250 + 4) = refinedNegSignMask true (1250 + 4) := by
  decide +kernel

/-- Check the common sign of the contributing second differences. -/
private theorem delta22359 :
    refinedNegDeltaMask (22359 - 3) (1250 + 1) = refinedNegSignMask false (1250 + 1) := by
  decide +kernel

/-- Reduce the three packed integer totals for this interval. -/
private theorem value22359 :
    refinedNegRegularNums 22359 1250 true false =
      (485742787787288255479808000, 0, 27215520208425073772073898556369403904) := by
  decide +kernel

/-- Verify the ordinary negative parents starting at 22359 and their right endpoint. -/
private theorem negative_ordinary_22359 :
    refinedNegBudgetSums 22359 1250 =
      refinedNegDecode (485742787787288255479808000, 0, 27215520208425073772073898556369403904) :=
  (refined_neg_regular_checked (start := 22359) (count := 1250) (s := true) (t := false) (by decide)
        (by decide) (by decide) (by decide +kernel) coeff22359 delta22359).trans
    (congrArg refinedNegDecode value22359)

-- A short block may contain a parent divided into 128 subcells.
set_option maxRecDepth 16384 in
/-- Reduce the local integer check including the right join. -/
private theorem check23609 :
    refinedNegIntBlock 23609 1
        (refinedLocalControls
          (refinedCoeffWindow refinedNegativeInput (refinedNegativeInput ^ 2) 23606 5) 23606) =
      (1106629187618643378176, 0, 3913519512502907742353672095399936) := by
  decide +kernel

/-- Check the exceptional parent cells beginning at 23609, including their right join. -/
private theorem negative_exception_23609 :
    refinedNegBudgetSums 23609 1 =
      refinedNegDecode (1106629187618643378176, 0, 3913519512502907742353672095399936) :=
  (refined_neg_budget_of_residue 23609 1 refined_negative_input_residue (by decide) (by decide)
        (by decide)).trans
    (congrArg refinedNegDecode check23609)

/-- Check the common sign of the contributing coefficients. -/
private theorem coeff23610 :
    refinedNegCoeffMask (23610 - 3) (62 + 4) = refinedNegSignMask true (62 + 4) := by decide +kernel

/-- Check the common sign of the contributing second differences. -/
private theorem delta23610 :
    refinedNegDeltaMask (23610 - 3) (62 + 1) = refinedNegSignMask true (62 + 1) := by decide +kernel

/-- Reduce the three packed integer totals for this interval. -/
private theorem value23610 :
    refinedNegRegularNums 23610 62 true true =
      (4451088616857832443936768, 0, 124962706506569801143942805880569856) := by
  decide +kernel

/-- Verify the ordinary negative parents starting at 23610 and their right endpoint. -/
private theorem negative_ordinary_23610 :
    refinedNegBudgetSums 23610 62 =
      refinedNegDecode (4451088616857832443936768, 0, 124962706506569801143942805880569856) :=
  (refined_neg_regular_checked (start := 23610) (count := 62) (s := true) (t := true) (by decide)
        (by decide) (by decide) (by decide +kernel) coeff23610 delta23610).trans
    (congrArg refinedNegDecode value23610)

-- A short block may contain a parent divided into 128 subcells.
set_option maxRecDepth 16384 in
/-- Reduce the local integer check including the right join. -/
private theorem check23672 :
    refinedNegIntBlock 23672 4
        (refinedLocalControls
          (refinedCoeffWindow refinedNegativeInput (refinedNegativeInput ^ 2) 23669 8) 23669) =
      (1114411456282575952609907056, 96058413805078488231802080,
        372558591181937195945097370658080) := by
  decide +kernel

/-- Check the exceptional parent cells beginning at 23672, including their right join. -/
private theorem negative_exception_23672 :
    refinedNegBudgetSums 23672 4 =
      refinedNegDecode
        (1114411456282575952609907056, 96058413805078488231802080,
          372558591181937195945097370658080) :=
  (refined_neg_budget_of_residue 23672 4 refined_negative_input_residue (by decide) (by decide)
        (by decide)).trans
    (congrArg refinedNegDecode check23672)

/-- Check the common sign of the contributing coefficients. -/
private theorem coeff23676 :
    refinedNegCoeffMask (23676 - 3) (791 + 4) = refinedNegSignMask false (791 + 4) := by
  decide +kernel

/-- Check the common sign of the contributing second differences. -/
private theorem delta23676 :
    refinedNegDeltaMask (23676 - 3) (791 + 1) = refinedNegSignMask true (791 + 1) := by
  decide +kernel

/-- Reduce the three packed integer totals for this interval. -/
private theorem value23676 :
    refinedNegRegularNums 23676 791 false true =
      (2345302804272850292249788416, 0, 25526268999019370436537761417020833792) := by
  decide +kernel

/-- Verify the ordinary negative parents starting at 23676 and their right endpoint. -/
private theorem negative_ordinary_23676 :
    refinedNegBudgetSums 23676 791 =
      refinedNegDecode (2345302804272850292249788416, 0, 25526268999019370436537761417020833792) :=
  (refined_neg_regular_checked (start := 23676) (count := 791) (s := false) (t := true) (by decide)
        (by decide) (by decide) (by decide +kernel) coeff23676 delta23676).trans
    (congrArg refinedNegDecode value23676)

-- A short block may contain a parent divided into 128 subcells.
set_option maxRecDepth 16384 in
/-- Reduce the local integer check including the right join. -/
private theorem check24467 :
    refinedNegIntBlock 24467 4
        (refinedLocalControls
          (refinedCoeffWindow refinedNegativeInput (refinedNegativeInput ^ 2) 24464 8) 24464) =
      (1286983544988116463652476344, 659900457727234881858785248,
        1158946773644871300857220058801088) := by
  decide +kernel

/-- Check the exceptional parent cells beginning at 24467, including their right join. -/
private theorem negative_exception_24467 :
    refinedNegBudgetSums 24467 4 =
      refinedNegDecode
        (1286983544988116463652476344, 659900457727234881858785248,
          1158946773644871300857220058801088) :=
  (refined_neg_budget_of_residue 24467 4 refined_negative_input_residue (by decide) (by decide)
        (by decide)).trans
    (congrArg refinedNegDecode check24467)

/-- Check the common sign of the contributing coefficients. -/
private theorem coeff24471 :
    refinedNegCoeffMask (24471 - 3) (452 + 4) = refinedNegSignMask true (452 + 4) := by
  decide +kernel

/-- Check the common sign of the contributing second differences. -/
private theorem delta24471 :
    refinedNegDeltaMask (24471 - 3) (452 + 1) = refinedNegSignMask true (452 + 1) := by
  decide +kernel

/-- Reduce the three packed integer totals for this interval. -/
private theorem value24471 :
    refinedNegRegularNums 24471 452 true true =
      (381799272077368500234469376, 0, 13358946326088800212966447271722876928) := by
  decide +kernel

/-- Verify the ordinary negative parents starting at 24471 and their right endpoint. -/
private theorem negative_ordinary_24471 :
    refinedNegBudgetSums 24471 452 =
      refinedNegDecode (381799272077368500234469376, 0, 13358946326088800212966447271722876928) :=
  (refined_neg_regular_checked (start := 24471) (count := 452) (s := true) (t := true) (by decide)
        (by decide) (by decide) (by decide +kernel) coeff24471 delta24471).trans
    (congrArg refinedNegDecode value24471)

-- A short block may contain a parent divided into 128 subcells.
set_option maxRecDepth 16384 in
/-- Reduce the local integer check including the right join. -/
private theorem check24923 :
    refinedNegIntBlock 24923 1
        (refinedLocalControls
          (refinedCoeffWindow refinedNegativeInput (refinedNegativeInput ^ 2) 24920 5) 24920) =
      (2465683352852771192832, 0, 64941155949914274601634013084909568) := by
  decide +kernel

/-- Check the exceptional parent cells beginning at 24923, including their right join. -/
private theorem negative_exception_24923 :
    refinedNegBudgetSums 24923 1 =
      refinedNegDecode (2465683352852771192832, 0, 64941155949914274601634013084909568) :=
  (refined_neg_budget_of_residue 24923 1 refined_negative_input_residue (by decide) (by decide)
        (by decide)).trans
    (congrArg refinedNegDecode check24923)

/-- Check the common sign of the contributing coefficients. -/
private theorem coeff24924 :
    refinedNegCoeffMask (24924 - 3) (1242 + 4) = refinedNegSignMask true (1242 + 4) := by
  decide +kernel

/-- Check the common sign of the contributing second differences. -/
private theorem delta24924 :
    refinedNegDeltaMask (24924 - 3) (1242 + 1) = refinedNegSignMask false (1242 + 1) := by
  decide +kernel

/-- Reduce the three packed integer totals for this interval. -/
private theorem value24924 :
    refinedNegRegularNums 24924 1242 true false =
      (2461051460097678327860887552, 0, 117816572664664957652504679824375152640) := by
  decide +kernel

/-- Verify the ordinary negative parents starting at 24924 and their right endpoint. -/
private theorem negative_ordinary_24924 :
    refinedNegBudgetSums 24924 1242 =
      refinedNegDecode (2461051460097678327860887552, 0, 117816572664664957652504679824375152640) :=
  (refined_neg_regular_checked (start := 24924) (count := 1242) (s := true) (t := false) (by decide)
        (by decide) (by decide) (by decide +kernel) coeff24924 delta24924).trans
    (congrArg refinedNegDecode value24924)

-- A short block may contain a parent divided into 128 subcells.
set_option maxRecDepth 16384 in
/-- Reduce the local integer check including the right join. -/
private theorem check26166 :
    refinedNegIntBlock 26166 1
        (refinedLocalControls
          (refinedCoeffWindow refinedNegativeInput (refinedNegativeInput ^ 2) 26163 5) 26163) =
      (6609861497154161704960, 0, 3966918907765165144751947535876096) := by
  decide +kernel

/-- Check the exceptional parent cells beginning at 26166, including their right join. -/
private theorem negative_exception_26166 :
    refinedNegBudgetSums 26166 1 =
      refinedNegDecode (6609861497154161704960, 0, 3966918907765165144751947535876096) :=
  (refined_neg_budget_of_residue 26166 1 refined_negative_input_residue (by decide) (by decide)
        (by decide)).trans
    (congrArg refinedNegDecode check26166)

/-- Check the common sign of the contributing coefficients. -/
private theorem coeff26167 :
    refinedNegCoeffMask (26167 - 3) (10 + 4) = refinedNegSignMask true (10 + 4) := by decide +kernel

/-- Check the common sign of the contributing second differences. -/
private theorem delta26167 :
    refinedNegDeltaMask (26167 - 3) (10 + 1) = refinedNegSignMask true (10 + 1) := by decide +kernel

/-- Reduce the three packed integer totals for this interval. -/
private theorem value26167 :
    refinedNegRegularNums 26167 10 true true =
      (733709763423776775159808, 0, 22432627810605946145873141784641536) := by
  decide +kernel

/-- Verify the ordinary negative parents starting at 26167 and their right endpoint. -/
private theorem negative_ordinary_26167 :
    refinedNegBudgetSums 26167 10 =
      refinedNegDecode (733709763423776775159808, 0, 22432627810605946145873141784641536) :=
  (refined_neg_regular_checked (start := 26167) (count := 10) (s := true) (t := true) (by decide)
        (by decide) (by decide) (by decide +kernel) coeff26167 delta26167).trans
    (congrArg refinedNegDecode value26167)

-- A short block may contain a parent divided into 128 subcells.
set_option maxRecDepth 16384 in
/-- Reduce the local integer check including the right join. -/
private theorem check26177 :
    refinedNegIntBlock 26177 4
        (refinedLocalControls
          (refinedCoeffWindow refinedNegativeInput (refinedNegativeInput ^ 2) 26174 8) 26174) =
      (6373522976452801116844718680, 0, 2321322820421124182036884657082112) := by
  decide +kernel

/-- Check the exceptional parent cells beginning at 26177, including their right join. -/
private theorem negative_exception_26177 :
    refinedNegBudgetSums 26177 4 =
      refinedNegDecode (6373522976452801116844718680, 0, 2321322820421124182036884657082112) :=
  (refined_neg_budget_of_residue 26177 4 refined_negative_input_residue (by decide) (by decide)
        (by decide)).trans
    (congrArg refinedNegDecode check26177)

/-- Check the common sign of the contributing coefficients. -/
private theorem coeff26181 :
    refinedNegCoeffMask (26181 - 3) (722 + 4) = refinedNegSignMask false (722 + 4) := by
  decide +kernel

/-- Check the common sign of the contributing second differences. -/
private theorem delta26181 :
    refinedNegDeltaMask (26181 - 3) (722 + 1) = refinedNegSignMask true (722 + 1) := by
  decide +kernel

/-- Reduce the three packed integer totals for this interval. -/
private theorem value26181 :
    refinedNegRegularNums 26181 722 false true =
      (14646726206440170346346741760, 0, 126233384355198116301651557664663011328) := by
  decide +kernel

/-- Verify the ordinary negative parents starting at 26181 and their right endpoint. -/
private theorem negative_ordinary_26181 :
    refinedNegBudgetSums 26181 722 =
      refinedNegDecode
        (14646726206440170346346741760, 0, 126233384355198116301651557664663011328) :=
  (refined_neg_regular_checked (start := 26181) (count := 722) (s := false) (t := true) (by decide)
        (by decide) (by decide) (by decide +kernel) coeff26181 delta26181).trans
    (congrArg refinedNegDecode value26181)

-- A short block may contain a parent divided into 128 subcells.
set_option maxRecDepth 16384 in
/-- Reduce the local integer check including the right join. -/
private theorem check26903 :
    refinedNegIntBlock 26903 4
        (refinedLocalControls
          (refinedCoeffWindow refinedNegativeInput (refinedNegativeInput ^ 2) 26900 8) 26900) =
      (10184179851579073595606017902, 3231864818336565785006101464,
        6522947704845537580628549160308808) := by
  decide +kernel

/-- Check the exceptional parent cells beginning at 26903, including their right join. -/
private theorem negative_exception_26903 :
    refinedNegBudgetSums 26903 4 =
      refinedNegDecode
        (10184179851579073595606017902, 3231864818336565785006101464,
          6522947704845537580628549160308808) :=
  (refined_neg_budget_of_residue 26903 4 refined_negative_input_residue (by decide) (by decide)
        (by decide)).trans
    (congrArg refinedNegDecode check26903)

/-- Check the common sign of the contributing coefficients. -/
private theorem coeff26907 :
    refinedNegCoeffMask (26907 - 3) (1040 + 4) = refinedNegSignMask true (1040 + 4) := by
  decide +kernel

/-- Check the common sign of the contributing second differences. -/
private theorem delta26907 :
    refinedNegDeltaMask (26907 - 3) (1040 + 1) = refinedNegSignMask true (1040 + 1) := by
  decide +kernel

/-- Reduce the three packed integer totals for this interval. -/
private theorem value26907 :
    refinedNegRegularNums 26907 1040 true true =
      (14058650813968123539591168000, 0, 950447052492716329847418873458781585408) := by
  decide +kernel

/-- Verify the ordinary negative parents starting at 26907 and their right endpoint. -/
private theorem negative_ordinary_26907 :
    refinedNegBudgetSums 26907 1040 =
      refinedNegDecode
        (14058650813968123539591168000, 0, 950447052492716329847418873458781585408) :=
  (refined_neg_regular_checked (start := 26907) (count := 1040) (s := true) (t := true) (by decide)
        (by decide) (by decide) (by decide +kernel) coeff26907 delta26907).trans
    (congrArg refinedNegDecode value26907)

/-- The exact curvature, jump, and mass numerators of parents `[16532, 27947)`. -/
public theorem refined_negative_block_16532 :
    refinedNegBudgetSums 16532 11415 =
      refinedNegDecode
        (54713167656563261085756563014, 4217878436192852699549650072,
          1299880561368927678381763268981538245992) :=
  (refined_neg_budget_join (start := 16532) (m := 5238) (n := 6177)
        (refined_neg_budget_join (start := 16532) (m := 3415) (n := 1823)
          (refined_neg_budget_join (start := 16532) (m := 2447) (n := 968)
            (refined_neg_budget_join (start := 16532) (m := 962) (n := 1485)
              (refined_neg_budget_join (start := 16532) (m := 961) (n := 1) negative_ordinary_16532
                negative_exception_17493)
              (refined_neg_budget_join (start := 17494) (m := 1484) (n := 1) negative_ordinary_17494
                negative_exception_18978))
            (refined_neg_budget_join (start := 18979) (m := 666) (n := 302)
              (refined_neg_budget_join (start := 18979) (m := 662) (n := 4) negative_ordinary_18979
                negative_exception_19641)
              (refined_neg_budget_join (start := 19645) (m := 298) (n := 4) negative_ordinary_19645
                negative_exception_19943)))
          (refined_neg_budget_join (start := 19947) (m := 1188) (n := 635)
            (refined_neg_budget_join (start := 19947) (m := 254) (n := 934)
              (refined_neg_budget_join (start := 19947) (m := 253) (n := 1) negative_ordinary_19947
                negative_exception_20200)
              (refined_neg_budget_join (start := 20201) (m := 933) (n := 1) negative_ordinary_20201
                negative_exception_21134))
            (refined_neg_budget_join (start := 21135) (m := 119) (n := 516)
              (refined_neg_budget_join (start := 21135) (m := 115) (n := 4) negative_ordinary_21135
                negative_exception_21250)
              (refined_neg_budget_join (start := 21254) (m := 512) (n := 4) negative_ordinary_21254
                negative_exception_21766))))
        (refined_neg_budget_join (start := 21770) (m := 2701) (n := 3476)
          (refined_neg_budget_join (start := 21770) (m := 1840) (n := 861)
            (refined_neg_budget_join (start := 21770) (m := 589) (n := 1251)
              (refined_neg_budget_join (start := 21770) (m := 588) (n := 1) negative_ordinary_21770
                negative_exception_22358)
              (refined_neg_budget_join (start := 22359) (m := 1250) (n := 1) negative_ordinary_22359
                negative_exception_23609))
            (refined_neg_budget_join (start := 23610) (m := 66) (n := 795)
              (refined_neg_budget_join (start := 23610) (m := 62) (n := 4) negative_ordinary_23610
                negative_exception_23672)
              (refined_neg_budget_join (start := 23676) (m := 791) (n := 4) negative_ordinary_23676
                negative_exception_24467)))
          (refined_neg_budget_join (start := 24471) (m := 1696) (n := 1780)
            (refined_neg_budget_join (start := 24471) (m := 453) (n := 1243)
              (refined_neg_budget_join (start := 24471) (m := 452) (n := 1) negative_ordinary_24471
                negative_exception_24923)
              (refined_neg_budget_join (start := 24924) (m := 1242) (n := 1) negative_ordinary_24924
                negative_exception_26166))
            (refined_neg_budget_join (start := 26167) (m := 14) (n := 1766)
              (refined_neg_budget_join (start := 26167) (m := 10) (n := 4) negative_ordinary_26167
                negative_exception_26177)
              (refined_neg_budget_join (start := 26181) (m := 722) (n := 1044)
                negative_ordinary_26181
                (refined_neg_budget_join (start := 26903) (m := 4) (n := 1040)
                  negative_exception_26903 negative_ordinary_26907)))))).trans
    (congrArg refinedNegDecode (by decide +kernel))

end PseudoPrime.PrimeTestBounds.MillerRabin
