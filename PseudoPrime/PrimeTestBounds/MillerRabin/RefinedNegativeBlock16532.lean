/-
Copyright (c) 2026 Mizar. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mizar
-/

module

public import PseudoPrime.PrimeTestBounds.MillerRabin.RefinedNegativeCostBlocks
public import PseudoPrime.PrimeTestBounds.MillerRabin.RefinedLocalControlWindow
import all PseudoPrime.PrimeTestBounds.MillerRabin.RefinedNegativeShort
import all PseudoPrime.PrimeTestBounds.MillerRabin.RefinedCoefficientProof
import all PseudoPrime.PrimeTestBounds.MillerRabin.RefinedControlLookup
import all PseudoPrime.PrimeTestBounds.MillerRabin.RefinedNegativeCostBlocks
import all PseudoPrime.PrimeTestBounds.MillerRabin.RefinedAppendixIntegerCosts
import all PseudoPrime.PrimeTestBounds.MillerRabin.RefinedNegativeCellBounds
import all PseudoPrime.PrimeTestBounds.MillerRabin.SplineTailComparison

/-! # Certify a contiguous interval of negative spline parents -/

noncomputable section

namespace PseudoPrime.PrimeTestBounds.MillerRabin

/-- Verify the ordinary negative parents starting at 16532 and their right endpoint. -/
private theorem negative_ordinary_16532 :
    refinedNegBudgetSums 16532 961 =
      refinedNegDecode (87609455274631843533979648, 0, 3761849575536112891730611824851156992) := by
  exact refined_neg_short_checked true true (by decide +kernel)

/-- Reduce the local integer check including the right join. -/
private theorem check17493 :
    refinedNegIntBlock 17493 1 (refinedLocalControls (checkedCoeffTable 17490 5) 17490) =
      (188508540996606885888, 0, 10893883147257787205852981763244032) := by
  decide +kernel

/-- Check the exceptional parent cells beginning at 17493, including their right join. -/
private theorem negative_exception_17493 :
    refinedNegBudgetSums 17493 1 =
      refinedNegDecode (188508540996606885888, 0, 10893883147257787205852981763244032) :=
  (checked_neg_budget 17493 1).trans (congrArg refinedNegDecode check17493)

/-- Verify the ordinary negative parents starting at 17494 and their right endpoint. -/
private theorem negative_ordinary_17494 :
    refinedNegBudgetSums 17494 1484 =
      refinedNegDecode
        (202308943958395428617093120, 0, 24447822794355591138550940760430084096) := by
  exact refined_neg_short_checked true false (by decide +kernel)

/-- Reduce the local integer check including the right join. -/
private theorem check18978 :
    refinedNegIntBlock 18978 1 (refinedLocalControls (checkedCoeffTable 18975 5) 18975) =
      (244563405259055464448, 0, 10006247398884113544431441016782848) := by
  decide +kernel

/-- Check the exceptional parent cells beginning at 18978, including their right join. -/
private theorem negative_exception_18978 :
    refinedNegBudgetSums 18978 1 =
      refinedNegDecode (244563405259055464448, 0, 10006247398884113544431441016782848) :=
  (checked_neg_budget 18978 1).trans (congrArg refinedNegDecode check18978)

/-- Verify the ordinary negative parents starting at 18979 and their right endpoint. -/
private theorem negative_ordinary_18979 :
    refinedNegBudgetSums 18979 662 =
      refinedNegDecode (81872562584962324703920128, 0, 2692588337189079087955447448151785472) := by
  exact refined_neg_short_checked true true (by decide +kernel)

/-- Reduce the local integer check including the right join. -/
private theorem check19641 :
    refinedNegIntBlock 19641 4 (refinedLocalControls (checkedCoeffTable 19638 8) 19638) =
      (7328155036039913483932040, 93659258311161835819968064,
        37332804465569688615664331085056) := by
  decide +kernel

/-- Check the exceptional parent cells beginning at 19641, including their right join. -/
private theorem negative_exception_19641 :
    refinedNegBudgetSums 19641 4 =
      refinedNegDecode
        (7328155036039913483932040, 93659258311161835819968064, 37332804465569688615664331085056) :=
  (checked_neg_budget 19641 4).trans (congrArg refinedNegDecode check19641)

/-- Verify the ordinary negative parents starting at 19645 and their right endpoint. -/
private theorem negative_ordinary_19645 :
    refinedNegBudgetSums 19645 298 =
      refinedNegDecode (136197429315029853896687616, 0, 208284944747924019890702093824032768) := by
  exact refined_neg_short_checked false true (by decide +kernel)

/-- Reduce the local integer check including the right join. -/
private theorem check19943 :
    refinedNegIntBlock 19943 4 (refinedLocalControls (checkedCoeffTable 19940 8) 19940) =
      (34983829594749417796432864, 50235369722111280057083584,
        35701726682084440623277854640192) := by
  decide +kernel

/-- Check the exceptional parent cells beginning at 19943, including their right join. -/
private theorem negative_exception_19943 :
    refinedNegBudgetSums 19943 4 =
      refinedNegDecode
        (34983829594749417796432864, 50235369722111280057083584,
          35701726682084440623277854640192) :=
  (checked_neg_budget 19943 4).trans (congrArg refinedNegDecode check19943)

/-- Verify the ordinary negative parents starting at 19947 and their right endpoint. -/
private theorem negative_ordinary_19947 :
    refinedNegBudgetSums 19947 253 =
      refinedNegDecode (13711868211930323655360512, 0, 178763864363003910443746605173571584) := by
  exact refined_neg_short_checked true true (by decide +kernel)

/-- Reduce the local integer check including the right join. -/
private theorem check20200 :
    refinedNegIntBlock 20200 1 (refinedLocalControls (checkedCoeffTable 20197 5) 20197) =
      (208861450958008565760, 0, 1522894969569382834914484159512576) := by
  decide +kernel

/-- Check the exceptional parent cells beginning at 20200, including their right join. -/
private theorem negative_exception_20200 :
    refinedNegBudgetSums 20200 1 =
      refinedNegDecode (208861450958008565760, 0, 1522894969569382834914484159512576) :=
  (checked_neg_budget 20200 1).trans (congrArg refinedNegDecode check20200)

/-- Verify the ordinary negative parents starting at 20201 and their right endpoint. -/
private theorem negative_ordinary_20201 :
    refinedNegBudgetSums 20201 933 =
      refinedNegDecode (77723316697119130305806336, 0, 2504551388898192523606296144149217280) := by
  exact refined_neg_short_checked true false (by decide +kernel)

/-- Reduce the local integer check including the right join. -/
private theorem check21134 :
    refinedNegIntBlock 21134 1 (refinedLocalControls (checkedCoeffTable 21131 5) 21131) =
      (244941273089436319744, 0, 962866405284483296465027019571200) := by
  decide +kernel

/-- Check the exceptional parent cells beginning at 21134, including their right join. -/
private theorem negative_exception_21134 :
    refinedNegBudgetSums 21134 1 =
      refinedNegDecode (244941273089436319744, 0, 962866405284483296465027019571200) :=
  (checked_neg_budget 21134 1).trans (congrArg refinedNegDecode check21134)

/-- Verify the ordinary negative parents starting at 21135 and their right endpoint. -/
private theorem negative_ordinary_21135 :
    refinedNegBudgetSums 21135 115 =
      refinedNegDecode (3394386756985866343251968, 0, 55418111831943415483127851982520320) := by
  exact refined_neg_short_checked true true (by decide +kernel)

/-- Reduce the local integer check including the right join. -/
private theorem check21250 :
    refinedNegIntBlock 21250 4 (refinedLocalControls (checkedCoeffTable 21247 8) 21247) =
      (146446249628370903085366352, 10790217625919823625495296,
        53466880866153690882691281422336) := by
  decide +kernel

/-- Check the exceptional parent cells beginning at 21250, including their right join. -/
private theorem negative_exception_21250 :
    refinedNegBudgetSums 21250 4 =
      refinedNegDecode
        (146446249628370903085366352, 10790217625919823625495296,
          53466880866153690882691281422336) :=
  (checked_neg_budget 21250 4).trans (congrArg refinedNegDecode check21250)

/-- Verify the ordinary negative parents starting at 21254 and their right endpoint. -/
private theorem negative_ordinary_21254 :
    refinedNegBudgetSums 21254 512 =
      refinedNegDecode (294244747960890886499598336, 0, 1316673207655542424393096376648466432) := by
  exact refined_neg_short_checked false true (by decide +kernel)

/-- Reduce the local integer check including the right join. -/
private theorem check21766 :
    refinedNegIntBlock 21766 4 (refinedLocalControls (checkedCoeffTable 21763 8) 21763) =
      (165374834796949066583593888, 75369900664780604950414336,
        99662074564606423002107231617024) := by
  decide +kernel

/-- Check the exceptional parent cells beginning at 21766, including their right join. -/
private theorem negative_exception_21766 :
    refinedNegBudgetSums 21766 4 =
      refinedNegDecode
        (165374834796949066583593888, 75369900664780604950414336,
          99662074564606423002107231617024) :=
  (checked_neg_budget 21766 4).trans (congrArg refinedNegDecode check21766)

/-- Verify the ordinary negative parents starting at 21770 and their right endpoint. -/
private theorem negative_ordinary_21770 :
    refinedNegBudgetSums 21770 588 =
      refinedNegDecode (118404326042967994898612224, 0, 3847163803432894606067438048656752640) := by
  exact refined_neg_short_checked true true (by decide +kernel)

/-- Reduce the local integer check including the right join. -/
private theorem check22358 :
    refinedNegIntBlock 22358 1 (refinedLocalControls (checkedCoeffTable 22355 5) 22355) =
      (509329202203974336512, 0, 15495534819720394325832628451672064) := by
  decide +kernel

/-- Check the exceptional parent cells beginning at 22358, including their right join. -/
private theorem negative_exception_22358 :
    refinedNegBudgetSums 22358 1 =
      refinedNegDecode (509329202203974336512, 0, 15495534819720394325832628451672064) :=
  (checked_neg_budget 22358 1).trans (congrArg refinedNegDecode check22358)

/-- Verify the ordinary negative parents starting at 22359 and their right endpoint. -/
private theorem negative_ordinary_22359 :
    refinedNegBudgetSums 22359 1250 =
      refinedNegDecode
        (485742787787288255479808000, 0, 27215520208425073772073898556369403904) := by
  exact refined_neg_short_checked true false (by decide +kernel)

/-- Reduce the local integer check including the right join. -/
private theorem check23609 :
    refinedNegIntBlock 23609 1 (refinedLocalControls (checkedCoeffTable 23606 5) 23606) =
      (1106629187618643378176, 0, 3913519512502907742353672095399936) := by
  decide +kernel

/-- Check the exceptional parent cells beginning at 23609, including their right join. -/
private theorem negative_exception_23609 :
    refinedNegBudgetSums 23609 1 =
      refinedNegDecode (1106629187618643378176, 0, 3913519512502907742353672095399936) :=
  (checked_neg_budget 23609 1).trans (congrArg refinedNegDecode check23609)

/-- Verify the ordinary negative parents starting at 23610 and their right endpoint. -/
private theorem negative_ordinary_23610 :
    refinedNegBudgetSums 23610 62 =
      refinedNegDecode (4451088616857832443936768, 0, 124962706506569801143942805880569856) := by
  exact refined_neg_short_checked true true (by decide +kernel)

/-- Reduce the local integer check including the right join. -/
private theorem check23672 :
    refinedNegIntBlock 23672 4 (refinedLocalControls (checkedCoeffTable 23669 8) 23669) =
      (1114411456282575952609907056, 96058413805078488231802080,
        372558591181937195945097370658080) := by
  decide +kernel

/-- Check the exceptional parent cells beginning at 23672, including their right join. -/
private theorem negative_exception_23672 :
    refinedNegBudgetSums 23672 4 =
      refinedNegDecode
        (1114411456282575952609907056, 96058413805078488231802080,
          372558591181937195945097370658080) :=
  (checked_neg_budget 23672 4).trans (congrArg refinedNegDecode check23672)

/-- Verify the ordinary negative parents starting at 23676 and their right endpoint. -/
private theorem negative_ordinary_23676 :
    refinedNegBudgetSums 23676 791 =
      refinedNegDecode
        (2345302804272850292249788416, 0, 25526268999019370436537761417020833792) := by
  exact refined_neg_short_checked false true (by decide +kernel)

/-- Reduce the local integer check including the right join. -/
private theorem check24467 :
    refinedNegIntBlock 24467 4 (refinedLocalControls (checkedCoeffTable 24464 8) 24464) =
      (1286983544988116463652476344, 659900457727234881858785248,
        1158946773644871300857220058801088) := by
  decide +kernel

/-- Check the exceptional parent cells beginning at 24467, including their right join. -/
private theorem negative_exception_24467 :
    refinedNegBudgetSums 24467 4 =
      refinedNegDecode
        (1286983544988116463652476344, 659900457727234881858785248,
          1158946773644871300857220058801088) :=
  (checked_neg_budget 24467 4).trans (congrArg refinedNegDecode check24467)

/-- Verify the ordinary negative parents starting at 24471 and their right endpoint. -/
private theorem negative_ordinary_24471 :
    refinedNegBudgetSums 24471 452 =
      refinedNegDecode
        (381799272077368500234469376, 0, 13358946326088800212966447271722876928) := by
  exact refined_neg_short_checked true true (by decide +kernel)

/-- Reduce the local integer check including the right join. -/
private theorem check24923 :
    refinedNegIntBlock 24923 1 (refinedLocalControls (checkedCoeffTable 24920 5) 24920) =
      (2465683352852771192832, 0, 64941155949914274601634013084909568) := by
  decide +kernel

/-- Check the exceptional parent cells beginning at 24923, including their right join. -/
private theorem negative_exception_24923 :
    refinedNegBudgetSums 24923 1 =
      refinedNegDecode (2465683352852771192832, 0, 64941155949914274601634013084909568) :=
  (checked_neg_budget 24923 1).trans (congrArg refinedNegDecode check24923)

/-- Verify the ordinary negative parents starting at 24924 and their right endpoint. -/
private theorem negative_ordinary_24924 :
    refinedNegBudgetSums 24924 1242 =
      refinedNegDecode
        (2461051460097678327860887552, 0, 117816572664664957652504679824375152640) := by
  exact refined_neg_short_checked true false (by decide +kernel)

/-- Reduce the local integer check including the right join. -/
private theorem check26166 :
    refinedNegIntBlock 26166 1 (refinedLocalControls (checkedCoeffTable 26163 5) 26163) =
      (6609861497154161704960, 0, 3966918907765165144751947535876096) := by
  decide +kernel

/-- Check the exceptional parent cells beginning at 26166, including their right join. -/
private theorem negative_exception_26166 :
    refinedNegBudgetSums 26166 1 =
      refinedNegDecode (6609861497154161704960, 0, 3966918907765165144751947535876096) :=
  (checked_neg_budget 26166 1).trans (congrArg refinedNegDecode check26166)

/-- Verify the ordinary negative parents starting at 26167 and their right endpoint. -/
private theorem negative_ordinary_26167 :
    refinedNegBudgetSums 26167 10 =
      refinedNegDecode (733709763423776775159808, 0, 22432627810605946145873141784641536) := by
  exact refined_neg_short_checked true true (by decide +kernel)

/-- Reduce the local integer check including the right join. -/
private theorem check26177 :
    refinedNegIntBlock 26177 4 (refinedLocalControls (checkedCoeffTable 26174 8) 26174) =
      (6373522976452801116844718680, 0, 2321322820421124182036884657082112) := by
  decide +kernel

/-- Check the exceptional parent cells beginning at 26177, including their right join. -/
private theorem negative_exception_26177 :
    refinedNegBudgetSums 26177 4 =
      refinedNegDecode (6373522976452801116844718680, 0, 2321322820421124182036884657082112) :=
  (checked_neg_budget 26177 4).trans (congrArg refinedNegDecode check26177)

/-- Verify the ordinary negative parents starting at 26181 and their right endpoint. -/
private theorem negative_ordinary_26181 :
    refinedNegBudgetSums 26181 722 =
      refinedNegDecode
        (14646726206440170346346741760, 0, 126233384355198116301651557664663011328) := by
  exact refined_neg_short_checked false true (by decide +kernel)

/-- Reduce the local integer check including the right join. -/
private theorem check26903 :
    refinedNegIntBlock 26903 4 (refinedLocalControls (checkedCoeffTable 26900 8) 26900) =
      (10184179851579073595606017902, 3231864818336565785006101464,
        6522947704845537580628549160308808) := by
  decide +kernel

/-- Check the exceptional parent cells beginning at 26903, including their right join. -/
private theorem negative_exception_26903 :
    refinedNegBudgetSums 26903 4 =
      refinedNegDecode
        (10184179851579073595606017902, 3231864818336565785006101464,
          6522947704845537580628549160308808) :=
  (checked_neg_budget 26903 4).trans (congrArg refinedNegDecode check26903)

/-- Verify the ordinary negative parents starting at 26907 and their right endpoint. -/
private theorem negative_ordinary_26907 :
    refinedNegBudgetSums 26907 1040 =
      refinedNegDecode
        (14058650813968123539591168000, 0, 950447052492716329847418873458781585408) := by
  exact refined_neg_short_checked true true (by decide +kernel)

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
