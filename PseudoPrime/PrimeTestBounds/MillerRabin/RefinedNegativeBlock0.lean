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
import PseudoPrime.PrimeTestBounds.MillerRabin.RefinedNegativePrefix

/-! # Certify a contiguous interval of negative spline parents -/

noncomputable section

namespace PseudoPrime.PrimeTestBounds.MillerRabin

/-- Verify the ordinary negative parents starting at 1024 and their right endpoint. -/
private theorem negative_ordinary_1024 :
    refinedNegBudgetSums 1024 651 =
      refinedNegDecode (1318400843741105105223680, 0, 16815090241050007474025418295607296) := by
  exact refined_neg_short_checked true false (by decide +kernel)

/-- Reduce the local integer check including the right join. -/
private theorem check1675 :
    refinedNegIntBlock 1675 1 (refinedLocalControls (checkedCoeffTable 1672 5) 1672) =
      (4882662020651532288, 0, 6497609026644684972328801533952) := by
  decide +kernel

/-- Check the exceptional parent cells beginning at 1675, including their right join. -/
private theorem negative_exception_1675 :
    refinedNegBudgetSums 1675 1 =
      refinedNegDecode (4882662020651532288, 0, 6497609026644684972328801533952) :=
  (checked_neg_budget 1675 1).trans (congrArg refinedNegDecode check1675)

/-- Verify the ordinary negative parents starting at 1676 and their right endpoint. -/
private theorem negative_ordinary_1676 :
    refinedNegBudgetSums 1676 50 =
      refinedNegDecode (11215074760815986868224, 0, 167282485691558899064250564608000) := by
  exact refined_neg_short_checked true true (by decide +kernel)

/-- Reduce the local integer check including the right join. -/
private theorem check1726 :
    refinedNegIntBlock 1726 4 (refinedLocalControls (checkedCoeffTable 1723 8) 1723) =
      (2476980919407776305496048, 0, 864907571102454343072003096576) := by
  decide +kernel

/-- Check the exceptional parent cells beginning at 1726, including their right join. -/
private theorem negative_exception_1726 :
    refinedNegBudgetSums 1726 4 =
      refinedNegDecode (2476980919407776305496048, 0, 864907571102454343072003096576) :=
  (checked_neg_budget 1726 4).trans (congrArg refinedNegDecode check1726)

/-- Verify the ordinary negative parents starting at 1730 and their right endpoint. -/
private theorem negative_ordinary_1730 :
    refinedNegBudgetSums 1730 834 =
      refinedNegDecode (3094800949085496603672576, 0, 56054970485119992186817581164789760) := by
  exact refined_neg_short_checked false true (by decide +kernel)

/-- Reduce the local integer check including the right join. -/
private theorem check2564 :
    refinedNegIntBlock 2564 1 (refinedLocalControls (checkedCoeffTable 2561 5) 2561) =
      (8915432484502781952, 0, 34235607173024999917011804880896) := by
  decide +kernel

/-- Check the exceptional parent cells beginning at 2564, including their right join. -/
private theorem negative_exception_2564 :
    refinedNegBudgetSums 2564 1 =
      refinedNegDecode (8915432484502781952, 0, 34235607173024999917011804880896) :=
  (checked_neg_budget 2564 1).trans (congrArg refinedNegDecode check2564)

/-- Verify the ordinary negative parents starting at 2565 and their right endpoint. -/
private theorem negative_ordinary_2565 :
    refinedNegBudgetSums 2565 142 =
      refinedNegDecode (110788003429877293400064, 0, 2427805731681173879824650652876800) := by
  exact refined_neg_short_checked false false (by decide +kernel)

/-- Reduce the local integer check including the right join. -/
private theorem check2707 :
    refinedNegIntBlock 2707 4 (refinedLocalControls (checkedCoeffTable 2704 8) 2704) =
      (1507552988838233715881658, 0, 931676367478429670578856835840) := by
  decide +kernel

/-- Check the exceptional parent cells beginning at 2707, including their right join. -/
private theorem negative_exception_2707 :
    refinedNegBudgetSums 2707 4 =
      refinedNegDecode (1507552988838233715881658, 0, 931676367478429670578856835840) :=
  (checked_neg_budget 2707 4).trans (congrArg refinedNegDecode check2707)

/-- Verify the ordinary negative parents starting at 2711 and their right endpoint. -/
private theorem negative_ordinary_2711 :
    refinedNegBudgetSums 2711 1285 =
      refinedNegDecode (765361895511316121485312, 0, 21696375914489221635542869851766784) := by
  exact refined_neg_short_checked true false (by decide +kernel)

/-- Reduce the local integer check including the right join. -/
private theorem check3996 :
    refinedNegIntBlock 3996 4 (refinedLocalControls (checkedCoeffTable 3993 8) 3993) =
      (1570228424581315920236178, 0, 487602573086530948102308971456) := by
  decide +kernel

/-- Check the exceptional parent cells beginning at 3996, including their right join. -/
private theorem negative_exception_3996 :
    refinedNegBudgetSums 3996 4 =
      refinedNegDecode (1570228424581315920236178, 0, 487602573086530948102308971456) :=
  (checked_neg_budget 3996 4).trans (congrArg refinedNegDecode check3996)

/-- Verify the ordinary negative parents starting at 4000 and their right endpoint. -/
private theorem negative_ordinary_4000 :
    refinedNegBudgetSums 4000 97 =
      refinedNegDecode (88693313624798552408064, 0, 1162137394878871055116566106472448) := by
  exact refined_neg_short_checked false false (by decide +kernel)

/-- Reduce the local integer check including the right join. -/
private theorem check4097 :
    refinedNegIntBlock 4097 1 (refinedLocalControls (checkedCoeffTable 4094 5) 4094) =
      (2404381218411528192, 0, 24040462295816896289528881348608) := by
  decide +kernel

/-- Check the exceptional parent cells beginning at 4097, including their right join. -/
private theorem negative_exception_4097 :
    refinedNegBudgetSums 4097 1 =
      refinedNegDecode (2404381218411528192, 0, 24040462295816896289528881348608) :=
  (checked_neg_budget 4097 1).trans (congrArg refinedNegDecode check4097)

/-- Verify the ordinary negative parents starting at 4098 and their right endpoint. -/
private theorem negative_ordinary_4098 :
    refinedNegBudgetSums 4098 1122 =
      refinedNegDecode (3865640978885980377612288, 0, 102721203570476513902958107240169472) := by
  exact refined_neg_short_checked false true (by decide +kernel)

/-- Reduce the local integer check including the right join. -/
private theorem check5220 :
    refinedNegIntBlock 5220 4 (refinedLocalControls (checkedCoeffTable 5217 8) 5217) =
      (3429748537277867412553984, 51269795791860459800064, 1931027606600199787709131351552) := by
  decide +kernel

/-- Check the exceptional parent cells beginning at 5220, including their right join. -/
private theorem negative_exception_5220 :
    refinedNegBudgetSums 5220 4 =
      refinedNegDecode
        (3429748537277867412553984, 51269795791860459800064, 1931027606600199787709131351552) :=
  (checked_neg_budget 5220 4).trans (congrArg refinedNegDecode check5220)

/-- Verify the ordinary negative parents starting at 5224 and their right endpoint. -/
private theorem negative_ordinary_5224 :
    refinedNegBudgetSums 5224 98 =
      refinedNegDecode (36575634343746492170240, 0, 860966418365921221688297730867200) := by
  exact refined_neg_short_checked true true (by decide +kernel)

/-- Reduce the local integer check including the right join. -/
private theorem check5322 :
    refinedNegIntBlock 5322 1 (refinedLocalControls (checkedCoeffTable 5319 5) 5319) =
      (3815166851298590720, 0, 17544018076073711508170190356480) := by
  decide +kernel

/-- Check the exceptional parent cells beginning at 5322, including their right join. -/
private theorem negative_exception_5322 :
    refinedNegBudgetSums 5322 1 =
      refinedNegDecode (3815166851298590720, 0, 17544018076073711508170190356480) :=
  (checked_neg_budget 5322 1).trans (congrArg refinedNegDecode check5322)

/-- Verify the ordinary negative parents starting at 5323 and their right endpoint. -/
private theorem negative_ordinary_5323 :
    refinedNegBudgetSums 5323 1020 =
      refinedNegDecode (2265560273359702778150912, 0, 54874798467963698524005188793008128) := by
  exact refined_neg_short_checked true false (by decide +kernel)

/-- Reduce the local integer check including the right join. -/
private theorem check6343 :
    refinedNegIntBlock 6343 4 (refinedLocalControls (checkedCoeffTable 6340 8) 6340) =
      (5452650189490871034012672, 0, 1613974467774984760251963914240) := by
  decide +kernel

/-- Check the exceptional parent cells beginning at 6343, including their right join. -/
private theorem negative_exception_6343 :
    refinedNegBudgetSums 6343 4 =
      refinedNegDecode (5452650189490871034012672, 0, 1613974467774984760251963914240) :=
  (checked_neg_budget 6343 4).trans (congrArg refinedNegDecode check6343)

/-- Verify the ordinary negative parents starting at 6347 and their right endpoint. -/
private theorem negative_ordinary_6347 :
    refinedNegBudgetSums 6347 67 =
      refinedNegDecode (82712658836031325323264, 0, 1882742030379176698962378441621504) := by
  exact refined_neg_short_checked false false (by decide +kernel)

/-- Reduce the local integer check including the right join. -/
private theorem check6414 :
    refinedNegIntBlock 6414 1 (refinedLocalControls (checkedCoeffTable 6411 5) 6411) =
      (18433729152880459776, 0, 55891636942663822903759129804800) := by
  decide +kernel

/-- Check the exceptional parent cells beginning at 6414, including their right join. -/
private theorem negative_exception_6414 :
    refinedNegBudgetSums 6414 1 =
      refinedNegDecode (18433729152880459776, 0, 55891636942663822903759129804800) :=
  (checked_neg_budget 6414 1).trans (congrArg refinedNegDecode check6414)

/-- Verify the ordinary negative parents starting at 6415 and their right endpoint. -/
private theorem negative_ordinary_6415 :
    refinedNegBudgetSums 6415 1087 =
      refinedNegDecode (8773286882300185166364672, 0, 251851729837717958041427051028676608) := by
  exact refined_neg_short_checked false true (by decide +kernel)

/-- Reduce the local integer check including the right join. -/
private theorem check7502 :
    refinedNegIntBlock 7502 1 (refinedLocalControls (checkedCoeffTable 7499 5) 7499) =
      (42934435110413942784, 0, 39758955181415684953635217735680) := by
  decide +kernel

/-- Check the exceptional parent cells beginning at 7502, including their right join. -/
private theorem negative_exception_7502 :
    refinedNegBudgetSums 7502 1 =
      refinedNegDecode (42934435110413942784, 0, 39758955181415684953635217735680) :=
  (checked_neg_budget 7502 1).trans (congrArg refinedNegDecode check7502)

/-- Verify the ordinary negative parents starting at 7503 and their right endpoint. -/
private theorem negative_ordinary_7503 :
    refinedNegBudgetSums 7503 41 =
      refinedNegDecode (70413876104605913923584, 0, 853091451286107179810171771682816) := by
  exact refined_neg_short_checked false false (by decide +kernel)

/-- Reduce the local integer check including the right join. -/
private theorem check7544 :
    refinedNegIntBlock 7544 4 (refinedLocalControls (checkedCoeffTable 7541 8) 7541) =
      (6040895244739868277086552, 0, 3492827110588588285203404114000) := by
  decide +kernel

/-- Check the exceptional parent cells beginning at 7544, including their right join. -/
private theorem negative_exception_7544 :
    refinedNegBudgetSums 7544 4 =
      refinedNegDecode (6040895244739868277086552, 0, 3492827110588588285203404114000) :=
  (checked_neg_budget 7544 4).trans (congrArg refinedNegDecode check7544)

/-- Verify the ordinary negative parents starting at 7548 and their right endpoint. -/
private theorem negative_ordinary_7548 :
    refinedNegBudgetSums 7548 435 =
      refinedNegDecode (812986643323100536520704, 0, 23484729238772310193632769256456192) := by
  exact refined_neg_short_checked true false (by decide +kernel)

/-- Reduce the local integer check including the right join. -/
private theorem check7983 :
    refinedNegIntBlock 7983 1 (refinedLocalControls (checkedCoeffTable 7980 5) 7980) =
      (38103440209038983168, 0, 97294135404108870380711466500096) := by
  decide +kernel

/-- Check the exceptional parent cells beginning at 7983, including their right join. -/
private theorem negative_exception_7983 :
    refinedNegBudgetSums 7983 1 =
      refinedNegDecode (38103440209038983168, 0, 97294135404108870380711466500096) :=
  (checked_neg_budget 7983 1).trans (congrArg refinedNegDecode check7983)

/-- Verify the ordinary negative parents starting at 7984 and their right endpoint. -/
private theorem negative_ordinary_7984 :
    refinedNegBudgetSums 7984 112 =
      refinedNegDecode (216249515621419899781120, 0, 11830406500592614896912875860787200) := by
  exact refined_neg_short_checked true true (by decide +kernel)

/-- Reduce the local integer check including the right join. -/
private theorem check8096 :
    refinedNegIntBlock 8096 1 (refinedLocalControls (checkedCoeffTable 8093 5) 8093) =
      (51095083366216171520, 0, 114934262565000254060563164823552) := by
  decide +kernel

/-- Check the exceptional parent cells beginning at 8096, including their right join. -/
private theorem negative_exception_8096 :
    refinedNegBudgetSums 8096 1 =
      refinedNegDecode (51095083366216171520, 0, 114934262565000254060563164823552) :=
  (checked_neg_budget 8096 1).trans (congrArg refinedNegDecode check8096)

/-- Verify the ordinary negative parents starting at 8097 and their right endpoint. -/
private theorem negative_ordinary_8097 :
    refinedNegBudgetSums 8097 169 =
      refinedNegDecode (606471047059742962941952, 0, 21484036949011897829787036079357952) := by
  exact refined_neg_short_checked true false (by decide +kernel)

/-- Reduce the local integer check including the right join. -/
private theorem check8266 :
    refinedNegIntBlock 8266 1 (refinedLocalControls (checkedCoeffTable 8263 5) 8263) =
      (41854349560185470976, 0, 135131101015659881856745884090368) := by
  decide +kernel

/-- Check the exceptional parent cells beginning at 8266, including their right join. -/
private theorem negative_exception_8266 :
    refinedNegBudgetSums 8266 1 =
      refinedNegDecode (41854349560185470976, 0, 135131101015659881856745884090368) :=
  (checked_neg_budget 8266 1).trans (congrArg refinedNegDecode check8266)

/-- Verify the ordinary negative parents starting at 8267 and their right endpoint. -/
private theorem negative_ordinary_8267 :
    refinedNegBudgetSums 8267 156 =
      refinedNegDecode (423259919857113888702464, 0, 22094337299354632444793577292169216) := by
  exact refined_neg_short_checked true true (by decide +kernel)

/-- Reduce the local integer check including the right join. -/
private theorem check8423 :
    refinedNegIntBlock 8423 1 (refinedLocalControls (checkedCoeffTable 8420 5) 8420) =
      (55209011971176202240, 0, 150760553254884212881605833785344) := by
  decide +kernel

/-- Check the exceptional parent cells beginning at 8423, including their right join. -/
private theorem negative_exception_8423 :
    refinedNegBudgetSums 8423 1 =
      refinedNegDecode (55209011971176202240, 0, 150760553254884212881605833785344) :=
  (checked_neg_budget 8423 1).trans (congrArg refinedNegDecode check8423)

/-- Verify the ordinary negative parents starting at 8424 and their right endpoint. -/
private theorem negative_ordinary_8424 :
    refinedNegBudgetSums 8424 365 =
      refinedNegDecode (4763208700154783941476352, 0, 46983089284373745691615046414630912) := by
  exact refined_neg_short_checked true false (by decide +kernel)

/-- The exact curvature, jump, and mass numerators of parents `[0, 8789)`. -/
public theorem refined_negative_block_0 :
    refinedNegBudgetSums 0 8789 =
      refinedNegDecode
        (64575935477009022201450906, 4252496123339913374596656,
          680181968718641169486849875293804592) :=
  (refined_neg_budget_join (start := 0) (m := 5323) (n := 3466)
        (refined_neg_budget_join (start := 0) (m := 2707) (n := 2616)
          (refined_neg_budget_join (start := 0) (m := 1726) (n := 981)
            (refined_neg_budget_join (start := 0) (m := 1675) (n := 51)
              (refined_neg_budget_join (start := 0) (m := 1024) (n := 651) negative_prefix_1024
                negative_ordinary_1024)
              (refined_neg_budget_join (start := 1675) (m := 1) (n := 50) negative_exception_1675
                negative_ordinary_1676))
            (refined_neg_budget_join (start := 1726) (m := 838) (n := 143)
              (refined_neg_budget_join (start := 1726) (m := 4) (n := 834) negative_exception_1726
                negative_ordinary_1730)
              (refined_neg_budget_join (start := 2564) (m := 1) (n := 142) negative_exception_2564
                negative_ordinary_2565)))
          (refined_neg_budget_join (start := 2707) (m := 1390) (n := 1226)
            (refined_neg_budget_join (start := 2707) (m := 1289) (n := 101)
              (refined_neg_budget_join (start := 2707) (m := 4) (n := 1285) negative_exception_2707
                negative_ordinary_2711)
              (refined_neg_budget_join (start := 3996) (m := 4) (n := 97) negative_exception_3996
                negative_ordinary_4000))
            (refined_neg_budget_join (start := 4097) (m := 1123) (n := 103)
              (refined_neg_budget_join (start := 4097) (m := 1) (n := 1122) negative_exception_4097
                negative_ordinary_4098)
              (refined_neg_budget_join (start := 5220) (m := 4) (n := 99) negative_exception_5220
                (refined_neg_budget_join (start := 5224) (m := 98) (n := 1) negative_ordinary_5224
                  negative_exception_5322)))))
        (refined_neg_budget_join (start := 5323) (m := 2225) (n := 1241)
          (refined_neg_budget_join (start := 5323) (m := 1092) (n := 1133)
            (refined_neg_budget_join (start := 5323) (m := 1024) (n := 68)
              (refined_neg_budget_join (start := 5323) (m := 1020) (n := 4) negative_ordinary_5323
                negative_exception_6343)
              (refined_neg_budget_join (start := 6347) (m := 67) (n := 1) negative_ordinary_6347
                negative_exception_6414))
            (refined_neg_budget_join (start := 6415) (m := 1088) (n := 45)
              (refined_neg_budget_join (start := 6415) (m := 1087) (n := 1) negative_ordinary_6415
                negative_exception_7502)
              (refined_neg_budget_join (start := 7503) (m := 41) (n := 4) negative_ordinary_7503
                negative_exception_7544)))
          (refined_neg_budget_join (start := 7548) (m := 549) (n := 692)
            (refined_neg_budget_join (start := 7548) (m := 436) (n := 113)
              (refined_neg_budget_join (start := 7548) (m := 435) (n := 1) negative_ordinary_7548
                negative_exception_7983)
              (refined_neg_budget_join (start := 7984) (m := 112) (n := 1) negative_ordinary_7984
                negative_exception_8096))
            (refined_neg_budget_join (start := 8097) (m := 170) (n := 522)
              (refined_neg_budget_join (start := 8097) (m := 169) (n := 1) negative_ordinary_8097
                negative_exception_8266)
              (refined_neg_budget_join (start := 8267) (m := 156) (n := 366) negative_ordinary_8267
                (refined_neg_budget_join (start := 8423) (m := 1) (n := 365) negative_exception_8423
                  negative_ordinary_8424)))))).trans
    (congrArg refinedNegDecode (by decide +kernel))

end PseudoPrime.PrimeTestBounds.MillerRabin
