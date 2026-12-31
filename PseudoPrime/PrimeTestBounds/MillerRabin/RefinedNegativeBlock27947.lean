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

/-- Reduce the local integer check including the right join. -/
private theorem check27947 :
    refinedNegIntBlock 27947 1 (refinedLocalControls (checkedCoeffTable 27944 5) 27944) =
      (26496373597040553345024, 0, 2354736357703076277646152704431489024) := by
  decide +kernel

/-- Check the exceptional parent cells beginning at 27947, including their right join. -/
private theorem negative_exception_27947 :
    refinedNegBudgetSums 27947 1 =
      refinedNegDecode (26496373597040553345024, 0, 2354736357703076277646152704431489024) :=
  (checked_neg_budget 27947 1).trans (congrArg refinedNegDecode check27947)

/-- Verify the ordinary negative parents starting at 27948 and their right endpoint. -/
private theorem negative_ordinary_27948 :
    refinedNegBudgetSums 27948 1675 =
      refinedNegDecode
        (56096471767262533509571788800, 0, 5054920558374590879140620665401284493312) := by
  exact refined_neg_short_checked true false (by decide +kernel)

/-- Reduce the local integer check including the right join. -/
private theorem check29623 :
    refinedNegIntBlock 29623 4 (refinedLocalControls (checkedCoeffTable 29620 8) 29620) =
      (154849256169264897821383443832, 0, 46466790664791363933759890367254928) := by
  decide +kernel

/-- Check the exceptional parent cells beginning at 29623, including their right join. -/
private theorem negative_exception_29623 :
    refinedNegBudgetSums 29623 4 =
      refinedNegDecode (154849256169264897821383443832, 0, 46466790664791363933759890367254928) :=
  (checked_neg_budget 29623 4).trans (congrArg refinedNegDecode check29623)

/-- Verify the ordinary negative parents starting at 29627 and their right endpoint. -/
private theorem negative_ordinary_29627 :
    refinedNegBudgetSums 29627 25 =
      refinedNegDecode (158904240021188418367635456, 0, 7842450110110323791275048231256457216) := by
  exact refined_neg_short_checked false false (by decide +kernel)

/-- Reduce the local integer check including the right join. -/
private theorem check29652 :
    refinedNegIntBlock 29652 1 (refinedLocalControls (checkedCoeffTable 29649 5) 29649) =
      (254761646967393523236864, 0, 610858503426311578855222332855681024) := by
  decide +kernel

/-- Check the exceptional parent cells beginning at 29652, including their right join. -/
private theorem negative_exception_29652 :
    refinedNegBudgetSums 29652 1 =
      refinedNegDecode (254761646967393523236864, 0, 610858503426311578855222332855681024) :=
  (checked_neg_budget 29652 1).trans (congrArg refinedNegDecode check29652)

/-- Verify the ordinary negative parents starting at 29653 and their right endpoint. -/
private theorem negative_ordinary_29653 :
    refinedNegBudgetSums 29653 1027 =
      refinedNegDecode
        (372672580857733392221397417984, 0, 6766073826708230327469735853075992674304) := by
  exact refined_neg_short_checked false true (by decide +kernel)

/-- Reduce the local integer check including the right join. -/
private theorem check30680 :
    refinedNegIntBlock 30680 4 (refinedLocalControls (checkedCoeffTable 30677 8) 30677) =
      (318095261397338542458054707088, 29164170888646234639283033664,
        221932837329868290344837991835027584) := by
  decide +kernel

/-- Check the exceptional parent cells beginning at 30680, including their right join. -/
private theorem negative_exception_30680 :
    refinedNegBudgetSums 30680 4 =
      refinedNegDecode
        (318095261397338542458054707088, 29164170888646234639283033664,
          221932837329868290344837991835027584) :=
  (checked_neg_budget 30680 4).trans (congrArg refinedNegDecode check30680)

/-- Verify the ordinary negative parents starting at 30684 and their right endpoint. -/
private theorem negative_ordinary_30684 :
    refinedNegBudgetSums 30684 1390 =
      refinedNegDecode
        (332976027037304532050729140224, 0, 41803945592361197783521705477663554011136) := by
  exact refined_neg_short_checked true true (by decide +kernel)

/-- Reduce the local integer check including the right join. -/
private theorem check32074 :
    refinedNegIntBlock 32074 1 (refinedLocalControls (checkedCoeffTable 32071 5) 32071) =
      (343271263271656946515968, 0, 76794525608045669279607742841877430272) := by
  decide +kernel

/-- Check the exceptional parent cells beginning at 32074, including their right join. -/
private theorem negative_exception_32074 :
    refinedNegBudgetSums 32074 1 =
      refinedNegDecode (343271263271656946515968, 0, 76794525608045669279607742841877430272) :=
  (checked_neg_budget 32074 1).trans (congrArg refinedNegDecode check32074)

/-- Verify the ordinary negative parents starting at 32075 and their right endpoint. -/
private theorem negative_ordinary_32075 :
    refinedNegBudgetSums 32075 2200 =
      refinedNegDecode
        (1203950832670188709511617609728, 0, 228854719881766878694980840662005960409088) := by
  exact refined_neg_short_checked true false (by decide +kernel)

/-- Reduce the local integer check including the right join. -/
private theorem check34275 :
    refinedNegIntBlock 34275 1 (refinedLocalControls (checkedCoeffTable 34272 5) 34272) =
      (1132681993645796312727552, 0, 26950409151076230379900372849556193280) := by
  decide +kernel

/-- Check the exceptional parent cells beginning at 34275, including their right join. -/
private theorem negative_exception_34275 :
    refinedNegBudgetSums 34275 1 =
      refinedNegDecode (1132681993645796312727552, 0, 26950409151076230379900372849556193280) :=
  (checked_neg_budget 34275 1).trans (congrArg refinedNegDecode check34275)

/-- Verify the ordinary negative parents starting at 34276 and their right endpoint. -/
private theorem negative_ordinary_34276 :
    refinedNegBudgetSums 34276 175 =
      refinedNegDecode
        (37709671940658419340934529024, 0, 2359518920027668126332245462777921011712) := by
  exact refined_neg_short_checked true true (by decide +kernel)

/-- Reduce the local integer check including the right join. -/
private theorem check34451 :
    refinedNegIntBlock 34451 4 (refinedLocalControls (checkedCoeffTable 34448 8) 34448) =
      (547895039206912095563955660648, 2439025645917022950863030312256,
        1120281198367658815775915264402063616) := by
  decide +kernel

/-- Check the exceptional parent cells beginning at 34451, including their right join. -/
private theorem negative_exception_34451 :
    refinedNegBudgetSums 34451 4 =
      refinedNegDecode
        (547895039206912095563955660648, 2439025645917022950863030312256,
          1120281198367658815775915264402063616) :=
  (checked_neg_budget 34451 4).trans (congrArg refinedNegDecode check34451)

/-- Verify the ordinary negative parents starting at 34455 and their right endpoint. -/
private theorem negative_ordinary_34455 :
    refinedNegBudgetSums 34455 951 =
      refinedNegDecode
        (6295627311956037895327325159424, 0, 93171105872147204953866566849044892614656) := by
  exact refined_neg_short_checked false true (by decide +kernel)

/-- Reduce the local integer check including the right join. -/
private theorem check35406 :
    refinedNegIntBlock 35406 4 (refinedLocalControls (checkedCoeffTable 35403 8) 35403) =
      (5489404793333789933400120255834, 0, 2457923836496295187752895585159878928) := by
  decide +kernel

/-- Check the exceptional parent cells beginning at 35406, including their right join. -/
private theorem negative_exception_35406 :
    refinedNegBudgetSums 35406 4 =
      refinedNegDecode
        (5489404793333789933400120255834, 0, 2457923836496295187752895585159878928) :=
  (checked_neg_budget 35406 4).trans (congrArg refinedNegDecode check35406)

/-- Verify the ordinary negative parents starting at 35410 and their right endpoint. -/
private theorem negative_ordinary_35410 :
    refinedNegBudgetSums 35410 2652 =
      refinedNegDecode
        (17058211901113028029144413175808, 0, 5028315459866441124564584480592034720120832) := by
  exact refined_neg_short_checked true true (by decide +kernel)

/-- Reduce the local integer check including the right join. -/
private theorem check38062 :
    refinedNegIntBlock 38062 1 (refinedLocalControls (checkedCoeffTable 38059 5) 38059) =
      (6808484036500512893960192, 0, 5477513214387864084160823227843767959552) := by
  decide +kernel

/-- Check the exceptional parent cells beginning at 38062, including their right join. -/
private theorem negative_exception_38062 :
    refinedNegBudgetSums 38062 1 =
      refinedNegDecode (6808484036500512893960192, 0, 5477513214387864084160823227843767959552) :=
  (checked_neg_budget 38062 1).trans (congrArg refinedNegDecode check38062)

/-- Verify the ordinary negative parents starting at 38063 and their right endpoint. -/
private theorem negative_ordinary_38063 :
    refinedNegBudgetSums 38063 3050 =
      refinedNegDecode
        (79225237913912553610280638382080, 0, 21037865138985764974794050512069503160942592) := by
  exact refined_neg_short_checked true false (by decide +kernel)

/-- Reduce the local integer check including the right join. -/
private theorem check41113 :
    refinedNegIntBlock 41113 4 (refinedLocalControls (checkedCoeffTable 41110 8) 41110) =
      (52312637314170945612245014252544, 191578888947072009323232830554112,
        71826375968643109419341407314377703424) := by
  decide +kernel

/-- Check the exceptional parent cells beginning at 41113, including their right join. -/
private theorem negative_exception_41113 :
    refinedNegBudgetSums 41113 4 =
      refinedNegDecode
        (52312637314170945612245014252544, 191578888947072009323232830554112,
          71826375968643109419341407314377703424) :=
  (checked_neg_budget 41113 4).trans (congrArg refinedNegDecode check41113)

/-- Verify the ordinary negative parents starting at 41117 and their right endpoint. -/
private theorem negative_ordinary_41117 :
    refinedNegBudgetSums 41117 1012 =
      refinedNegDecode
        (72608700790444422318448389390336, 0, 21829308204192890924790116122118068421787648) := by
  exact refined_neg_short_checked false false (by decide +kernel)

/-- Reduce the local integer check including the right join. -/
private theorem check42129 :
    refinedNegIntBlock 42129 1 (refinedLocalControls (checkedCoeffTable 42126 5) 42126) =
      (98485717663949815581573120, 0, 45624372735827877725964807284867960143872) := by
  decide +kernel

/-- Check the exceptional parent cells beginning at 42129, including their right join. -/
private theorem negative_exception_42129 :
    refinedNegBudgetSums 42129 1 =
      refinedNegDecode (98485717663949815581573120, 0, 45624372735827877725964807284867960143872) :=
  (checked_neg_budget 42129 1).trans (congrArg refinedNegDecode check42129)

/-- Verify the ordinary negative parents starting at 42130 and their right endpoint. -/
private theorem negative_ordinary_42130 :
    refinedNegBudgetSums 42130 2563 =
      refinedNegDecode
        (1163236169854458596820453431476224, 0, 178925570966373840636112226070513801190440960) := by
  exact refined_neg_short_checked false true (by decide +kernel)

/-- Reduce the local integer check including the right join. -/
private theorem check44693 :
    refinedNegIntBlock 44693 4 (refinedLocalControls (checkedCoeffTable 44690 8) 44690) =
      (940971862749240354661431790276896, 276959239537327169996730757478208,
        732022644330169438315016532573979213248) := by
  decide +kernel

/-- Check the exceptional parent cells beginning at 44693, including their right join. -/
private theorem negative_exception_44693 :
    refinedNegBudgetSums 44693 4 =
      refinedNegDecode
        (940971862749240354661431790276896, 276959239537327169996730757478208,
          732022644330169438315016532573979213248) :=
  (checked_neg_budget 44693 4).trans (congrArg refinedNegDecode check44693)

/-- Verify the ordinary negative parents starting at 44697 and their right endpoint. -/
private theorem negative_ordinary_44697 :
    refinedNegBudgetSums 44697 4096 =
      refinedNegDecode
        (3481748023374574523127268984471552, 0,
          1866243815668166897225567073752577789870997504) := by
  exact refined_neg_short_checked true true (by decide +kernel)

/-- Verify the ordinary negative parents starting at 48793 and their right endpoint. -/
private theorem negative_ordinary_48793 :
    refinedNegBudgetSums 48793 4096 =
      refinedNegDecode
        (6805157003756081300137703243005952, 0,
          15287876437947408058261082339476771693974781952) := by
  exact refined_neg_short_checked true true (by decide +kernel)

/-- Verify the ordinary negative parents starting at 52889 and their right endpoint. -/
private theorem negative_ordinary_52889 :
    refinedNegBudgetSums 52889 4096 =
      refinedNegDecode
        (8191737798497483214619479167336448, 0,
          50610696355053375444630573653459900293661589504) := by
  exact refined_neg_short_checked true true (by decide +kernel)

/-- Verify the ordinary negative parents starting at 56985 and their right endpoint. -/
private theorem negative_ordinary_56985 :
    refinedNegBudgetSums 56985 4096 =
      refinedNegDecode
        (7187714020248737902018285288357888, 0,
          112290432888155079747890571840165966783365251072) := by
  exact refined_neg_short_checked true true (by decide +kernel)

/-- Verify the ordinary negative parents starting at 61081 and their right endpoint. -/
private theorem negative_ordinary_61081 :
    refinedNegBudgetSums 61081 4096 =
      refinedNegDecode
        (3697236381177461937427055433072640, 0,
          196991643709121324103417781328976134599912456192) := by
  exact refined_neg_short_checked true true (by decide +kernel)

/-- Verify the ordinary negative parents starting at 65177 and their right endpoint. -/
private theorem negative_ordinary_65177 :
    refinedNegBudgetSums 65177 866 =
      refinedNegDecode
        (126565041065432134914109598351360, 0,
          53894288988262734768804902823424361339776139264) := by
  exact refined_neg_short_checked true true (by decide +kernel)

/-- Reduce the local integer check including the right join. -/
private theorem check66043 :
    refinedNegIntBlock 66043 1 (refinedLocalControls (checkedCoeffTable 66040 5) 66040) =
      (169385757931541985741176832, 0, 64771137560965471749821508237843518384504832) := by
  decide +kernel

/-- Check the exceptional parent cells beginning at 66043, including their right join. -/
private theorem negative_exception_66043 :
    refinedNegBudgetSums 66043 1 =
      refinedNegDecode
        (169385757931541985741176832, 0, 64771137560965471749821508237843518384504832) :=
  (checked_neg_budget 66043 1).trans (congrArg refinedNegDecode check66043)

/-- Verify the ordinary negative parents starting at 66044 and their right endpoint. -/
private theorem negative_ordinary_66044 :
    refinedNegBudgetSums 66044 515 =
      refinedNegDecode
        (45051516412458954465261414957056, 0, 34135262865227717420922462245352286025722888192) := by
  exact refined_neg_short_checked true false (by decide +kernel)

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
