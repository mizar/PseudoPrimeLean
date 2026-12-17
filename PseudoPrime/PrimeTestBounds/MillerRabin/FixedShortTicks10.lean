/-
Copyright (c) 2026 Mizar. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mizar
-/

module

public import PseudoPrime.PrimeTestBounds.MillerRabin.FixedShortBoundary
import all PseudoPrime.AnalyticNumberTheory.ThetaLeeNosal.WeightedTheta

/-! # Corrected psi boundaries 145 through 160 -/

public section

namespace PseudoPrime.PrimeTestBounds.MillerRabin

/-- Starting with a lower tick at 1436634, the weighted sieve and higher powers
give a lower tick at 1508804 and the corrected bounds at cutoffs 145 through 160.
Each signed root comparison covers the entire interval up to the next integer. -/
theorem fixedShort_ticks_10 (h : PsiTick 1436634 1436700391873994395) :
    PsiTick 1508804 1509337161589494501 ∧
      CorrectedBoundary 1440772 (-21) ∧
      CorrectedBoundary 1444959 43 ∧
      CorrectedBoundary 1449149 24 ∧
      CorrectedBoundary 1453433 0 ∧
      CorrectedBoundary 1457808 (-67) ∧
      CorrectedBoundary 1462316 (-131) ∧
      CorrectedBoundary 1466943 (-237) ∧
      CorrectedBoundary 1471729 (-67) ∧
      CorrectedBoundary 1476326 81 ∧
      CorrectedBoundary 1480747 (-150) ∧
      CorrectedBoundary 1485441 (-128) ∧
      CorrectedBoundary 1490088 (-175) ∧
      CorrectedBoundary 1494758 (-367) ∧
      CorrectedBoundary 1499615 (-226) ∧
      CorrectedBoundary 1504239 (-236) ∧ CorrectedBoundary 1508804 (-433) := by
  have h :=
    h.step 1440730 1440755646864169202 4055254990174807 0 (.zero (by decide)) (by decide +kernel)
  have h :=
    h.step 1440772 1440798188858719732 42541994550530 0 (.zero (by decide)) (by decide +kernel)
  have h145 : CorrectedBoundary 1440772 (-21) :=
    h.boundary 1200322040120901 (by decide)
      (by
        unfold correctedTickCheck; decide +kernel)
  have d := AnalyticNumberTheory.JointChebyshev.PowerTick.zero (le_refl 1440772)
  have d := d.addTrial 1201 2 (by decide +kernel)
  have d := d.addTrial 113 3 (by decide +kernel)
  have h :=
    h.step 1444868 1444795167548219995 3985160393071333 11818296428930 (d.extend (by decide))
      (by decide +kernel)
  have h :=
    h.step 1444959 1444908635959110878 113468410890883 0 (.zero (by decide)) (by decide +kernel)
  have h146 : CorrectedBoundary 1444959 43 :=
    h.boundary 1202064474144377 (by decide)
      (by
        unfold correctedTickCheck; decide +kernel)
  have h :=
    h.step 1449056 1449036453027605160 4127817068494282 0 (.zero (by decide)) (by decide +kernel)
  have h :=
    h.step 1449149 1449121571701193923 85118673588763 0 (.zero (by decide)) (by decide +kernel)
  have h147 : CorrectedBoundary 1449149 24 :=
    h.boundary 1203806047501008 (by decide)
      (by
        unfold correctedTickCheck; decide +kernel)
  have h :=
    h.step 1453246 1453264427168843128 4142855467649205 0 (.zero (by decide)) (by decide +kernel)
  have h :=
    h.step 1453433 1453434699690560596 170272521717468 0 (.zero (by decide)) (by decide +kernel)
  have h148 : CorrectedBoundary 1453433 0 :=
    h.boundary 1205584090804121 (by decide)
      (by
        unfold correctedTickCheck; decide +kernel)
  have h :=
    h.step 1457530 1457720323012100631 4285623321540035 0 (.zero (by decide)) (by decide +kernel)
  have h :=
    h.step 1457808 1457890631267941957 170308255841326 0 (.zero (by decide)) (by decide +kernel)
  have h149 : CorrectedBoundary 1457808 (-67) :=
    h.boundary 1207397614706937 (by decide)
      (by
        unfold correctedTickCheck; decide +kernel)
  have h :=
    h.step 1461904 1462049435104684602 4158803836742645 0 (.zero (by decide)) (by decide +kernel)
  have h :=
    h.step 1462316 1462475296129624663 425861024940061 0 (.zero (by decide)) (by decide +kernel)
  have h150 : CorrectedBoundary 1462316 (-131) :=
    h.boundary 1209262998689698 (by decide)
      (by
        unfold correctedTickCheck; decide +kernel)
  have h :=
    h.step 1466412 1466705982132529121 4230686002904458 0 (.zero (by decide)) (by decide +kernel)
  have h :=
    h.step 1466943 1467231326974128883 525344841599762 0 (.zero (by decide)) (by decide +kernel)
  have h151 : CorrectedBoundary 1466943 (-237) :=
    h.boundary 1211174636458344 (by decide)
      (by
        unfold correctedTickCheck; decide +kernel)
  have h :=
    h.step 1471040 1471036947197515968 3805620223387085 0 (.zero (by decide)) (by decide +kernel)
  have d := AnalyticNumberTheory.JointChebyshev.PowerTick.zero (le_refl 1471040)
  have d := d.addTrial 1213 2 (by decide +kernel)
  have h :=
    h.step 1471729 1471810941478035233 766893433420071 7100847099194 (d.extend (by decide))
      (by decide +kernel)
  have h152 : CorrectedBoundary 1471729 (-67) :=
    h.boundary 1213148795490479 (by decide)
      (by
        unfold correctedTickCheck; decide +kernel)
  have h :=
    h.step 1475826 1475716842644920440 3905901166885207 0 (.zero (by decide)) (by decide +kernel)
  have h :=
    h.step 1476326 1476228218679697494 511376034777054 0 (.zero (by decide)) (by decide +kernel)
  have h153 : CorrectedBoundary 1476326 81 :=
    h.boundary 1215041563075107 (by decide)
      (by
        unfold correctedTickCheck; decide +kernel)
  have h :=
    h.step 1480422 1480561178306222540 4332959626525046 0 (.zero (by decide)) (by decide +kernel)
  have h :=
    h.step 1480747 1480930584827734629 369406521512089 0 (.zero (by decide)) (by decide +kernel)
  have h154 : CorrectedBoundary 1480747 (-150) :=
    h.boundary 1216859893332014 (by decide)
      (by
        unfold correctedTickCheck; decide +kernel)
  have d := AnalyticNumberTheory.JointChebyshev.PowerTick.zero (le_refl 1480747)
  have d := d.addTrial 1217 2 (by decide +kernel)
  have h :=
    h.step 1484844 1485086846586706703 4149157614879282 7104144092792 (d.extend (by decide))
      (by decide +kernel)
  have h :=
    h.step 1485441 1485598443010182001 511596423475298 0 (.zero (by decide)) (by decide +kernel)
  have h155 : CorrectedBoundary 1485441 (-128) :=
    h.boundary 1218787101999361 (by decide)
      (by
        unfold correctedTickCheck; decide +kernel)
  have h :=
    h.step 1489538 1489720104708062928 4121661697880927 0 (.zero (by decide)) (by decide +kernel)
  have h :=
    h.step 1490088 1490302884397513869 582779689450941 0 (.zero (by decide)) (by decide +kernel)
  have h156 : CorrectedBoundary 1490088 (-175) :=
    h.boundary 1220692016849460 (by decide)
      (by
        unfold correctedTickCheck; decide +kernel)
  have h :=
    h.step 1494184 1494553382699742158 4250498302228289 0 (.zero (by decide)) (by decide +kernel)
  have h :=
    h.step 1494758 1495207377457686347 653994757944189 0 (.zero (by decide)) (by decide +kernel)
  have h157 : CorrectedBoundary 1494758 (-367) :=
    h.boundary 1222603369862852 (by decide)
      (by
        unfold correctedTickCheck; decide +kernel)
  have d := AnalyticNumberTheory.JointChebyshev.PowerTick.zero (le_refl 1494758)
  have d := d.addTrial 1223 2 (by decide +kernel)
  have h :=
    h.step 1498854 1499181543017480056 3967056497721347 7109062072362 (d.extend (by decide))
      (by decide +kernel)
  have h :=
    h.step 1499615 1499892567206212151 711024188732095 0 (.zero (by decide)) (by decide +kernel)
  have h158 : CorrectedBoundary 1499615 (-226) :=
    h.boundary 1224588094013657 (by decide)
      (by
        unfold correctedTickCheck; decide +kernel)
  have h :=
    h.step 1503712 1503988529567365911 4095962361153760 0 (.zero (by decide)) (by decide +kernel)
  have h :=
    h.step 1504239 1504529026067222406 540496499856495 0 (.zero (by decide)) (by decide +kernel)
  have h159 : CorrectedBoundary 1504239 (-236) :=
    h.boundary 1226474622648182 (by decide)
      (by
        unfold correctedTickCheck; decide +kernel)
  have h :=
    h.step 1508336 1508810774346567081 4281748279344675 0 (.zero (by decide)) (by decide +kernel)
  have h :=
    h.step 1508804 1509337161589494501 526387242927420 0 (.zero (by decide)) (by decide +kernel)
  have h160 : CorrectedBoundary 1508804 (-433) :=
    h.boundary 1228334237901070 (by decide)
      (by
        unfold correctedTickCheck; decide +kernel)
  exact
    ⟨h, h145, h146, h147, h148, h149, h150, h151, h152, h153, h154, h155, h156, h157, h158, h159,
      h160⟩

end PseudoPrime.PrimeTestBounds.MillerRabin
