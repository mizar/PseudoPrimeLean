/-
Copyright (c) 2026 Mizar. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mizar
-/

module

public import PseudoPrime.PrimeTestBounds.MillerRabin.FixedShortBoundary
import all PseudoPrime.AnalyticNumberTheory.ThetaLeeNosal.WeightedTheta

/-! # Corrected psi boundaries 161 through 176 -/

public section

namespace PseudoPrime.PrimeTestBounds.MillerRabin

/-- Starting with a lower tick at 1508804, the weighted sieve and higher powers
give a lower tick at 1571047 and the corrected bounds at cutoffs 161 through 176.
Each signed root comparison covers the entire interval up to the next integer. -/
theorem fixedShort_ticks_11 (h : PsiTick 1508804 1509337161589494501) :
    PsiTick 1571047 1571141496501463908 ∧
      CorrectedBoundary 1513524 (-511) ∧
      CorrectedBoundary 1518239 (-489) ∧
      CorrectedBoundary 1522816 (-321) ∧
      CorrectedBoundary 1527070 (-276) ∧
      CorrectedBoundary 1531148 (-255) ∧
      CorrectedBoundary 1535073 (-41) ∧
      CorrectedBoundary 1538611 (-209) ∧
      CorrectedBoundary 1542223 (-168) ∧
      CorrectedBoundary 1545650 (-13) ∧
      CorrectedBoundary 1548788 (-91) ∧
      CorrectedBoundary 1552168 (-10) ∧
      CorrectedBoundary 1555588 (-34) ∧
      CorrectedBoundary 1559179 (-184) ∧
      CorrectedBoundary 1563106 20 ∧
      CorrectedBoundary 1566914 (-128) ∧ CorrectedBoundary 1571047 (-74) := by
  have d := AnalyticNumberTheory.JointChebyshev.PowerTick.zero (le_refl 1508804)
  have d := d.addTrial 1229 2 (by decide +kernel)
  have h :=
    h.step 1512900 1513484666952680697 4140391407480697 7113955705499 (d.extend (by decide))
      (by decide +kernel)
  have h :=
    h.step 1513524 1514153464679248773 668797726568076 0 (.zero (by decide)) (by decide +kernel)
  have h161 : CorrectedBoundary 1513524 (-511) :=
    h.boundary 1230254038806620 (by decide)
      (by
        unfold correctedTickCheck; decide +kernel)
  have d := AnalyticNumberTheory.JointChebyshev.PowerTick.zero (le_refl 1513524)
  have d := d.addTrial 1231 2 (by decide +kernel)
  have h :=
    h.step 1517620 1518202267161996201 4041686901241201 7115581506227 (d.extend (by decide))
      (by decide +kernel)
  have h :=
    h.step 1518239 1518842744790883213 640477628887012 0 (.zero (by decide)) (by decide +kernel)
  have h162 : CorrectedBoundary 1518239 (-489) :=
    h.boundary 1232168819602250 (by decide)
      (by
        unfold correctedTickCheck; decide +kernel)
  have h :=
    h.step 1522336 1522714495063009222 3871750272126009 0 (.zero (by decide)) (by decide +kernel)
  have h :=
    h.step 1522816 1523212751408927331 498256345918109 0 (.zero (by decide)) (by decide +kernel)
  have h163 : CorrectedBoundary 1522816 (-321) :=
    h.boundary 1234024716122008 (by decide)
      (by
        unfold correctedTickCheck; decide +kernel)
  have h :=
    h.step 1526912 1527284637061253830 4071885652326499 0 (.zero (by decide)) (by decide +kernel)
  have h :=
    h.step 1527070 1527412786343247649 128149281993819 0 (.zero (by decide)) (by decide +kernel)
  have h164 : CorrectedBoundary 1527070 (-276) :=
    h.boundary 1235747142420326 (by decide)
      (by
        unfold correctedTickCheck; decide +kernel)
  have d := AnalyticNumberTheory.JointChebyshev.PowerTick.zero (le_refl 1527070)
  have d := d.addTrial 1237 2 (by decide +kernel)
  have h :=
    h.step 1531148 1531464115324180784 4044208538255683 7120442677452 (d.extend (by decide))
      (by decide +kernel)
  have h165 : CorrectedBoundary 1531148 (-255) :=
    h.boundary 1237396056240685 (by decide)
      (by
        unfold correctedTickCheck; decide +kernel)
  have h :=
    h.step 1535073 1535124523071206950 3660407747026166 0 (.zero (by decide)) (by decide +kernel)
  have h166 : CorrectedBoundary 1535073 (-41) :=
    h.boundary 1238981032946026 (by decide)
      (by
        unfold correctedTickCheck; decide +kernel)
  have h :=
    h.step 1538611 1538871019504009936 3746496432802986 0 (.zero (by decide)) (by decide +kernel)
  have h167 : CorrectedBoundary 1538611 (-209) :=
    h.boundary 1240407997394406 (by decide)
      (by
        unfold correctedTickCheck; decide +kernel)
  have h :=
    h.step 1542223 1542432917676224539 3561898172214603 0 (.zero (by decide)) (by decide +kernel)
  have h168 : CorrectedBoundary 1542223 (-168) :=
    h.boundary 1241863116450441 (by decide)
      (by
        unfold correctedTickCheck; decide +kernel)
  have h :=
    h.step 1545650 1545667642832547001 3234725156322462 0 (.zero (by decide)) (by decide +kernel)
  have h169 : CorrectedBoundary 1545650 (-13) :=
    h.boundary 1243242132490691 (by decide)
      (by
        unfold correctedTickCheck; decide +kernel)
  have h :=
    h.step 1548788 1548902841981397186 3235199148850185 0 (.zero (by decide)) (by decide +kernel)
  have h170 : CorrectedBoundary 1548788 (-91) :=
    h.boundary 1244503515463095 (by decide)
      (by
        unfold correctedTickCheck; decide +kernel)
  have h :=
    h.step 1552168 1552181270397305181 3278428415907995 0 (.zero (by decide)) (by decide +kernel)
  have h171 : CorrectedBoundary 1552168 (-10) :=
    h.boundary 1245860746632625 (by decide)
      (by
        unfold correctedTickCheck; decide +kernel)
  have h :=
    h.step 1555588 1555631279473206012 3450009075900831 0 (.zero (by decide)) (by decide +kernel)
  have h172 : CorrectedBoundary 1555588 (-34) :=
    h.boundary 1247232536458218 (by decide)
      (by
        unfold correctedTickCheck; decide +kernel)
  have h :=
    h.step 1559179 1559409780596717444 3778501123511432 0 (.zero (by decide)) (by decide +kernel)
  have h173 : CorrectedBoundary 1559179 (-184) :=
    h.boundary 1248671293815951 (by decide)
      (by
        unfold correctedTickCheck; decide +kernel)
  have d := AnalyticNumberTheory.JointChebyshev.PowerTick.zero (le_refl 1559179)
  have d := d.addTrial 1249 2 (by decide +kernel)
  have h :=
    h.step 1563106 1563081951562287798 3665040867060411 7130098509943 (d.extend (by decide))
      (by decide +kernel)
  have h174 : CorrectedBoundary 1563106 20 :=
    h.boundary 1250242376501452 (by decide)
      (by
        unfold correctedTickCheck; decide +kernel)
  have h :=
    h.step 1566914 1567075695966329225 3993744404041427 0 (.zero (by decide)) (by decide +kernel)
  have h175 : CorrectedBoundary 1566914 (-128) :=
    h.boundary 1251764754256966 (by decide)
      (by
        unfold correctedTickCheck; decide +kernel)
  have h :=
    h.step 1571010 1571098694819674435 4022998853345210 0 (.zero (by decide)) (by decide +kernel)
  have h :=
    h.step 1571047 1571141496501463908 42801681789473 0 (.zero (by decide)) (by decide +kernel)
  have h176 : CorrectedBoundary 1571047 (-74) :=
    h.boundary 1253414536376534 (by decide)
      (by
        unfold correctedTickCheck; decide +kernel)
  exact
    ⟨h, h161, h162, h163, h164, h165, h166, h167, h168, h169, h170, h171, h172, h173, h174, h175,
      h176⟩

end PseudoPrime.PrimeTestBounds.MillerRabin
