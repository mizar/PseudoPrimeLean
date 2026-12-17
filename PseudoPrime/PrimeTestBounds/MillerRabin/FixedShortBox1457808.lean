/-
Copyright (c) 2026 Mizar. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mizar
-/

module

public import PseudoPrime.PrimeTestBounds.MillerRabin.FixedShortBoxSpan
public import PseudoPrime.PrimeTestBounds.MillerRabin.FixedShortMidStep
public import PseudoPrime.PrimeTestBounds.MillerRabin.FixedShortTickChain
public import PseudoPrime.PrimeTestBounds.MillerRabin.FixedShortMidPrefix21
import all PseudoPrime.PrimeTestBounds.MillerRabin.FixedShortMidRow21

/-! # Fixed cuts from 1457808 to 1527070 on row 23 -/

@[expose] public section

namespace PseudoPrime.PrimeTestBounds.MillerRabin

private theorem left1419 :
    midRow23.midSum true 1210 209 = 87858527980002135441726953959052889766668504344 := by
  decide +kernel

private theorem right1419 :
    midRow23.midSum false 1420 679 = -13170976262457954846288140160053868419387713192 := by
  decide +kernel

private theorem cell1457808 (hrh : RiemannHypothesis) :
    MassSpan SignedMassAbove ((235047503 / 100000 : ℚ) : ℝ) ((235406433 / 100000 : ℚ) : ℝ) := by
  have h :=
    cut_window 1457808 21 (3018493 / 2500) (1207397201 / 1000000) (1419244447 / 100000000)
      (354811113 / 25000000) (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel)
  have hz : CorrectedBoundary 1457808 (-67) := (fixedShort_ticks_10 psiTick_after_09).2.2.2.2.2.1
  refine
    mid_row_23_valid.box_span (by decide +kernel) hrh (ShortRow.arc_prefix (mid_23_prefix le_rfl)) h
      hz 1419 208 679 (235047503 / 100000) (235406433 / 100000) 9 (by decide) (by decide)
      (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ?_
  rw [ShortRow.boxBase, ShortRow.arcCredit, left1419, right1419]
  decide +kernel

private theorem cell1462316 (hrh : RiemannHypothesis) :
    MassSpan SignedMassAbove ((235406433 / 100000 : ℚ) : ℝ) ((235774283 / 100000 : ℚ) : ℝ) := by
  have h :=
    cut_window 1462316 21 (241852517 / 200000) (604631293 / 500000) (1419553201 / 100000000)
      (709776603 / 50000000) (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel)
  have hz : CorrectedBoundary 1462316 (-131) := (fixedShort_ticks_10 psiTick_after_09).2.2.2.2.2.2.1
  refine
    mid_row_23_valid.box_span (by decide +kernel) hrh (ShortRow.arc_prefix (mid_23_prefix le_rfl)) h
      hz 1419 208 679 (235406433 / 100000) (235774283 / 100000) 9 (by decide) (by decide)
      (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ?_
  rw [ShortRow.boxBase, ShortRow.arcCredit, left1419, right1419]
  decide +kernel

private theorem cell1466943 (hrh : RiemannHypothesis) :
    MassSpan SignedMassAbove ((235774283 / 100000 : ℚ) : ℝ) ((23615413 / 10000 : ℚ) : ℝ) := by
  have h :=
    cut_window 1466943 21 (1211174223 / 1000000) (75698389 / 62500) (709934559 / 50000000)
      (1419869123 / 100000000) (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel)
  have hz : CorrectedBoundary 1466943 (-237) :=
    (fixedShort_ticks_10 psiTick_after_09).2.2.2.2.2.2.2.1
  refine
    mid_row_23_valid.box_span (by decide +kernel) hrh (ShortRow.arc_prefix (mid_23_prefix le_rfl)) h
      hz 1419 208 679 (235774283 / 100000) (23615413 / 10000) 9 (by decide) (by decide) (by decide)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ?_
  rw [ShortRow.boxBase, ShortRow.arcCredit, left1419, right1419]
  decide +kernel

private theorem left1420 :
    midRow23.midSum true 1210 210 = 88295980248370479296539197197891099501039029168 := by
  exact ShortRow.mid_forward left1419 (k := 1419) (by decide) (by decide +kernel)

private theorem right1420 :
    midRow23.midSum false 1421 678 = -13025143982407177815431223621766611956505497168 := by
  exact ShortRow.mid_backward (k := 1420) (i := 678) right1419 (by decide +kernel)

private theorem cell1471729 (hrh : RiemannHypothesis) :
    MassSpan SignedMassAbove ((23615413 / 10000 : ℚ) : ℝ) ((236518331 / 100000 : ℚ) : ℝ) := by
  have h :=
    cut_window 1471729 21 (1213148383 / 1000000) (37910887 / 31250) (1420194843 / 100000000)
      (44381089 / 3125000) (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel)
  have hz : CorrectedBoundary 1471729 (-67) :=
    (fixedShort_ticks_10 psiTick_after_09).2.2.2.2.2.2.2.2.1
  refine
    mid_row_23_valid.box_span (by decide +kernel) hrh (ShortRow.arc_prefix (mid_23_prefix le_rfl)) h
      hz 1420 209 678 (23615413 / 10000) (236518331 / 100000) 9 (by decide) (by decide) (by decide)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ?_
  rw [ShortRow.boxBase, ShortRow.arcCredit, left1420, right1420]
  decide +kernel

private theorem cell1476326 (hrh : RiemannHypothesis) :
    MassSpan SignedMassAbove ((236518331 / 100000 : ℚ) : ℝ) ((47373633 / 20000 : ℚ) : ℝ) := by
  have h :=
    cut_window 1476326 21 (1215041563 / 1000000) (303760391 / 250000) (142050671 / 10000000)
      (284101343 / 20000000) (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel)
  have hz : CorrectedBoundary 1476326 (81) :=
    (fixedShort_ticks_10 psiTick_after_09).2.2.2.2.2.2.2.2.2.1
  refine
    mid_row_23_valid.box_span (by decide +kernel) hrh (ShortRow.arc_prefix (mid_23_prefix le_rfl)) h
      hz 1420 209 678 (236518331 / 100000) (47373633 / 20000) 9 (by decide) (by decide) (by decide)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ?_
  rw [ShortRow.boxBase, ShortRow.arcCredit, left1420, right1420]
  decide +kernel

private theorem cell1480747 (hrh : RiemannHypothesis) :
    MassSpan SignedMassAbove ((47373633 / 20000 : ℚ) : ℝ) ((59309743 / 25000 : ℚ) : ℝ) := by
  have h :=
    cut_window 1480747 21 (608429741 / 500000) (1216859483 / 1000000) (710402861 / 50000000)
      (1420805727 / 100000000) (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel)
  have hz : CorrectedBoundary 1480747 (-150) :=
    (fixedShort_ticks_10 psiTick_after_09).2.2.2.2.2.2.2.2.2.2.1
  refine
    mid_row_23_valid.box_span (by decide +kernel) hrh (ShortRow.arc_prefix (mid_23_prefix le_rfl)) h
      hz 1420 209 678 (47373633 / 20000) (59309743 / 25000) 9 (by decide) (by decide) (by decide)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ?_
  rw [ShortRow.boxBase, ShortRow.arcCredit, left1420, right1420]
  decide +kernel

private theorem left1421 :
    midRow23.midSum true 1210 211 = 88731814440067362560690519643831673879385364620 := by
  exact ShortRow.mid_forward left1420 (k := 1420) (by decide) (by decide +kernel)

private theorem right1421 :
    midRow23.midSum false 1422 677 = -12879852782009165293956876718766292940741595832 := by
  exact ShortRow.mid_backward (k := 1421) (i := 677) right1420 (by decide +kernel)

private theorem cell1485441 (hrh : RiemannHypothesis) :
    MassSpan SignedMassAbove ((59309743 / 25000 : ℚ) : ℝ) ((59401361 / 25000 : ℚ) : ℝ) := by
  have h :=
    cut_window 1485441 21 (1218786691 / 1000000) (304696673 / 250000) (1421122223 / 100000000)
      (355280557 / 25000000) (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel)
  have hz : CorrectedBoundary 1485441 (-128) :=
    (fixedShort_ticks_10 psiTick_after_09).2.2.2.2.2.2.2.2.2.2.2.1
  refine
    mid_row_23_valid.box_span (by decide +kernel) hrh (ShortRow.arc_prefix (mid_23_prefix le_rfl)) h
      hz 1421 210 677 (59309743 / 25000) (59401361 / 25000) 9 (by decide) (by decide) (by decide)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ?_
  rw [ShortRow.boxBase, ShortRow.arcCredit, left1421, right1421]
  decide +kernel

private theorem cell1490088 (hrh : RiemannHypothesis) :
    MassSpan SignedMassAbove ((59401361 / 25000 : ℚ) : ℝ) ((237973261 / 100000 : ℚ) : ℝ) := by
  have h :=
    cut_window 1490088 21 (1220691607 / 1000000) (152586451 / 125000) (1421434571 / 100000000)
      (88839661 / 6250000) (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel)
  have hz : CorrectedBoundary 1490088 (-175) :=
    (fixedShort_ticks_10 psiTick_after_09).2.2.2.2.2.2.2.2.2.2.2.2.1
  refine
    mid_row_23_valid.box_span (by decide +kernel) hrh (ShortRow.arc_prefix (mid_23_prefix le_rfl)) h
      hz 1421 210 677 (59401361 / 25000) (237973261 / 100000) 9 (by decide) (by decide) (by decide)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ?_
  rw [ShortRow.boxBase, ShortRow.arcCredit, left1421, right1421]
  decide +kernel

private theorem cell1494758 (hrh : RiemannHypothesis) :
    MassSpan SignedMassAbove ((237973261 / 100000 : ℚ) : ℝ) ((119177529 / 50000 : ℚ) : ℝ) := by
  have h :=
    cut_window 1494758 21 (15282537 / 12500) (1222602961 / 1000000) (284349497 / 20000000)
      (142174749 / 10000000) (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel)
  have hz : CorrectedBoundary 1494758 (-367) :=
    (fixedShort_ticks_10 psiTick_after_09).2.2.2.2.2.2.2.2.2.2.2.2.2.1
  refine
    mid_row_23_valid.box_span (by decide +kernel) hrh (ShortRow.arc_prefix (mid_23_prefix le_rfl)) h
      hz 1421 210 677 (237973261 / 100000) (119177529 / 50000) 9 (by decide) (by decide) (by decide)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ?_
  rw [ShortRow.boxBase, ShortRow.arcCredit, left1421, right1421]
  decide +kernel

private theorem left1422 :
    midRow23.midSum true 1210 212 = 89165998204945069414722563606468914356993148004 := by
  exact ShortRow.mid_forward left1421 (k := 1421) (by decide) (by decide +kernel)

private theorem right1422 :
    midRow23.midSum false 1423 676 = -12735111749406048102432716113486560726191586252 := by
  exact ShortRow.mid_backward (k := 1422) (i := 676) right1421 (by decide +kernel)

private theorem cell1499615 (hrh : RiemannHypothesis) :
    MassSpan SignedMassAbove ((119177529 / 50000 : ℚ) : ℝ) ((238718087 / 100000 : ℚ) : ℝ) := by
  have h :=
    cut_window 1499615 21 (244917537 / 200000) (612293843 / 500000) (711035947 / 50000000)
      (1422071899 / 100000000) (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel)
  have hz : CorrectedBoundary 1499615 (-226) :=
    (fixedShort_ticks_10 psiTick_after_09).2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  refine
    mid_row_23_valid.box_span (by decide +kernel) hrh (ShortRow.arc_prefix (mid_23_prefix le_rfl)) h
      hz 1422 211 676 (119177529 / 50000) (238718087 / 100000) 9 (by decide) (by decide) (by decide)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ?_
  rw [ShortRow.boxBase, ShortRow.arcCredit, left1422, right1422]
  decide +kernel

private theorem cell1504239 (hrh : RiemannHypothesis) :
    MassSpan SignedMassAbove ((238718087 / 100000 : ℚ) : ℝ) ((11953793 / 5000 : ℚ) : ℝ) := by
  have h :=
    cut_window 1504239 21 (613237107 / 500000) (245294843 / 200000) (711189883 / 50000000)
      (1422379771 / 100000000) (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel)
  have hz : CorrectedBoundary 1504239 (-236) :=
    (fixedShort_ticks_10 psiTick_after_09).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  refine
    mid_row_23_valid.box_span (by decide +kernel) hrh (ShortRow.arc_prefix (mid_23_prefix le_rfl)) h
      hz 1422 211 676 (238718087 / 100000) (11953793 / 5000) 9 (by decide) (by decide) (by decide)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ?_
  rw [ShortRow.boxBase, ShortRow.arcCredit, left1422, right1422]
  decide +kernel

private theorem cell1508804 (hrh : RiemannHypothesis) :
    MassSpan SignedMassAbove ((11953793 / 5000 : ℚ) : ℝ) ((29930651 / 12500 : ℚ) : ℝ) := by
  have h :=
    cut_window 1508804 21 (122833383 / 100000) (1228333831 / 1000000) (711341391 / 50000000)
      (1422682787 / 100000000) (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel)
  have hz : CorrectedBoundary 1508804 (-433) :=
    (fixedShort_ticks_10 psiTick_after_09).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2
  refine
    mid_row_23_valid.box_span (by decide +kernel) hrh (ShortRow.arc_prefix (mid_23_prefix le_rfl)) h
      hz 1422 211 676 (11953793 / 5000) (29930651 / 12500) 9 (by decide) (by decide) (by decide)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ?_
  rw [ShortRow.boxBase, ShortRow.arcCredit, left1422, right1422]
  decide +kernel

private theorem cell1513524 (hrh : RiemannHypothesis) :
    MassSpan SignedMassAbove ((29930651 / 12500 : ℚ) : ℝ) ((119906821 / 50000 : ℚ) : ℝ) := by
  have h :=
    cut_window 1513524 21 (19222713 / 15625) (1230253633 / 1000000) (355748781 / 25000000)
      (1422995129 / 100000000) (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel)
  have hz : CorrectedBoundary 1513524 (-511) := (fixedShort_ticks_11 psiTick_after_10).2.1
  refine
    mid_row_23_valid.box_span (by decide +kernel) hrh (ShortRow.arc_prefix (mid_23_prefix le_rfl)) h
      hz 1422 211 676 (29930651 / 12500) (119906821 / 50000) 9 (by decide) (by decide) (by decide)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ?_
  rw [ShortRow.boxBase, ShortRow.arcCredit, left1422, right1422]
  decide +kernel

private theorem left1423 :
    midRow23.midSum true 1210 213 = 89598504046033701649840269804622724056705037656 := by
  exact ShortRow.mid_forward left1422 (k := 1422) (by decide) (by decide +kernel)

private theorem right1423 :
    midRow23.midSum false 1424 675 = -12590930050254458962772269011279032980389683608 := by
  exact ShortRow.mid_backward (k := 1423) (i := 675) right1422 (by decide +kernel)

private theorem cell1518239 (hrh : RiemannHypothesis) :
    MassSpan SignedMassAbove ((119906821 / 50000 : ℚ) : ℝ) ((120085351 / 50000 : ℚ) : ℝ) := by
  have h :=
    cut_window 1518239 21 (1232168413 / 1000000) (616084207 / 500000) (355826541 / 25000000)
      (1423306169 / 100000000) (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel)
  have hz : CorrectedBoundary 1518239 (-489) := (fixedShort_ticks_11 psiTick_after_10).2.2.1
  refine
    mid_row_23_valid.box_span (by decide +kernel) hrh (ShortRow.arc_prefix (mid_23_prefix le_rfl)) h
      hz 1423 212 675 (119906821 / 50000) (120085351 / 50000) 9 (by decide) (by decide) (by decide)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ?_
  rw [ShortRow.boxBase, ShortRow.arcCredit, left1423, right1423]
  decide +kernel

private theorem cell1522816 (hrh : RiemannHypothesis) :
    MassSpan SignedMassAbove ((120085351 / 50000 : ℚ) : ℝ) ((120251083 / 50000 : ℚ) : ℝ) := by
  have h :=
    cut_window 1522816 21 (123402431 / 100000) (1234024311 / 1000000) (1423607179 / 100000000)
      (88975449 / 6250000) (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel)
  have hz : CorrectedBoundary 1522816 (-321) := (fixedShort_ticks_11 psiTick_after_10).2.2.2.1
  refine
    mid_row_23_valid.box_span (by decide +kernel) hrh (ShortRow.arc_prefix (mid_23_prefix le_rfl)) h
      hz 1423 212 675 (120085351 / 50000) (120251083 / 50000) 9 (by decide) (by decide) (by decide)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ?_
  rw [ShortRow.boxBase, ShortRow.arcCredit, left1423, right1423]
  decide +kernel

private theorem cell1527070 (hrh : RiemannHypothesis) :
    MassSpan SignedMassAbove ((120251083 / 50000 : ℚ) : ℝ) ((240819373 / 100000 : ℚ) : ℝ) := by
  have h :=
    cut_window 1527070 21 (1235746737 / 1000000) (617873369 / 500000) (71194307 / 5000000)
      (284777229 / 20000000) (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel)
  have hz : CorrectedBoundary 1527070 (-276) := (fixedShort_ticks_11 psiTick_after_10).2.2.2.2.1
  refine
    mid_row_23_valid.box_span (by decide +kernel) hrh (ShortRow.arc_prefix (mid_23_prefix le_rfl)) h
      hz 1423 212 675 (120251083 / 50000) (240819373 / 100000) 9 (by decide) (by decide) (by decide)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ?_
  rw [ShortRow.boxBase, ShortRow.arcCredit, left1423, right1423]
  decide +kernel

/-- The fixed cuts on row 23 cover the closed interval from
2350.47503 to 2408.19373. Each cut uses its own signed psi bound. -/
theorem fixed_cuts_1457808 (hrh : RiemannHypothesis) :
    MassSpan SignedMassAbove 2350.47503 2408.19373 := by
  have h := cell1457808 hrh
  have h := h.join (cell1462316 hrh)
  have h := h.join (cell1466943 hrh)
  have h := h.join (cell1471729 hrh)
  have h := h.join (cell1476326 hrh)
  have h := h.join (cell1480747 hrh)
  have h := h.join (cell1485441 hrh)
  have h := h.join (cell1490088 hrh)
  have h := h.join (cell1494758 hrh)
  have h := h.join (cell1499615 hrh)
  have h := h.join (cell1504239 hrh)
  have h := h.join (cell1508804 hrh)
  have h := h.join (cell1513524 hrh)
  have h := h.join (cell1518239 hrh)
  have h := h.join (cell1522816 hrh)
  have h := h.join (cell1527070 hrh)
  norm_num only at h ⊢
  exact h

end PseudoPrime.PrimeTestBounds.MillerRabin
