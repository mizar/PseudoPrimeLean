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

/-! # Fixed cuts from 1266045 to 1317326 on row 22 -/

@[expose] public section

namespace PseudoPrime.PrimeTestBounds.MillerRabin

private theorem left1405 :
    midRow22.midSum true 1210 195 = 79087974852855274656467374369289774178800901636 := by
  decide +kernel

private theorem right1405 :
    midRow22.midSum false 1406 693 = -13099680689123643840413698921526265751620706460 := by
  decide +kernel

private theorem cell1266045 (hrh : RiemannHypothesis) :
    MassSpan SignedMassAbove ((219228117 / 100000 : ℚ) : ℝ) ((27431851 / 12500 : ℚ) : ℝ) := by
  have h :=
    cut_window 1266045 20 (1125186651 / 1000000) (281296663 / 250000) (35128521 / 2500000)
      (281028169 / 20000000) (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel)
  have hz : CorrectedBoundary 1266045 (-137) :=
    (fixedShort_ticks_06 psiTick_after_05).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  refine
    mid_row_22_valid.box_span (by decide +kernel) hrh (ShortRow.arc_prefix (mid_22_prefix le_rfl)) h
      hz 1405 194 693 (219228117 / 100000) (27431851 / 12500) 9 (by decide) (by decide) (by decide)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ?_
  rw [ShortRow.boxBase, ShortRow.arcCredit, left1405, right1405]
  decide +kernel

private theorem cell1268697 (hrh : RiemannHypothesis) :
    MassSpan SignedMassAbove ((27431851 / 12500 : ℚ) : ℝ) ((54923849 / 25000 : ℚ) : ℝ) := by
  have h :=
    cut_window 1268697 20 (225272901 / 200000) (563182253 / 500000) (351337523 / 25000000)
      (1405350097 / 100000000) (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel)
  have hz : CorrectedBoundary 1268697 (-178) :=
    (fixedShort_ticks_06 psiTick_after_05).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2
  refine
    mid_row_22_valid.box_span (by decide +kernel) hrh (ShortRow.arc_prefix (mid_22_prefix le_rfl)) h
      hz 1405 194 693 (27431851 / 12500) (54923849 / 25000) 9 (by decide) (by decide) (by decide)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ?_
  rw [ShortRow.boxBase, ShortRow.arcCredit, left1405, right1405]
  decide +kernel

private theorem cell1271515 (hrh : RiemannHypothesis) :
    MassSpan SignedMassAbove ((54923849 / 25000 : ℚ) : ℝ) ((27494883 / 12500 : ℚ) : ℝ) := by
  have h :=
    cut_window 1271515 20 (1127614739 / 1000000) (56380737 / 50000) (351392991 / 25000000)
      (1405571969 / 100000000) (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel)
  have hz : CorrectedBoundary 1271515 (-309) := (fixedShort_ticks_07 psiTick_after_06).2.1
  refine
    mid_row_22_valid.box_span (by decide +kernel) hrh (ShortRow.arc_prefix (mid_22_prefix le_rfl)) h
      hz 1405 194 693 (54923849 / 25000) (27494883 / 12500) 9 (by decide) (by decide) (by decide)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ?_
  rw [ShortRow.boxBase, ShortRow.arcCredit, left1405, right1405]
  decide +kernel

private theorem cell1274607 (hrh : RiemannHypothesis) :
    MassSpan SignedMassAbove ((27494883 / 12500 : ℚ) : ℝ) ((220226809 / 100000 : ℚ) : ℝ) := by
  have h :=
    cut_window 1274607 20 (564492471 / 500000) (1128984943 / 1000000) (1405814843 / 100000000)
      (21965857 / 1562500) (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel)
  have hz : CorrectedBoundary 1274607 (-246) := (fixedShort_ticks_07 psiTick_after_06).2.2.1
  refine
    mid_row_22_valid.box_span (by decide +kernel) hrh (ShortRow.arc_prefix (mid_22_prefix le_rfl)) h
      hz 1405 194 693 (27494883 / 12500) (220226809 / 100000) 9 (by decide) (by decide) (by decide)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ?_
  rw [ShortRow.boxBase, ShortRow.arcCredit, left1405, right1405]
  decide +kernel

private theorem left1406 :
    midRow22.midSum true 1210 196 = 79509984938643033429441996439995221127243301708 := by
  exact ShortRow.mid_forward left1405 (k := 1405) (by decide) (by decide +kernel)

private theorem right1406 :
    midRow22.midSum false 1407 692 = -12958997438132769903374884305309177614640980792 := by
  exact ShortRow.mid_backward (k := 1406) (i := 692) right1405 (by decide +kernel)

private theorem cell1277750 (hrh : RiemannHypothesis) :
    MassSpan SignedMassAbove ((220226809 / 100000 : ℚ) : ℝ) ((44098159 / 20000 : ℚ) : ℝ) := by
  have h :=
    cut_window 1277750 20 (1130376043 / 1000000) (282594011 / 250000) (11248489 / 800000)
      (140606113 / 10000000) (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel)
  have hz : CorrectedBoundary 1277750 (-109) := (fixedShort_ticks_07 psiTick_after_06).2.2.2.1
  refine
    mid_row_22_valid.box_span (by decide +kernel) hrh (ShortRow.arc_prefix (mid_22_prefix le_rfl)) h
      hz 1406 195 692 (220226809 / 100000) (44098159 / 20000) 9 (by decide) (by decide) (by decide)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ?_
  rw [ShortRow.boxBase, ShortRow.arcCredit, left1406, right1406]
  decide +kernel

private theorem cell1280854 (hrh : RiemannHypothesis) :
    MassSpan SignedMassAbove ((44098159 / 20000 : ℚ) : ℝ) ((220761963 / 100000 : ℚ) : ℝ) := by
  have h :=
    cut_window 1280854 20 (226349641 / 200000) (565874103 / 500000) (703151879 / 50000000)
      (1406303763 / 100000000) (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel)
  have hz : CorrectedBoundary 1280854 (-87) := (fixedShort_ticks_07 psiTick_after_06).2.2.2.2.1
  refine
    mid_row_22_valid.box_span (by decide +kernel) hrh (ShortRow.arc_prefix (mid_22_prefix le_rfl)) h
      hz 1406 195 692 (44098159 / 20000) (220761963 / 100000) 9 (by decide) (by decide) (by decide)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ?_
  rw [ShortRow.boxBase, ShortRow.arcCredit, left1406, right1406]
  decide +kernel

private theorem cell1284045 (hrh : RiemannHypothesis) :
    MassSpan SignedMassAbove ((220761963 / 100000 : ℚ) : ℝ) ((221045841 / 100000 : ℚ) : ℝ) := by
  have h :=
    cut_window 1284045 20 (566578547 / 500000) (226631419 / 200000) (703276289 / 50000000)
      (1406552583 / 100000000) (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel)
  have hz : CorrectedBoundary 1284045 (-125) := (fixedShort_ticks_07 psiTick_after_06).2.2.2.2.2.1
  refine
    mid_row_22_valid.box_span (by decide +kernel) hrh (ShortRow.arc_prefix (mid_22_prefix le_rfl)) h
      hz 1406 195 692 (220761963 / 100000) (221045841 / 100000) 9 (by decide) (by decide)
      (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ?_
  rw [ShortRow.boxBase, ShortRow.arcCredit, left1406, right1406]
  decide +kernel

private theorem cell1287391 (hrh : RiemannHypothesis) :
    MassSpan SignedMassAbove ((221045841 / 100000 : ℚ) : ℝ) ((221343699 / 100000 : ℚ) : ℝ) := by
  have h :=
    cut_window 1287391 20 (1134632539 / 1000000) (56731627 / 50000) (703406411 / 50000000)
      (1406812827 / 100000000) (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel)
  have hz : CorrectedBoundary 1287391 (-177) := (fixedShort_ticks_07 psiTick_after_06).2.2.2.2.2.2.1
  refine
    mid_row_22_valid.box_span (by decide +kernel) hrh (ShortRow.arc_prefix (mid_22_prefix le_rfl)) h
      hz 1406 195 692 (221045841 / 100000) (221343699 / 100000) 9 (by decide) (by decide)
      (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ?_
  rw [ShortRow.boxBase, ShortRow.arcCredit, left1406, right1406]
  decide +kernel

private theorem left1407 :
    midRow22.midSum true 1210 197 = 79930566861180312923728905797655698765209718460 := by
  exact ShortRow.mid_forward left1406 (k := 1406) (by decide) (by decide +kernel)

private theorem right1407 :
    midRow22.midSum false 1408 691 = -12818790266976988466515999821905035664971561164 := by
  exact ShortRow.mid_backward (k := 1407) (i := 691) right1406 (by decide +kernel)

private theorem cell1290905 (hrh : RiemannHypothesis) :
    MassSpan SignedMassAbove ((221343699 / 100000 : ℚ) : ℝ) ((44331259 / 20000 : ℚ) : ℝ) := by
  have h :=
    cut_window 1290905 20 (1136180003 / 1000000) (284045001 / 250000) (703542703 / 50000000)
      (1407085411 / 100000000) (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel)
  have hz : CorrectedBoundary 1290905 (-241) :=
    (fixedShort_ticks_07 psiTick_after_06).2.2.2.2.2.2.2.1
  refine
    mid_row_22_valid.box_span (by decide +kernel) hrh (ShortRow.arc_prefix (mid_22_prefix le_rfl)) h
      hz 1407 196 691 (221343699 / 100000) (44331259 / 20000) 9 (by decide) (by decide) (by decide)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ?_
  rw [ShortRow.boxBase, ShortRow.arcCredit, left1407, right1407]
  decide +kernel

private theorem cell1294599 (hrh : RiemannHypothesis) :
    MassSpan SignedMassAbove ((44331259 / 20000 : ℚ) : ℝ) ((221963059 / 100000 : ℚ) : ℝ) := by
  have h :=
    cut_window 1294599 20 (71112779 / 62500) (227560893 / 200000) (1407371153 / 100000000)
      (703685579 / 50000000) (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel)
  have hz : CorrectedBoundary 1294599 (-99) :=
    (fixedShort_ticks_07 psiTick_after_06).2.2.2.2.2.2.2.2.1
  refine
    mid_row_22_valid.box_span (by decide +kernel) hrh (ShortRow.arc_prefix (mid_22_prefix le_rfl)) h
      hz 1407 196 691 (44331259 / 20000) (221963059 / 100000) 9 (by decide) (by decide) (by decide)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ?_
  rw [ShortRow.boxBase, ShortRow.arcCredit, left1407, right1407]
  decide +kernel

private theorem cell1298229 (hrh : RiemannHypothesis) :
    MassSpan SignedMassAbove ((221963059 / 100000 : ℚ) : ℝ) ((222281241 / 100000 : ℚ) : ℝ) := by
  have h :=
    cut_window 1298229 20 (45575941 / 40000) (569699263 / 500000) (351912789 / 25000000)
      (1407651161 / 100000000) (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel)
  have hz : CorrectedBoundary 1298229 (-141) :=
    (fixedShort_ticks_07 psiTick_after_06).2.2.2.2.2.2.2.2.2.1
  refine
    mid_row_22_valid.box_span (by decide +kernel) hrh (ShortRow.arc_prefix (mid_22_prefix le_rfl)) h
      hz 1407 196 691 (221963059 / 100000) (222281241 / 100000) 9 (by decide) (by decide)
      (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ?_
  rw [ShortRow.boxBase, ShortRow.arcCredit, left1407, right1407]
  decide +kernel

private theorem cell1302000 (hrh : RiemannHypothesis) :
    MassSpan SignedMassAbove ((222281241 / 100000 : ℚ) : ℝ) ((222599067 / 100000 : ℚ) : ℝ) := by
  have h :=
    cut_window 1302000 20 (570526073 / 500000) (1141052147 / 1000000) (175992651 / 12500000)
      (1407941213 / 100000000) (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel)
  have hz : CorrectedBoundary 1302000 (-68) :=
    (fixedShort_ticks_07 psiTick_after_06).2.2.2.2.2.2.2.2.2.2.1
  refine
    mid_row_22_valid.box_span (by decide +kernel) hrh (ShortRow.arc_prefix (mid_22_prefix le_rfl)) h
      hz 1407 196 691 (222281241 / 100000) (222599067 / 100000) 9 (by decide) (by decide)
      (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ?_
  rw [ShortRow.boxBase, ShortRow.arcCredit, left1407, right1407]
  decide +kernel

private theorem left1408 :
    midRow22.midSum true 1210 198 = 80349695699032800006695667104903850802165782384 := by
  exact ShortRow.mid_forward left1407 (k := 1407) (by decide) (by decide +kernel)

private theorem right1408 :
    midRow22.midSum false 1409 690 = -12679067482801070561150419549912978118725970420 := by
  exact ShortRow.mid_backward (k := 1408) (i := 690) right1407 (by decide +kernel)

private theorem cell1305772 (hrh : RiemannHypothesis) :
    MassSpan SignedMassAbove ((222599067 / 100000 : ℚ) : ℝ) ((222920619 / 100000 : ℚ) : ℝ) := by
  have h :=
    cut_window 1305772 20 (1142703811 / 1000000) (285675953 / 250000) (1408230497 / 100000000)
      (704115251 / 50000000) (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel)
  have hz : CorrectedBoundary 1305772 (-45) :=
    (fixedShort_ticks_07 psiTick_after_06).2.2.2.2.2.2.2.2.2.2.2.1
  refine
    mid_row_22_valid.box_span (by decide +kernel) hrh (ShortRow.arc_prefix (mid_22_prefix le_rfl)) h
      hz 1408 197 690 (222599067 / 100000) (222920619 / 100000) 9 (by decide) (by decide)
      (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ?_
  rw [ShortRow.boxBase, ShortRow.arcCredit, left1408, right1408]
  decide +kernel

private theorem cell1309593 (hrh : RiemannHypothesis) :
    MassSpan SignedMassAbove ((222920619 / 100000 : ℚ) : ℝ) ((223239761 / 100000 : ℚ) : ℝ) := by
  have h :=
    cut_window 1309593 20 (1144374501 / 1000000) (572187251 / 500000) (1408522693 / 100000000)
      (704261349 / 50000000) (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel)
  have hz : CorrectedBoundary 1309593 (33) :=
    (fixedShort_ticks_07 psiTick_after_06).2.2.2.2.2.2.2.2.2.2.2.2.1
  refine
    mid_row_22_valid.box_span (by decide +kernel) hrh (ShortRow.arc_prefix (mid_22_prefix le_rfl)) h
      hz 1408 197 690 (222920619 / 100000) (223239761 / 100000) 9 (by decide) (by decide)
      (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ?_
  rw [ShortRow.boxBase, ShortRow.arcCredit, left1408, right1408]
  decide +kernel

private theorem cell1313392 (hrh : RiemannHypothesis) :
    MassSpan SignedMassAbove ((223239761 / 100000 : ℚ) : ℝ) ((44713963 / 20000 : ℚ) : ℝ) := by
  have h :=
    cut_window 1313392 20 (573016579 / 500000) (1146033159 / 1000000) (352203091 / 25000000)
      (1408812369 / 100000000) (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel)
  have hz : CorrectedBoundary 1313392 (-33) :=
    (fixedShort_ticks_07 psiTick_after_06).2.2.2.2.2.2.2.2.2.2.2.2.2.1
  refine
    mid_row_22_valid.box_span (by decide +kernel) hrh (ShortRow.arc_prefix (mid_22_prefix le_rfl)) h
      hz 1408 197 690 (223239761 / 100000) (44713963 / 20000) 9 (by decide) (by decide) (by decide)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ?_
  rw [ShortRow.boxBase, ShortRow.arcCredit, left1408, right1408]
  decide +kernel

private theorem left1409 :
    midRow22.midSum true 1210 199 = 80767346316811839899371850086783703007236735536 := by
  exact ShortRow.mid_forward left1408 (k := 1408) (by decide) (by decide +kernel)

private theorem right1409 :
    midRow22.midSum false 1410 689 = -12539835761537406712355463038161693039557895576 := by
  exact ShortRow.mid_backward (k := 1409) (i := 689) right1408 (by decide +kernel)

private theorem cell1317326 (hrh : RiemannHypothesis) :
    MassSpan SignedMassAbove ((44713963 / 20000 : ℚ) : ℝ) ((111948673 / 50000 : ℚ) : ℝ) := by
  have h :=
    cut_window 1317326 20 (114774823 / 100000) (1147748231 / 1000000) (704555723 / 50000000)
      (1409111451 / 100000000) (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel)
  have hz : CorrectedBoundary 1317326 (31) :=
    (fixedShort_ticks_07 psiTick_after_06).2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  refine
    mid_row_22_valid.box_span (by decide +kernel) hrh (ShortRow.arc_prefix (mid_22_prefix le_rfl)) h
      hz 1409 198 689 (44713963 / 20000) (111948673 / 50000) 9 (by decide) (by decide) (by decide)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ?_
  rw [ShortRow.boxBase, ShortRow.arcCredit, left1409, right1409]
  decide +kernel

/-- The fixed cuts on row 22 cover the closed interval from
2192.28117 to 2238.97346. Each cut uses its own signed psi bound. -/
theorem fixed_cuts_1266045 (hrh : RiemannHypothesis) :
    MassSpan SignedMassAbove 2192.28117 2238.97346 := by
  have h := cell1266045 hrh
  have h := h.join (cell1268697 hrh)
  have h := h.join (cell1271515 hrh)
  have h := h.join (cell1274607 hrh)
  have h := h.join (cell1277750 hrh)
  have h := h.join (cell1280854 hrh)
  have h := h.join (cell1284045 hrh)
  have h := h.join (cell1287391 hrh)
  have h := h.join (cell1290905 hrh)
  have h := h.join (cell1294599 hrh)
  have h := h.join (cell1298229 hrh)
  have h := h.join (cell1302000 hrh)
  have h := h.join (cell1305772 hrh)
  have h := h.join (cell1309593 hrh)
  have h := h.join (cell1313392 hrh)
  have h := h.join (cell1317326 hrh)
  norm_num only at h ⊢
  exact h

end PseudoPrime.PrimeTestBounds.MillerRabin
