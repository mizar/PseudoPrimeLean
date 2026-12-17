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

/-! # Fixed cuts from 1147000 to 1190368 on row 21 -/

@[expose] public section

namespace PseudoPrime.PrimeTestBounds.MillerRabin

private theorem left1395 :
    midRow21.midSum true 1210 185 = 72423046516880659928284840120599472467018780020 := by
  decide +kernel

private theorem right1395 :
    midRow21.midSum false 1396 703 = -12502373753486910031260607609336560475915745140 := by
  decide +kernel

private theorem cell1147000 (hrh : RiemannHypothesis) :
    MassSpan SignedMassAbove ((208796107 / 100000 : ℚ) : ℝ) ((52244027 / 25000 : ℚ) : ℝ) := by
  have h :=
    cut_window 1147000 20 (535490429 / 500000) (1070980859 / 1000000) (1395266037 / 100000000)
      (697633021 / 50000000) (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel)
  have hz : CorrectedBoundary 1147000 (231) :=
    (fixedShort_ticks_04 psiTick_after_03).2.2.2.2.2.2.2.2.2.2.1
  refine
    mid_row_21_valid.box_span (by decide +kernel) hrh (ShortRow.arc_prefix (mid_21_prefix le_rfl)) h
      hz 1395 184 703 (208796107 / 100000) (52244027 / 25000) 9 (by decide) (by decide) (by decide)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ?_
  rw [ShortRow.boxBase, ShortRow.arcCredit, left1395, right1395]
  decide +kernel

private theorem cell1149004 (hrh : RiemannHypothesis) :
    MassSpan SignedMassAbove ((52244027 / 25000 : ℚ) : ℝ) ((26144889 / 12500 : ℚ) : ℝ) := by
  have h :=
    cut_window 1149004 20 (1071916041 / 1000000) (535958021 / 500000) (1395440601 / 100000000)
      (697720303 / 50000000) (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel)
  have hz : CorrectedBoundary 1149004 (278) :=
    (fixedShort_ticks_04 psiTick_after_03).2.2.2.2.2.2.2.2.2.2.2.1
  refine
    mid_row_21_valid.box_span (by decide +kernel) hrh (ShortRow.arc_prefix (mid_21_prefix le_rfl)) h
      hz 1395 184 703 (52244027 / 25000) (26144889 / 12500) 9 (by decide) (by decide) (by decide)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ?_
  rw [ShortRow.boxBase, ShortRow.arcCredit, left1395, right1395]
  decide +kernel

private theorem cell1151043 (hrh : RiemannHypothesis) :
    MassSpan SignedMassAbove ((26144889 / 12500 : ℚ) : ℝ) ((209356077 / 100000 : ℚ) : ℝ) := by
  have h :=
    cut_window 1151043 20 (6705417 / 6250) (1072866721 / 1000000) (697808951 / 50000000)
      (1395617907 / 100000000) (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel)
  have hz : CorrectedBoundary 1151043 (214) :=
    (fixedShort_ticks_04 psiTick_after_03).2.2.2.2.2.2.2.2.2.2.2.2.1
  refine
    mid_row_21_valid.box_span (by decide +kernel) hrh (ShortRow.arc_prefix (mid_21_prefix le_rfl)) h
      hz 1395 184 703 (26144889 / 12500) (209356077 / 100000) 9 (by decide) (by decide) (by decide)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ?_
  rw [ShortRow.boxBase, ShortRow.arcCredit, left1395, right1395]
  decide +kernel

private theorem cell1153240 (hrh : RiemannHypothesis) :
    MassSpan SignedMassAbove ((209356077 / 100000 : ℚ) : ℝ) ((6548884 / 3125 : ℚ) : ℝ) := by
  have h :=
    cut_window 1153240 20 (268472531 / 250000) (8591121 / 8000) (1395808591 / 100000000)
      (348952149 / 25000000) (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel)
  have hz : CorrectedBoundary 1153240 (180) :=
    (fixedShort_ticks_04 psiTick_after_03).2.2.2.2.2.2.2.2.2.2.2.2.2.1
  refine
    mid_row_21_valid.box_span (by decide +kernel) hrh (ShortRow.arc_prefix (mid_21_prefix le_rfl)) h
      hz 1395 184 703 (209356077 / 100000) (6548884 / 3125) 9 (by decide) (by decide) (by decide)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ?_
  rw [ShortRow.boxBase, ShortRow.arcCredit, left1395, right1395]
  decide +kernel

private theorem left1396 :
    midRow21.midSum true 1210 186 = 72824647193589339628456783945106809510218961720 := by
  exact ShortRow.mid_forward left1395 (k := 1395) (by decide) (by decide +kernel)

private theorem right1396 :
    midRow21.midSum false 1397 702 = -12368493656086950853624911294705025136708184580 := by
  exact ShortRow.mid_backward (k := 1396) (i := 702) right1395 (by decide +kernel)

private theorem cell1155565 (hrh : RiemannHypothesis) :
    MassSpan SignedMassAbove ((6548884 / 3125 : ℚ) : ℝ) ((209766771 / 100000 : ℚ) : ℝ) := by
  have h :=
    cut_window 1155565 20 (268743023 / 250000) (1074972093 / 1000000) (1396009993 / 100000000)
      (698004999 / 50000000) (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel)
  have hz : CorrectedBoundary 1155565 (317) :=
    (fixedShort_ticks_04 psiTick_after_03).2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  refine
    mid_row_21_valid.box_span (by decide +kernel) hrh (ShortRow.arc_prefix (mid_21_prefix le_rfl)) h
      hz 1396 185 702 (6548884 / 3125) (209766771 / 100000) 9 (by decide) (by decide) (by decide)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ?_
  rw [ShortRow.boxBase, ShortRow.arcCredit, left1396, right1396]
  decide +kernel

private theorem cell1157828 (hrh : RiemannHypothesis) :
    MassSpan SignedMassAbove ((209766771 / 100000 : ℚ) : ℝ) ((104997939 / 50000 : ℚ) : ℝ) := by
  have h :=
    cut_window 1157828 20 (1076024163 / 1000000) (269006041 / 250000) (1396205637 / 100000000)
      (698102821 / 50000000) (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel)
  have hz : CorrectedBoundary 1157828 (124) :=
    (fixedShort_ticks_04 psiTick_after_03).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  refine
    mid_row_21_valid.box_span (by decide +kernel) hrh (ShortRow.arc_prefix (mid_21_prefix le_rfl)) h
      hz 1396 185 702 (209766771 / 100000) (104997939 / 50000) 9 (by decide) (by decide) (by decide)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ?_
  rw [ShortRow.boxBase, ShortRow.arcCredit, left1396, right1396]
  decide +kernel

private theorem cell1160391 (hrh : RiemannHypothesis) :
    MassSpan SignedMassAbove ((104997939 / 50000 : ℚ) : ℝ) ((105116741 / 50000 : ℚ) : ℝ) := by
  have h :=
    cut_window 1160391 20 (1077214463 / 1000000) (16831476 / 15625) (279285351 / 20000000)
      (34910669 / 2500000) (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel)
  have hz : CorrectedBoundary 1160391 (118) :=
    (fixedShort_ticks_04 psiTick_after_03).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2
  refine
    mid_row_21_valid.box_span (by decide +kernel) hrh (ShortRow.arc_prefix (mid_21_prefix le_rfl)) h
      hz 1396 185 702 (104997939 / 50000) (105116741 / 50000) 9 (by decide) (by decide) (by decide)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ?_
  rw [ShortRow.boxBase, ShortRow.arcCredit, left1396, right1396]
  decide +kernel

private theorem cell1163052 (hrh : RiemannHypothesis) :
    MassSpan SignedMassAbove ((105116741 / 50000 : ℚ) : ℝ) ((105250623 / 50000 : ℚ) : ℝ) := by
  have h :=
    cut_window 1163052 20 (539224443 / 500000) (1078448887 / 1000000) (349163953 / 25000000)
      (1396655817 / 100000000) (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel)
  have hz : CorrectedBoundary 1163052 (-108) := (fixedShort_ticks_05 psiTick_after_04).2.1
  refine
    mid_row_21_valid.box_span (by decide +kernel) hrh (ShortRow.arc_prefix (mid_21_prefix le_rfl)) h
      hz 1396 185 702 (105116741 / 50000) (105250623 / 50000) 9 (by decide) (by decide) (by decide)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ?_
  rw [ShortRow.boxBase, ShortRow.arcCredit, left1396, right1396]
  decide +kernel

private theorem cell1166055 (hrh : RiemannHypothesis) :
    MassSpan SignedMassAbove ((105250623 / 50000 : ℚ) : ℝ) ((210784887 / 100000 : ℚ) : ℝ) := by
  have h :=
    cut_window 1166055 20 (215968053 / 200000) (539920133 / 500000) (1396913679 / 100000000)
      (349228421 / 25000000) (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel)
  have hz : CorrectedBoundary 1166055 (-186) := (fixedShort_ticks_05 psiTick_after_04).2.2.1
  refine
    mid_row_21_valid.box_span (by decide +kernel) hrh (ShortRow.arc_prefix (mid_21_prefix le_rfl)) h
      hz 1396 185 702 (105250623 / 50000) (210784887 / 100000) 9 (by decide) (by decide) (by decide)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ?_
  rw [ShortRow.boxBase, ShortRow.arcCredit, left1396, right1396]
  decide +kernel

private theorem left1397 :
    midRow21.midSum true 1210 187 = 73224896369620347087694875488300371897389281704 := by
  exact ShortRow.mid_forward left1396 (k := 1396) (by decide) (by decide +kernel)

private theorem right1397 :
    midRow21.midSum false 1398 701 = -12235064084284847052621490044002397754431110360 := by
  exact ShortRow.mid_backward (k := 1397) (i := 701) right1396 (by decide +kernel)

private theorem cell1169240 (hrh : RiemannHypothesis) :
    MassSpan SignedMassAbove ((210784887 / 100000 : ℚ) : ℝ) ((42214261 / 20000 : ℚ) : ℝ) := by
  have h :=
    cut_window 1169240 20 (216262803 / 200000) (33791063 / 31250) (27943729 / 2000000)
      (279437291 / 20000000) (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel)
  have hz : CorrectedBoundary 1169240 (-134) := (fixedShort_ticks_05 psiTick_after_04).2.2.2.1
  refine
    mid_row_21_valid.box_span (by decide +kernel) hrh (ShortRow.arc_prefix (mid_21_prefix le_rfl)) h
      hz 1397 186 701 (210784887 / 100000) (42214261 / 20000) 9 (by decide) (by decide) (by decide)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ?_
  rw [ShortRow.boxBase, ShortRow.arcCredit, left1397, right1397]
  decide +kernel

private theorem cell1172461 (hrh : RiemannHypothesis) :
    MassSpan SignedMassAbove ((42214261 / 20000 : ℚ) : ℝ) ((211365709 / 100000 : ℚ) : ℝ) := by
  have h :=
    cut_window 1172461 20 (541401191 / 500000) (1082802383 / 1000000) (1397461549 / 100000000)
      (698730777 / 50000000) (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel)
  have hz : CorrectedBoundary 1172461 (-140) := (fixedShort_ticks_05 psiTick_after_04).2.2.2.2.1
  refine
    mid_row_21_valid.box_span (by decide +kernel) hrh (ShortRow.arc_prefix (mid_21_prefix le_rfl)) h
      hz 1397 186 701 (42214261 / 20000) (211365709 / 100000) 9 (by decide) (by decide) (by decide)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ?_
  rw [ShortRow.boxBase, ShortRow.arcCredit, left1397, right1397]
  decide +kernel

private theorem cell1175776 (hrh : RiemannHypothesis) :
    MassSpan SignedMassAbove ((211365709 / 100000 : ℚ) : ℝ) ((211659097 / 100000 : ℚ) : ℝ) := by
  have h :=
    cut_window 1175776 20 (271083013 / 250000) (1084332053 / 1000000) (1397743889 / 100000000)
      (698871947 / 50000000) (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel)
  have hz : CorrectedBoundary 1175776 (-60) := (fixedShort_ticks_05 psiTick_after_04).2.2.2.2.2.1
  refine
    mid_row_21_valid.box_span (by decide +kernel) hrh (ShortRow.arc_prefix (mid_21_prefix le_rfl)) h
      hz 1397 186 701 (211365709 / 100000) (211659097 / 100000) 9 (by decide) (by decide)
      (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ?_
  rw [ShortRow.boxBase, ShortRow.arcCredit, left1397, right1397]
  decide +kernel

private theorem left1398 :
    midRow21.midSum true 1210 188 = 73623770404880063116196648656844319217691812480 := by
  exact ShortRow.mid_forward left1397 (k := 1397) (by decide) (by decide +kernel)

private theorem right1398 :
    midRow21.midSum false 1399 700 = -12102092918111805013175824161553902974445991968 := by
  exact ShortRow.mid_backward (k := 1398) (i := 700) right1397 (by decide +kernel)

private theorem cell1179084 (hrh : RiemannHypothesis) :
    MassSpan SignedMassAbove ((211659097 / 100000 : ℚ) : ℝ) ((105985863 / 50000 : ℚ) : ℝ) := by
  have h :=
    cut_window 1179084 20 (135732043 / 125000) (217171269 / 200000) (34950621 / 2500000)
      (279604969 / 20000000) (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel)
  have hz : CorrectedBoundary 1179084 (-194) := (fixedShort_ticks_05 psiTick_after_04).2.2.2.2.2.2.1
  refine
    mid_row_21_valid.box_span (by decide +kernel) hrh (ShortRow.arc_prefix (mid_21_prefix le_rfl)) h
      hz 1398 187 700 (211659097 / 100000) (105985863 / 50000) 9 (by decide) (by decide) (by decide)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ?_
  rw [ShortRow.boxBase, ShortRow.arcCredit, left1398, right1398]
  decide +kernel

private theorem cell1182615 (hrh : RiemannHypothesis) :
    MassSpan SignedMassAbove ((105985863 / 50000 : ℚ) : ℝ) ((212306393 / 100000 : ℚ) : ℝ) := by
  have h :=
    cut_window 1182615 20 (543740517 / 500000) (217496207 / 200000) (699161931 / 50000000)
      (1398323867 / 100000000) (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel)
  have hz : CorrectedBoundary 1182615 (-360) :=
    (fixedShort_ticks_05 psiTick_after_04).2.2.2.2.2.2.2.1
  refine
    mid_row_21_valid.box_span (by decide +kernel) hrh (ShortRow.arc_prefix (mid_21_prefix le_rfl)) h
      hz 1398 187 700 (105985863 / 50000) (212306393 / 100000) 9 (by decide) (by decide) (by decide)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ?_
  rw [ShortRow.boxBase, ShortRow.arcCredit, left1398, right1398]
  decide +kernel

private theorem cell1186400 (hrh : RiemannHypothesis) :
    MassSpan SignedMassAbove ((212306393 / 100000 : ℚ) : ℝ) ((212656699 / 100000 : ℚ) : ℝ) := by
  have h :=
    cut_window 1186400 20 (17019061 / 15625) (217843981 / 200000) (349660851 / 25000000)
      (1398643409 / 100000000) (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel)
  have hz : CorrectedBoundary 1186400 (-467) :=
    (fixedShort_ticks_05 psiTick_after_04).2.2.2.2.2.2.2.2.1
  refine
    mid_row_21_valid.box_span (by decide +kernel) hrh (ShortRow.arc_prefix (mid_21_prefix le_rfl)) h
      hz 1398 187 700 (212306393 / 100000) (212656699 / 100000) 9 (by decide) (by decide)
      (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ?_
  rw [ShortRow.boxBase, ShortRow.arcCredit, left1398, right1398]
  decide +kernel

private theorem cell1190368 (hrh : RiemannHypothesis) :
    MassSpan SignedMassAbove ((212656699 / 100000 : ℚ) : ℝ) ((6656597 / 3125 : ℚ) : ℝ) := by
  have h :=
    cut_window 1190368 20 (109103987 / 100000) (1091039871 / 1000000) (174872163 / 12500000)
      (1398977309 / 100000000) (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel)
  have hz : CorrectedBoundary 1190368 (-464) :=
    (fixedShort_ticks_05 psiTick_after_04).2.2.2.2.2.2.2.2.2.1
  refine
    mid_row_21_valid.box_span (by decide +kernel) hrh (ShortRow.arc_prefix (mid_21_prefix le_rfl)) h
      hz 1398 187 700 (212656699 / 100000) (6656597 / 3125) 9 (by decide) (by decide) (by decide)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ?_
  rw [ShortRow.boxBase, ShortRow.arcCredit, left1398, right1398]
  decide +kernel

/-- The fixed cuts on row 21 cover the closed interval from
2087.96107 to 2130.11104. Each cut uses its own signed psi bound. -/
theorem fixed_cuts_1147000 (hrh : RiemannHypothesis) :
    MassSpan SignedMassAbove 2087.96107 2130.11104 := by
  have h := cell1147000 hrh
  have h := h.join (cell1149004 hrh)
  have h := h.join (cell1151043 hrh)
  have h := h.join (cell1153240 hrh)
  have h := h.join (cell1155565 hrh)
  have h := h.join (cell1157828 hrh)
  have h := h.join (cell1160391 hrh)
  have h := h.join (cell1163052 hrh)
  have h := h.join (cell1166055 hrh)
  have h := h.join (cell1169240 hrh)
  have h := h.join (cell1172461 hrh)
  have h := h.join (cell1175776 hrh)
  have h := h.join (cell1179084 hrh)
  have h := h.join (cell1182615 hrh)
  have h := h.join (cell1186400 hrh)
  have h := h.join (cell1190368 hrh)
  norm_num only at h ⊢
  exact h

end PseudoPrime.PrimeTestBounds.MillerRabin
