/-
Copyright (c) 2026 Mizar. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mizar
-/

module

public import PseudoPrime.PrimeTestBounds.MillerRabin.FixedShortBoxSpan
public import PseudoPrime.PrimeTestBounds.MillerRabin.FixedShortMidStep
public import PseudoPrime.PrimeTestBounds.MillerRabin.FixedShortTickChain
public import PseudoPrime.PrimeTestBounds.MillerRabin.FixedShortMidPrefix12
import all PseudoPrime.PrimeTestBounds.MillerRabin.FixedShortMidRow12

/-! # Fixed cuts from 1119338 to 1144991 on row 20 -/

@[expose] public section

namespace PseudoPrime.PrimeTestBounds.MillerRabin

private theorem left1392 :
    midRow20.midSum true 1210 182 = 68692556430901751172716196799683090629763594236 := by
  decide +kernel

private theorem right1392 :
    midRow20.midSum false 1393 706 = -11017563479756689792175462236809455801658446092 := by
  decide +kernel

private theorem cell1119338 (hrh : RiemannHypothesis) :
    MassSpan SignedMassAbove ((206295421 / 100000 : ℚ) : ℝ) ((206565981 / 100000 : ℚ) : ℝ) := by
  have h :=
    cut_window 1119338 20 (16531058 / 15625) (1057987713 / 1000000) (1392824797 / 100000000)
      (696412401 / 50000000) (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel)
  have hz : CorrectedBoundary 1119338 (-14) :=
    (fixedShort_ticks_03 psiTick_after_02).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  refine
    mid_row_20_valid.box_span (by decide +kernel) hrh (ShortRow.arc_prefix (mid_20_prefix le_rfl)) h
      hz 1392 181 706 (206295421 / 100000) (206565981 / 100000) 9 (by decide) (by decide)
      (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ?_
  rw [ShortRow.boxBase, ShortRow.arcCredit, left1392, right1392]
  decide +kernel

private theorem left1393 :
    midRow20.midSum true 1210 183 = 69064806342675087891004806130567361357659079448 := by
  exact ShortRow.mid_forward left1392 (k := 1392) (by decide) (by decide +kernel)

private theorem right1393 :
    midRow20.midSum false 1394 705 = -10893467131086277415986379615359457760537569056 := by
  exact ShortRow.mid_backward (k := 1393) (i := 705) right1392 (by decide +kernel)

private theorem cell1122315 (hrh : RiemannHypothesis) :
    MassSpan SignedMassAbove ((206565981 / 100000 : ℚ) : ℝ) ((103413413 / 50000 : ℚ) : ℝ) := by
  have h :=
    cut_window 1122315 20 (529696847 / 500000) (211878739 / 200000) (278618081 / 20000000)
      (139309041 / 10000000) (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel)
  have hz : CorrectedBoundary 1122315 (22) :=
    (fixedShort_ticks_03 psiTick_after_02).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2
  refine
    mid_row_20_valid.box_span (by decide +kernel) hrh (ShortRow.arc_prefix (mid_20_prefix le_rfl)) h
      hz 1393 182 705 (206565981 / 100000) (103413413 / 50000) 9 (by decide) (by decide) (by decide)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ?_
  rw [ShortRow.boxBase, ShortRow.arcCredit, left1393, right1393]
  decide +kernel

private theorem cell1125188 (hrh : RiemannHypothesis) :
    MassSpan SignedMassAbove ((103413413 / 50000 : ℚ) : ℝ) ((6470887 / 3125 : ℚ) : ℝ) := by
  have h :=
    cut_window 1125188 20 (132593599 / 125000) (1060748793 / 1000000) (1393346067 / 100000000)
      (174168259 / 12500000) (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel)
  have hz : CorrectedBoundary 1125188 (156) := (fixedShort_ticks_04 psiTick_after_03).2.1
  refine
    mid_row_20_valid.box_span (by decide +kernel) hrh (ShortRow.arc_prefix (mid_20_prefix le_rfl)) h
      hz 1393 182 705 (103413413 / 50000) (6470887 / 3125) 9 (by decide) (by decide) (by decide)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ?_
  rw [ShortRow.boxBase, ShortRow.arcCredit, left1393, right1393]
  decide +kernel

private theorem cell1127852 (hrh : RiemannHypothesis) :
    MassSpan SignedMassAbove ((6470887 / 3125 : ℚ) : ℝ) ((207304819 / 100000 : ℚ) : ℝ) := by
  have h :=
    cut_window 1127852 20 (531001883 / 500000) (1062003767 / 1000000) (1393582547 / 100000000)
      (174197819 / 12500000) (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel)
  have hz : CorrectedBoundary 1127852 (139) := (fixedShort_ticks_04 psiTick_after_03).2.2.1
  refine
    mid_row_20_valid.box_span (by decide +kernel) hrh (ShortRow.arc_prefix (mid_20_prefix le_rfl)) h
      hz 1393 182 705 (6470887 / 3125) (207304819 / 100000) 9 (by decide) (by decide) (by decide)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ?_
  rw [ShortRow.boxBase, ShortRow.arcCredit, left1393, right1393]
  decide +kernel

private theorem cell1130463 (hrh : RiemannHypothesis) :
    MassSpan SignedMassAbove ((207304819 / 100000 : ℚ) : ℝ) ((207539373 / 100000 : ℚ) : ℝ) := by
  have h :=
    cut_window 1130463 20 (212646467 / 200000) (66452021 / 62500) (696906891 / 50000000)
      (1393813787 / 100000000) (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel)
  have hz : CorrectedBoundary 1130463 (84) := (fixedShort_ticks_04 psiTick_after_03).2.2.2.1
  refine
    mid_row_20_valid.box_span (by decide +kernel) hrh (ShortRow.arc_prefix (mid_20_prefix le_rfl)) h
      hz 1393 182 705 (207304819 / 100000) (207539373 / 100000) 9 (by decide) (by decide)
      (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ?_
  rw [ShortRow.boxBase, ShortRow.arcCredit, left1393, right1393]
  decide +kernel

private theorem left1394 :
    midRow20.midSum true 1210 184 = 69435601402778625133883512496832667400363324544 := by
  exact ShortRow.mid_forward left1393 (k := 1393) (by decide) (by decide +kernel)

private theorem right1394 :
    midRow20.midSum false 1395 704 = -10769855539510458785693355252948736654210028268 := by
  exact ShortRow.mid_backward (k := 1394) (i := 704) right1393 (by decide +kernel)

private theorem cell1133056 (hrh : RiemannHypothesis) :
    MassSpan SignedMassAbove ((207539373 / 100000 : ℚ) : ℝ) ((207774921 / 100000 : ℚ) : ℝ) := by
  have h :=
    cut_window 1133056 20 (133056379 / 125000) (1064451033 / 1000000) (697021447 / 50000000)
      (1394042899 / 100000000) (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel)
  have hz : CorrectedBoundary 1133056 (-7) := (fixedShort_ticks_04 psiTick_after_03).2.2.2.2.1
  refine
    mid_row_20_valid.box_span (by decide +kernel) hrh (ShortRow.arc_prefix (mid_20_prefix le_rfl)) h
      hz 1394 183 704 (207539373 / 100000) (207774921 / 100000) 9 (by decide) (by decide)
      (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ?_
  rw [ShortRow.boxBase, ShortRow.arcCredit, left1394, right1394]
  decide +kernel

private theorem cell1135663 (hrh : RiemannHypothesis) :
    MassSpan SignedMassAbove ((207774921 / 100000 : ℚ) : ℝ) ((41601003 / 20000 : ℚ) : ℝ) := by
  have h :=
    cut_window 1135663 20 (1065674903 / 1000000) (133209363 / 125000) (278854543 / 20000000)
      (17428409 / 1250000) (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel)
  have hz : CorrectedBoundary 1135663 (-34) := (fixedShort_ticks_04 psiTick_after_03).2.2.2.2.2.1
  refine
    mid_row_20_valid.box_span (by decide +kernel) hrh (ShortRow.arc_prefix (mid_20_prefix le_rfl)) h
      hz 1394 183 704 (207774921 / 100000) (41601003 / 20000) 9 (by decide) (by decide) (by decide)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ?_
  rw [ShortRow.boxBase, ShortRow.arcCredit, left1394, right1394]
  decide +kernel

private theorem cell1138212 (hrh : RiemannHypothesis) :
    MassSpan SignedMassAbove ((41601003 / 20000 : ℚ) : ℝ) ((104111097 / 50000 : ℚ) : ℝ) := by
  have h :=
    cut_window 1138212 20 (266717547 / 250000) (1066870189 / 1000000) (697248457 / 50000000)
      (1394496919 / 100000000) (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel)
  have hz : CorrectedBoundary 1138212 (16) := (fixedShort_ticks_04 psiTick_after_03).2.2.2.2.2.2.1
  refine
    mid_row_20_valid.box_span (by decide +kernel) hrh (ShortRow.arc_prefix (mid_20_prefix le_rfl)) h
      hz 1394 183 704 (41601003 / 20000) (104111097 / 50000) 9 (by decide) (by decide) (by decide)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ?_
  rw [ShortRow.boxBase, ShortRow.arcCredit, left1394, right1394]
  decide +kernel

private theorem cell1140621 (hrh : RiemannHypothesis) :
    MassSpan SignedMassAbove ((104111097 / 50000 : ℚ) : ℝ) ((208424259 / 100000 : ℚ) : ℝ) := by
  have h :=
    cut_window 1140621 20 (213599719 / 200000) (266999649 / 250000) (697354169 / 50000000)
      (1394708343 / 100000000) (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel)
  have hz : CorrectedBoundary 1140621 (91) := (fixedShort_ticks_04 psiTick_after_03).2.2.2.2.2.2.2.1
  refine
    mid_row_20_valid.box_span (by decide +kernel) hrh (ShortRow.arc_prefix (mid_20_prefix le_rfl)) h
      hz 1394 183 704 (104111097 / 50000) (208424259 / 100000) 9 (by decide) (by decide) (by decide)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ?_
  rw [ShortRow.boxBase, ShortRow.arcCredit, left1394, right1394]
  decide +kernel

private theorem cell1142865 (hrh : RiemannHypothesis) :
    MassSpan SignedMassAbove ((208424259 / 100000 : ℚ) : ℝ) ((208615543 / 100000 : ℚ) : ℝ) := by
  have h :=
    cut_window 1142865 20 (534524321 / 500000) (1069048643 / 1000000) (17436311 / 1250000)
      (278980977 / 20000000) (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel)
  have hz : CorrectedBoundary 1142865 (122) :=
    (fixedShort_ticks_04 psiTick_after_03).2.2.2.2.2.2.2.2.1
  refine
    mid_row_20_valid.box_span (by decide +kernel) hrh (ShortRow.arc_prefix (mid_20_prefix le_rfl)) h
      hz 1394 183 704 (208424259 / 100000) (208615543 / 100000) 9 (by decide) (by decide)
      (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ?_
  rw [ShortRow.boxBase, ShortRow.arcCredit, left1394, right1394]
  decide +kernel

private theorem left1395 :
    midRow20.midSum true 1210 185 = 69804916290213140246658444120837155746303911152 := by
  exact ShortRow.mid_forward left1394 (k := 1394) (by decide) (by decide +kernel)

private theorem right1395 :
    midRow20.midSum false 1396 703 = -10646737359867023954909444592866195449622547024 := by
  exact ShortRow.mid_backward (k := 1395) (i := 703) right1394 (by decide +kernel)

private theorem cell1144991 (hrh : RiemannHypothesis) :
    MassSpan SignedMassAbove ((208615543 / 100000 : ℚ) : ℝ) ((208796107 / 100000 : ℚ) : ℝ) := by
  have h :=
    cut_window 1144991 20 (535021261 / 500000) (1070042523 / 1000000) (1395090731 / 100000000)
      (87193171 / 6250000) (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel)
  have hz : CorrectedBoundary 1144991 (153) :=
    (fixedShort_ticks_04 psiTick_after_03).2.2.2.2.2.2.2.2.2.1
  refine
    mid_row_20_valid.box_span (by decide +kernel) hrh (ShortRow.arc_prefix (mid_20_prefix le_rfl)) h
      hz 1395 184 703 (208615543 / 100000) (208796107 / 100000) 9 (by decide) (by decide)
      (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ?_
  rw [ShortRow.boxBase, ShortRow.arcCredit, left1395, right1395]
  decide +kernel

/-- The fixed cuts on row 20 cover the closed interval from
2062.95421 to 2087.96107. Each cut uses its own signed psi bound. -/
theorem fixed_cuts_1119338 (hrh : RiemannHypothesis) :
    MassSpan SignedMassAbove 2062.95421 2087.96107 := by
  have h := cell1119338 hrh
  have h := h.join (cell1122315 hrh)
  have h := h.join (cell1125188 hrh)
  have h := h.join (cell1127852 hrh)
  have h := h.join (cell1130463 hrh)
  have h := h.join (cell1133056 hrh)
  have h := h.join (cell1135663 hrh)
  have h := h.join (cell1138212 hrh)
  have h := h.join (cell1140621 hrh)
  have h := h.join (cell1142865 hrh)
  have h := h.join (cell1144991 hrh)
  norm_num only at h ⊢
  exact h

end PseudoPrime.PrimeTestBounds.MillerRabin
