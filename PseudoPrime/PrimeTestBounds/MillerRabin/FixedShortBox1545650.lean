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

/-! # Fixed cuts from 1545650 to 1605584 on row 24 -/

@[expose] public section

namespace PseudoPrime.PrimeTestBounds.MillerRabin

private theorem left1425 :
    midRow24.midSum true 1210 215 = 93429626277728320413929364246514957110896943020 := by
  decide +kernel

private theorem right1425 :
    midRow24.midSum false 1426 673 = -14439309077220531262738031873037425381014966828 := by
  decide +kernel

private theorem cell1545650 (hrh : RiemannHypothesis) :
    MassSpan SignedMassAbove ((120972089 / 50000 : ℚ) : ℝ) ((242186859 / 100000 : ℚ) : ℝ) := by
  have h :=
    cut_window 1545650 21 (124324173 / 100000) (1243241731 / 1000000) (1425095507 / 100000000)
      (178136939 / 12500000) (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel)
  have hz : CorrectedBoundary 1545650 (-13) :=
    (fixedShort_ticks_11 psiTick_after_10).2.2.2.2.2.2.2.2.2.1
  refine
    mid_row_24_valid.box_span (by decide +kernel) hrh (ShortRow.arc_prefix (mid_24_prefix le_rfl)) h
      hz 1425 214 673 (120972089 / 50000) (242186859 / 100000) 9 (by decide) (by decide) (by decide)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ?_
  rw [ShortRow.boxBase, ShortRow.arcCredit, left1425, right1425]
  decide +kernel

private theorem cell1548788 (hrh : RiemannHypothesis) :
    MassSpan SignedMassAbove ((242186859 / 100000 : ℚ) : ℝ) ((242447963 / 100000 : ℚ) : ℝ) := by
  have h :=
    cut_window 1548788 21 (1244503113 / 1000000) (622251557 / 500000) (712649161 / 50000000)
      (1425298327 / 100000000) (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel)
  have hz : CorrectedBoundary 1548788 (-91) :=
    (fixedShort_ticks_11 psiTick_after_10).2.2.2.2.2.2.2.2.2.2.1
  refine
    mid_row_24_valid.box_span (by decide +kernel) hrh (ShortRow.arc_prefix (mid_24_prefix le_rfl)) h
      hz 1425 214 673 (242186859 / 100000) (242447963 / 100000) 9 (by decide) (by decide)
      (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ?_
  rw [ShortRow.boxBase, ShortRow.arcCredit, left1425, right1425]
  decide +kernel

private theorem cell1552168 (hrh : RiemannHypothesis) :
    MassSpan SignedMassAbove ((242447963 / 100000 : ℚ) : ℝ) ((24271189 / 10000 : ℚ) : ℝ) := by
  have h :=
    cut_window 1552168 21 (249172069 / 200000) (622930173 / 500000) (8909477 / 625000)
      (57020653 / 4000000) (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel)
  have hz : CorrectedBoundary 1552168 (-10) :=
    (fixedShort_ticks_11 psiTick_after_10).2.2.2.2.2.2.2.2.2.2.2.1
  refine
    mid_row_24_valid.box_span (by decide +kernel) hrh (ShortRow.arc_prefix (mid_24_prefix le_rfl)) h
      hz 1425 214 673 (242447963 / 100000) (24271189 / 10000) 9 (by decide) (by decide) (by decide)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ?_
  rw [ShortRow.boxBase, ShortRow.arcCredit, left1425, right1425]
  decide +kernel

private theorem cell1555588 (hrh : RiemannHypothesis) :
    MassSpan SignedMassAbove ((24271189 / 10000 : ℚ) : ℝ) ((242988759 / 100000 : ℚ) : ℝ) := by
  have h :=
    cut_window 1555588 21 (249446427 / 200000) (155904017 / 125000) (712868207 / 50000000)
      (1425736419 / 100000000) (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel)
  have hz : CorrectedBoundary 1555588 (-34) :=
    (fixedShort_ticks_11 psiTick_after_10).2.2.2.2.2.2.2.2.2.2.2.2.1
  refine
    mid_row_24_valid.box_span (by decide +kernel) hrh (ShortRow.arc_prefix (mid_24_prefix le_rfl)) h
      hz 1425 214 673 (24271189 / 10000) (242988759 / 100000) 9 (by decide) (by decide) (by decide)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ?_
  rw [ShortRow.boxBase, ShortRow.arcCredit, left1425, right1425]
  decide +kernel

private theorem cell1559179 (hrh : RiemannHypothesis) :
    MassSpan SignedMassAbove ((242988759 / 100000 : ℚ) : ℝ) ((30411381 / 12500 : ℚ) : ℝ) := by
  have h :=
    cut_window 1559179 21 (1248670893 / 1000000) (624335447 / 500000) (1425966993 / 100000000)
      (712983499 / 50000000) (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel)
  have hz : CorrectedBoundary 1559179 (-184) :=
    (fixedShort_ticks_11 psiTick_after_10).2.2.2.2.2.2.2.2.2.2.2.2.2.1
  refine
    mid_row_24_valid.box_span (by decide +kernel) hrh (ShortRow.arc_prefix (mid_24_prefix le_rfl)) h
      hz 1425 214 673 (242988759 / 100000) (30411381 / 12500) 9 (by decide) (by decide) (by decide)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ?_
  rw [ShortRow.boxBase, ShortRow.arcCredit, left1425, right1425]
  decide +kernel

private theorem left1426 :
    midRow24.midSum true 1210 216 = 93895845807896183385402910047270544723922245188 := by
  exact ShortRow.mid_forward left1425 (k := 1425) (by decide) (by decide +kernel)

private theorem right1426 :
    midRow24.midSum false 1427 672 = -14283889329060175444510591732230414301947171900 := by
  exact ShortRow.mid_backward (k := 1426) (i := 672) right1425 (by decide +kernel)

private theorem cell1563106 (hrh : RiemannHypothesis) :
    MassSpan SignedMassAbove ((30411381 / 12500 : ℚ) : ℝ) ((24358389 / 10000 : ℚ) : ℝ) := by
  have h :=
    cut_window 1563106 21 (156280297 / 125000) (1250242377 / 1000000) (71310927 / 5000000)
      (285243709 / 20000000) (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel)
  have hz : CorrectedBoundary 1563106 (20) :=
    (fixedShort_ticks_11 psiTick_after_10).2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  refine
    mid_row_24_valid.box_span (by decide +kernel) hrh (ShortRow.arc_prefix (mid_24_prefix le_rfl)) h
      hz 1426 215 672 (30411381 / 12500) (24358389 / 10000) 9 (by decide) (by decide) (by decide)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ?_
  rw [ShortRow.boxBase, ShortRow.arcCredit, left1426, right1426]
  decide +kernel

private theorem cell1566914 (hrh : RiemannHypothesis) :
    MassSpan SignedMassAbove ((24358389 / 10000 : ℚ) : ℝ) ((243901313 / 100000 : ℚ) : ℝ) := by
  have h :=
    cut_window 1566914 21 (625882177 / 500000) (250352871 / 200000) (1426461861 / 100000000)
      (713230933 / 50000000) (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel)
  have hz : CorrectedBoundary 1566914 (-128) :=
    (fixedShort_ticks_11 psiTick_after_10).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  refine
    mid_row_24_valid.box_span (by decide +kernel) hrh (ShortRow.arc_prefix (mid_24_prefix le_rfl)) h
      hz 1426 215 672 (24358389 / 10000) (243901313 / 100000) 9 (by decide) (by decide) (by decide)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ?_
  rw [ShortRow.boxBase, ShortRow.arcCredit, left1426, right1426]
  decide +kernel

private theorem cell1571047 (hrh : RiemannHypothesis) :
    MassSpan SignedMassAbove ((243901313 / 100000 : ℚ) : ℝ) ((244223373 / 100000 : ℚ) : ℝ) := by
  have h :=
    cut_window 1571047 21 (1253414137 / 1000000) (626707069 / 500000) (1426725281 / 100000000)
      (713362643 / 50000000) (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel)
  have hz : CorrectedBoundary 1571047 (-74) :=
    (fixedShort_ticks_11 psiTick_after_10).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2
  refine
    mid_row_24_valid.box_span (by decide +kernel) hrh (ShortRow.arc_prefix (mid_24_prefix le_rfl)) h
      hz 1426 215 672 (243901313 / 100000) (244223373 / 100000) 9 (by decide) (by decide)
      (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ?_
  rw [ShortRow.boxBase, ShortRow.arcCredit, left1426, right1426]
  decide +kernel

private theorem cell1575246 (hrh : RiemannHypothesis) :
    MassSpan SignedMassAbove ((244223373 / 100000 : ℚ) : ℝ) ((9782091 / 4000 : ℚ) : ℝ) := by
  have h :=
    cut_window 1575246 21 (313772011 / 250000) (251017609 / 200000) (713496099 / 50000000)
      (1426992203 / 100000000) (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel)
  have hz : CorrectedBoundary 1575246 (-48) := (fixedShort_ticks_12 psiTick_after_11).2.1
  refine
    mid_row_24_valid.box_span (by decide +kernel) hrh (ShortRow.arc_prefix (mid_24_prefix le_rfl)) h
      hz 1426 215 672 (244223373 / 100000) (9782091 / 4000) 9 (by decide) (by decide) (by decide)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ?_
  rw [ShortRow.boxBase, ShortRow.arcCredit, left1426, right1426]
  decide +kernel

private theorem left1427 :
    midRow24.midSum true 1210 217 = 94360479603731328546213178151366004159033178836 := by
  exact ShortRow.mid_forward left1426 (k := 1426) (by decide) (by decide +kernel)

private theorem right1427 :
    midRow24.midSum false 1428 671 = -14128998184471078787044523053784113873787316288 := by
  exact ShortRow.mid_backward (k := 1427) (i := 671) right1426 (by decide +kernel)

private theorem cell1579540 (hrh : RiemannHypothesis) :
    MassSpan SignedMassAbove ((9782091 / 4000 : ℚ) : ℝ) ((244880039 / 100000 : ℚ) : ℝ) := by
  have h :=
    cut_window 1579540 21 (1256797517 / 1000000) (628398759 / 500000) (71363221 / 5000000)
      (57090577 / 4000000) (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel)
  have hz : CorrectedBoundary 1579540 (53) := (fixedShort_ticks_12 psiTick_after_11).2.2.1
  refine
    mid_row_24_valid.box_span (by decide +kernel) hrh (ShortRow.arc_prefix (mid_24_prefix le_rfl)) h
      hz 1427 216 671 (9782091 / 4000) (244880039 / 100000) 9 (by decide) (by decide) (by decide)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ?_
  rw [ShortRow.boxBase, ShortRow.arcCredit, left1427, right1427]
  decide +kernel

private theorem cell1583825 (hrh : RiemannHypothesis) :
    MassSpan SignedMassAbove ((244880039 / 100000 : ℚ) : ℝ) ((30651407 / 12500 : ℚ) : ℝ) := by
  have h :=
    cut_window 1583825 21 (314625273 / 250000) (1258501093 / 1000000) (713767667 / 50000000)
      (1427535339 / 100000000) (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel)
  have hz : CorrectedBoundary 1583825 (100) := (fixedShort_ticks_12 psiTick_after_11).2.2.2.1
  refine
    mid_row_24_valid.box_span (by decide +kernel) hrh (ShortRow.arc_prefix (mid_24_prefix le_rfl)) h
      hz 1427 216 671 (244880039 / 100000) (30651407 / 12500) 9 (by decide) (by decide) (by decide)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ?_
  rw [ShortRow.boxBase, ShortRow.arcCredit, left1427, right1427]
  decide +kernel

private theorem cell1588161 (hrh : RiemannHypothesis) :
    MassSpan SignedMassAbove ((30651407 / 12500 : ℚ) : ℝ) ((245542991 / 100000 : ℚ) : ℝ) := by
  have h :=
    cut_window 1588161 21 (1260222599 / 1000000) (6301113 / 5000) (178476091 / 12500000)
      (1427808733 / 100000000) (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel)
  have hz : CorrectedBoundary 1588161 (170) := (fixedShort_ticks_12 psiTick_after_11).2.2.2.2.1
  refine
    mid_row_24_valid.box_span (by decide +kernel) hrh (ShortRow.arc_prefix (mid_24_prefix le_rfl)) h
      hz 1427 216 671 (30651407 / 12500) (245542991 / 100000) 9 (by decide) (by decide) (by decide)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ?_
  rw [ShortRow.boxBase, ShortRow.arcCredit, left1427, right1427]
  decide +kernel

private theorem left1428 :
    midRow24.midSum true 1210 218 = 94823500053363099322707418852735476510204279940 := by
  exact ShortRow.mid_forward left1427 (k := 1427) (by decide) (by decide +kernel)

private theorem right1428 :
    midRow24.midSum false 1429 670 = -13974644847410126799143985007044299412419975296 := by
  exact ShortRow.mid_backward (k := 1428) (i := 670) right1427 (by decide +kernel)

private theorem cell1592510 (hrh : RiemannHypothesis) :
    MassSpan SignedMassAbove ((245542991 / 100000 : ℚ) : ℝ) ((61466861 / 25000 : ℚ) : ℝ) := by
  have h :=
    cut_window 1592510 21 (315486727 / 250000) (1261946909 / 1000000) (89255137 / 6250000)
      (1428082197 / 100000000) (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel)
  have hz : CorrectedBoundary 1592510 (312) := (fixedShort_ticks_12 psiTick_after_11).2.2.2.2.2.1
  refine
    mid_row_24_valid.box_span (by decide +kernel) hrh (ShortRow.arc_prefix (mid_24_prefix le_rfl)) h
      hz 1428 217 670 (245542991 / 100000) (61466861 / 25000) 9 (by decide) (by decide) (by decide)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ?_
  rw [ShortRow.boxBase, ShortRow.arcCredit, left1428, right1428]
  decide +kernel

private theorem cell1596770 (hrh : RiemannHypothesis) :
    MassSpan SignedMassAbove ((61466861 / 25000 : ℚ) : ℝ) ((246206343 / 100000 : ℚ) : ℝ) := by
  have h :=
    cut_window 1596770 21 (1263633649 / 1000000) (25272673 / 20000) (1428349337 / 100000000)
      (714174671 / 50000000) (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel)
  have hz : CorrectedBoundary 1596770 (224) := (fixedShort_ticks_12 psiTick_after_11).2.2.2.2.2.2.1
  refine
    mid_row_24_valid.box_span (by decide +kernel) hrh (ShortRow.arc_prefix (mid_24_prefix le_rfl)) h
      hz 1428 217 670 (61466861 / 25000) (246206343 / 100000) 9 (by decide) (by decide) (by decide)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ?_
  rw [ShortRow.boxBase, ShortRow.arcCredit, left1428, right1428]
  decide +kernel

private theorem cell1601224 (hrh : RiemannHypothesis) :
    MassSpan SignedMassAbove ((246206343 / 100000 : ℚ) : ℝ) ((246537513 / 100000 : ℚ) : ℝ) := by
  have h :=
    cut_window 1601224 21 (3163487 / 2500) (1265394801 / 1000000) (1428627887 / 100000000)
      (357156973 / 25000000) (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel)
  have hz : CorrectedBoundary 1601224 (356) :=
    (fixedShort_ticks_12 psiTick_after_11).2.2.2.2.2.2.2.1
  refine
    mid_row_24_valid.box_span (by decide +kernel) hrh (ShortRow.arc_prefix (mid_24_prefix le_rfl)) h
      hz 1428 217 670 (246206343 / 100000) (246537513 / 100000) 9 (by decide) (by decide)
      (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ?_
  rw [ShortRow.boxBase, ShortRow.arcCredit, left1428, right1428]
  decide +kernel

private theorem cell1605584 (hrh : RiemannHypothesis) :
    MassSpan SignedMassAbove ((246537513 / 100000 : ℚ) : ℝ) ((49380727 / 20000 : ℚ) : ℝ) := by
  have h :=
    cut_window 1605584 21 (1267116411 / 1000000) (316779103 / 250000) (1428899809 / 100000000)
      (714449907 / 50000000) (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel)
  have hz : CorrectedBoundary 1605584 (42) :=
    (fixedShort_ticks_12 psiTick_after_11).2.2.2.2.2.2.2.2.1
  refine
    mid_row_24_valid.box_span (by decide +kernel) hrh (ShortRow.arc_prefix (mid_24_prefix le_rfl)) h
      hz 1428 217 670 (246537513 / 100000) (49380727 / 20000) 9 (by decide) (by decide) (by decide)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ?_
  rw [ShortRow.boxBase, ShortRow.arcCredit, left1428, right1428]
  decide +kernel

/-- The fixed cuts on row 24 cover the closed interval from
2419.44178 to 2469.03635. Each cut uses its own signed psi bound. -/
theorem fixed_cuts_1545650 (hrh : RiemannHypothesis) :
    MassSpan SignedMassAbove 2419.44178 2469.03635 := by
  have h := cell1545650 hrh
  have h := h.join (cell1548788 hrh)
  have h := h.join (cell1552168 hrh)
  have h := h.join (cell1555588 hrh)
  have h := h.join (cell1559179 hrh)
  have h := h.join (cell1563106 hrh)
  have h := h.join (cell1566914 hrh)
  have h := h.join (cell1571047 hrh)
  have h := h.join (cell1575246 hrh)
  have h := h.join (cell1579540 hrh)
  have h := h.join (cell1583825 hrh)
  have h := h.join (cell1588161 hrh)
  have h := h.join (cell1592510 hrh)
  have h := h.join (cell1596770 hrh)
  have h := h.join (cell1601224 hrh)
  have h := h.join (cell1605584 hrh)
  norm_num only at h ⊢
  exact h

end PseudoPrime.PrimeTestBounds.MillerRabin
