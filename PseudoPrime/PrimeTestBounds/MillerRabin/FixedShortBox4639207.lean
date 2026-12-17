/-
Copyright (c) 2026 Mizar. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mizar
-/

module

public import PseudoPrime.PrimeTestBounds.MillerRabin.FixedShortBoxSpan
public import PseudoPrime.PrimeTestBounds.MillerRabin.FixedShortMidStep
public import PseudoPrime.PrimeTestBounds.MillerRabin.FixedShortTickChain
public import PseudoPrime.PrimeTestBounds.MillerRabin.FixedShortMidPrefix33
import all PseudoPrime.PrimeTestBounds.MillerRabin.FixedShortMidRow33

/-! # Fixed cuts from 4639207 to 4836374 on row 35 -/

@[expose] public section

namespace PseudoPrime.PrimeTestBounds.MillerRabin

private theorem left1535 :
    midRow35.midSum true 1210 325 = 72450308066876494863416136444893819291509276808 := by
  decide +kernel

private theorem right1535 :
    midRow35.midSum false 1536 563 = -8912565012808083888929104126833731984363944808 := by
  decide +kernel

private theorem cell4639207 (hrh : RiemannHypothesis) :
    MassSpan SignedMassAbove ((52132367 / 12500 : ℚ) : ℝ) ((13048507 / 3125 : ℚ) : ℝ) := by
  have h :=
    cut_window 4639207 22 (538470461 / 250000) (430776369 / 200000) (767502699 / 50000000)
      (1535005403 / 100000000) (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel)
  have hz : CorrectedBoundary 4639207 (75) :=
    (fixedShort_ticks_35 psiTick_after_34).2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  refine
    mid_row_35_valid.box_span (by decide +kernel) hrh (ShortRow.arc_prefix (mid_35_prefix le_rfl)) h
      hz 1535 324 563 (52132367 / 12500) (13048507 / 3125) 10 (by decide) (by decide) (by decide)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ?_
  rw [ShortRow.boxBase, ShortRow.arcCredit, left1535, right1535]
  decide +kernel

private theorem cell4650268 (hrh : RiemannHypothesis) :
    MassSpan SignedMassAbove ((13048507 / 3125 : ℚ) : ℝ) ((418070043 / 100000 : ℚ) : ℝ) := by
  have h :=
    cut_window 4650268 22 (431289601 / 200000) (1078224003 / 500000) (1535243539 / 100000000)
      (191905443 / 12500000) (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel)
  have hz : CorrectedBoundary 4650268 (50) :=
    (fixedShort_ticks_35 psiTick_after_34).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  refine
    mid_row_35_valid.box_span (by decide +kernel) hrh (ShortRow.arc_prefix (mid_35_prefix le_rfl)) h
      hz 1535 324 563 (13048507 / 3125) (418070043 / 100000) 10 (by decide) (by decide) (by decide)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ?_
  rw [ShortRow.boxBase, ShortRow.arcCredit, left1535, right1535]
  decide +kernel

private theorem cell4661893 (hrh : RiemannHypothesis) :
    MassSpan SignedMassAbove ((418070043 / 100000 : ℚ) : ℝ) ((1674363 / 400 : ℚ) : ℝ) := by
  have h :=
    cut_window 4661893 22 (2159141727 / 1000000) (67473179 / 31250) (383873303 / 25000000)
      (1535493217 / 100000000) (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel)
  have hz : CorrectedBoundary 4661893 (241) :=
    (fixedShort_ticks_35 psiTick_after_34).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2
  refine
    mid_row_35_valid.box_span (by decide +kernel) hrh (ShortRow.arc_prefix (mid_35_prefix le_rfl)) h
      hz 1535 324 563 (418070043 / 100000) (1674363 / 400) 10 (by decide) (by decide) (by decide)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ?_
  rw [ShortRow.boxBase, ShortRow.arcCredit, left1535, right1535]
  decide +kernel

private theorem cell4673598 (hrh : RiemannHypothesis) :
    MassSpan SignedMassAbove ((1674363 / 400 : ℚ) : ℝ) ((419138411 / 100000 : ℚ) : ℝ) := by
  have h :=
    cut_window 4673598 22 (540462649 / 250000) (2161850597 / 1000000) (191967997 / 12500000)
      (1535743981 / 100000000) (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel)
  have hz : CorrectedBoundary 4673598 (182) := (fixedShort_ticks_36 psiTick_after_35).2.1
  refine
    mid_row_35_valid.box_span (by decide +kernel) hrh (ShortRow.arc_prefix (mid_35_prefix le_rfl)) h
      hz 1535 324 563 (1674363 / 400) (419138411 / 100000) 10 (by decide) (by decide) (by decide)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ?_
  rw [ShortRow.boxBase, ShortRow.arcCredit, left1535, right1535]
  decide +kernel

private theorem left1536 :
    midRow35.midSum true 1210 326 = 72741051953120310667990572357791708153908422464 := by
  exact ShortRow.mid_forward left1535 (k := 1535) (by decide) (by decide +kernel)

private theorem right1536 :
    midRow35.midSum false 1537 562 = -8815644976238925180724868280167970046481045252 := by
  exact ShortRow.mid_backward (k := 1536) (i := 562) right1535 (by decide +kernel)

private theorem cell4685924 (hrh : RiemannHypothesis) :
    MassSpan SignedMassAbove ((419138411 / 100000 : ℚ) : ℝ) ((419727733 / 100000 : ℚ) : ℝ) := by
  have h :=
    cut_window 4685924 22 (2164699517 / 1000000) (1082349759 / 500000) (307201473 / 20000000)
      (153600737 / 10000000) (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel)
  have hz : CorrectedBoundary 4685924 (-27) := (fixedShort_ticks_36 psiTick_after_35).2.2.1
  refine
    mid_row_35_valid.box_span (by decide +kernel) hrh (ShortRow.arc_prefix (mid_35_prefix le_rfl)) h
      hz 1536 325 562 (419138411 / 100000) (419727733 / 100000) 10 (by decide) (by decide)
      (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ?_
  rw [ShortRow.boxBase, ShortRow.arcCredit, left1536, right1536]
  decide +kernel

private theorem cell4699206 (hrh : RiemannHypothesis) :
    MassSpan SignedMassAbove ((419727733 / 100000 : ℚ) : ℝ) ((420341861 / 100000 : ℚ) : ℝ) := by
  have h :=
    cut_window 4699206 22 (270970651 / 125000) (2167765209 / 1000000) (1536290409 / 100000000)
      (768145207 / 50000000) (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel)
  have hz : CorrectedBoundary 4699206 (-65) := (fixedShort_ticks_36 psiTick_after_35).2.2.2.1
  refine
    mid_row_35_valid.box_span (by decide +kernel) hrh (ShortRow.arc_prefix (mid_35_prefix le_rfl)) h
      hz 1536 325 562 (419727733 / 100000) (420341861 / 100000) 10 (by decide) (by decide)
      (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ?_
  rw [ShortRow.boxBase, ShortRow.arcCredit, left1536, right1536]
  decide +kernel

private theorem cell4713068 (hrh : RiemannHypothesis) :
    MassSpan SignedMassAbove ((420341861 / 100000 : ℚ) : ℝ) ((52620809 / 12500 : ℚ) : ℝ) := by
  have h :=
    cut_window 4713068 22 (542740039 / 250000) (2170960157 / 1000000) (1536584961 / 100000000)
      (768292483 / 50000000) (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel)
  have hz : CorrectedBoundary 4713068 (35) := (fixedShort_ticks_36 psiTick_after_35).2.2.2.2.1
  refine
    mid_row_35_valid.box_span (by decide +kernel) hrh (ShortRow.arc_prefix (mid_35_prefix le_rfl)) h
      hz 1536 325 562 (420341861 / 100000) (52620809 / 12500) 10 (by decide) (by decide) (by decide)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ?_
  rw [ShortRow.boxBase, ShortRow.arcCredit, left1536, right1536]
  decide +kernel

private theorem cell4727187 (hrh : RiemannHypothesis) :
    MassSpan SignedMassAbove ((52620809 / 12500 : ℚ) : ℝ) ((421606851 / 100000 : ℚ) : ℝ) := by
  have h :=
    cut_window 4727187 22 (2174209511 / 1000000) (271776189 / 125000) (384221021 / 25000000)
      (1536884089 / 100000000) (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel)
  have hz : CorrectedBoundary 4727187 (69) := (fixedShort_ticks_36 psiTick_after_35).2.2.2.2.2.1
  refine
    mid_row_35_valid.box_span (by decide +kernel) hrh (ShortRow.arc_prefix (mid_35_prefix le_rfl)) h
      hz 1536 325 562 (52620809 / 12500) (421606851 / 100000) 10 (by decide) (by decide) (by decide)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ?_
  rw [ShortRow.boxBase, ShortRow.arcCredit, left1536, right1536]
  decide +kernel

private theorem left1537 :
    midRow35.midSum true 1210 327 = 73030788310951989553147179470130832856936769576 := by
  exact ShortRow.mid_forward left1536 (k := 1536) (by decide) (by decide +kernel)

private theorem right1537 :
    midRow35.midSum false 1538 561 = -8719061405840921294662825276802170286600671020 := by
  exact ShortRow.mid_backward (k := 1537) (i := 561) right1536 (by decide +kernel)

private theorem cell4741684 (hrh : RiemannHypothesis) :
    MassSpan SignedMassAbove ((421606851 / 100000 : ℚ) : ℝ) ((211137743 / 50000 : ℚ) : ℝ) := by
  have h :=
    cut_window 4741684 22 (1088770407 / 500000) (435508163 / 200000) (96074393 / 6250000)
      (1537190293 / 100000000) (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel)
  have hz : CorrectedBoundary 4741684 (-36) := (fixedShort_ticks_36 psiTick_after_35).2.2.2.2.2.2.1
  refine
    mid_row_35_valid.box_span (by decide +kernel) hrh (ShortRow.arc_prefix (mid_35_prefix le_rfl)) h
      hz 1537 326 561 (421606851 / 100000) (211137743 / 50000) 10 (by decide) (by decide)
      (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ?_
  rw [ShortRow.boxBase, ShortRow.arcCredit, left1537, right1537]
  decide +kernel

private theorem cell4756845 (hrh : RiemannHypothesis) :
    MassSpan SignedMassAbove ((211137743 / 50000 : ℚ) : ℝ) ((84590017 / 20000 : ℚ) : ℝ) := by
  have h :=
    cut_window 4756845 22 (2181019257 / 1000000) (1090509629 / 500000) (1537509517 / 100000000)
      (768754761 / 50000000) (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel)
  have hz : CorrectedBoundary 4756845 (75) := (fixedShort_ticks_36 psiTick_after_35).2.2.2.2.2.2.2.1
  refine
    mid_row_35_valid.box_span (by decide +kernel) hrh (ShortRow.arc_prefix (mid_35_prefix le_rfl)) h
      hz 1537 326 561 (211137743 / 50000) (84590017 / 20000) 10 (by decide) (by decide) (by decide)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ?_
  rw [ShortRow.boxBase, ShortRow.arcCredit, left1537, right1537]
  decide +kernel

private theorem cell4772165 (hrh : RiemannHypothesis) :
    MassSpan SignedMassAbove ((84590017 / 20000 : ℚ) : ℝ) ((423638951 / 100000 : ℚ) : ℝ) := by
  have h :=
    cut_window 4772165 22 (2184528553 / 1000000) (1092264277 / 500000) (1537831061 / 100000000)
      (768915533 / 50000000) (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel)
  have hz : CorrectedBoundary 4772165 (84) :=
    (fixedShort_ticks_36 psiTick_after_35).2.2.2.2.2.2.2.2.1
  refine
    mid_row_35_valid.box_span (by decide +kernel) hrh (ShortRow.arc_prefix (mid_35_prefix le_rfl)) h
      hz 1537 326 561 (84590017 / 20000) (423638951 / 100000) 10 (by decide) (by decide) (by decide)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ?_
  rw [ShortRow.boxBase, ShortRow.arcCredit, left1537, right1537]
  decide +kernel

private theorem left1538 :
    midRow35.midSum true 1210 328 = 73319497873584998512704456297437035847960695920 := by
  exact ShortRow.mid_forward left1537 (k := 1537) (by decide) (by decide +kernel)

private theorem right1538 :
    midRow35.midSum false 1539 560 = -8622819688627342385749582888988265434856859496 := by
  exact ShortRow.mid_backward (k := 1538) (i := 560) right1537 (by decide +kernel)

private theorem cell4787835 (hrh : RiemannHypothesis) :
    MassSpan SignedMassAbove ((423638951 / 100000 : ℚ) : ℝ) ((26521089 / 6250 : ℚ) : ℝ) := by
  have h :=
    cut_window 4787835 22 (10940561 / 5000) (2188112201 / 1000000) (769079443 / 50000000)
      (1538158891 / 100000000) (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel)
  have hz : CorrectedBoundary 4787835 (124) :=
    (fixedShort_ticks_36 psiTick_after_35).2.2.2.2.2.2.2.2.2.1
  refine
    mid_row_35_valid.box_span (by decide +kernel) hrh (ShortRow.arc_prefix (mid_35_prefix le_rfl)) h
      hz 1538 327 560 (423638951 / 100000) (26521089 / 6250) 10 (by decide) (by decide) (by decide)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ?_
  rw [ShortRow.boxBase, ShortRow.arcCredit, left1538, right1538]
  decide +kernel

private theorem cell4803750 (hrh : RiemannHypothesis) :
    MassSpan SignedMassAbove ((26521089 / 6250 : ℚ) : ℝ) ((212523629 / 50000 : ℚ) : ℝ) := by
  have h :=
    cut_window 4803750 22 (2191745879 / 1000000) (54793647 / 25000) (76924537 / 5000000)
      (307698149 / 20000000) (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel)
  have hz : CorrectedBoundary 4803750 (128) :=
    (fixedShort_ticks_36 psiTick_after_35).2.2.2.2.2.2.2.2.2.2.1
  refine
    mid_row_35_valid.box_span (by decide +kernel) hrh (ShortRow.arc_prefix (mid_35_prefix le_rfl)) h
      hz 1538 327 560 (26521089 / 6250) (212523629 / 50000) 10 (by decide) (by decide) (by decide)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ?_
  rw [ShortRow.boxBase, ShortRow.arcCredit, left1538, right1538]
  decide +kernel

private theorem cell4819951 (hrh : RiemannHypothesis) :
    MassSpan SignedMassAbove ((212523629 / 50000 : ℚ) : ℝ) ((425765609 / 100000 : ℚ) : ℝ) := by
  have h :=
    cut_window 4819951 22 (54885967 / 25000) (2195438681 / 1000000) (153882743 / 10000000)
      (307765487 / 20000000) (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel)
  have hz : CorrectedBoundary 4819951 (142) :=
    (fixedShort_ticks_36 psiTick_after_35).2.2.2.2.2.2.2.2.2.2.2.1
  refine
    mid_row_35_valid.box_span (by decide +kernel) hrh (ShortRow.arc_prefix (mid_35_prefix le_rfl)) h
      hz 1538 327 560 (212523629 / 50000) (425765609 / 100000) 10 (by decide) (by decide)
      (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ?_
  rw [ShortRow.boxBase, ShortRow.arcCredit, left1538, right1538]
  decide +kernel

private theorem left1539 :
    midRow35.midSum true 1210 329 = 73607158949183168073487894496542650028190816948 := by
  exact ShortRow.mid_forward left1538 (k := 1538) (by decide) (by decide +kernel)

private theorem right1539 :
    midRow35.midSum false 1540 559 = -8526927467906803920814963044497587974781556620 := by
  exact ShortRow.mid_backward (k := 1539) (i := 559) right1538 (by decide +kernel)

private theorem cell4836374 (hrh : RiemannHypothesis) :
    MassSpan SignedMassAbove ((425765609 / 100000 : ℚ) : ℝ) ((213246623 / 50000 : ℚ) : ℝ) := by
  have h :=
    cut_window 4836374 22 (1099587877 / 500000) (439835151 / 200000) (76958379 / 5000000)
      (307833517 / 20000000) (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel)
  have hz : CorrectedBoundary 4836374 (127) :=
    (fixedShort_ticks_36 psiTick_after_35).2.2.2.2.2.2.2.2.2.2.2.2
  refine
    mid_row_35_valid.box_span (by decide +kernel) hrh (ShortRow.arc_prefix (mid_35_prefix le_rfl)) h
      hz 1539 328 559 (425765609 / 100000) (213246623 / 50000) 10 (by decide) (by decide)
      (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ?_
  rw [ShortRow.boxBase, ShortRow.arcCredit, left1539, right1539]
  decide +kernel

/-- The fixed cuts on row 35 cover the closed interval from
4170.58936 to 4264.93246. Each cut uses its own signed psi bound. -/
theorem fixed_cuts_4639207 (hrh : RiemannHypothesis) :
    MassSpan SignedMassAbove 4170.58936 4264.93246 := by
  have h := cell4639207 hrh
  have h := h.join (cell4650268 hrh)
  have h := h.join (cell4661893 hrh)
  have h := h.join (cell4673598 hrh)
  have h := h.join (cell4685924 hrh)
  have h := h.join (cell4699206 hrh)
  have h := h.join (cell4713068 hrh)
  have h := h.join (cell4727187 hrh)
  have h := h.join (cell4741684 hrh)
  have h := h.join (cell4756845 hrh)
  have h := h.join (cell4772165 hrh)
  have h := h.join (cell4787835 hrh)
  have h := h.join (cell4803750 hrh)
  have h := h.join (cell4819951 hrh)
  have h := h.join (cell4836374 hrh)
  norm_num only at h ⊢
  exact h

end PseudoPrime.PrimeTestBounds.MillerRabin
