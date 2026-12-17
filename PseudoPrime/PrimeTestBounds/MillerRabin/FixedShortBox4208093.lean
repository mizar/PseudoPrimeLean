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

/-! # Fixed cuts from 4208093 to 4395285 on row 34 -/

@[expose] public section

namespace PseudoPrime.PrimeTestBounds.MillerRabin

private theorem left1525 :
    midRow34.midSum true 1210 315 = 189030301105234271164982275519888136795871530684 := by
  decide +kernel

private theorem right1525 :
    midRow34.midSum false 1526 573 = -23567106446031808255848080412489612051767995360 := by
  decide +kernel

private theorem cell4208093 (hrh : RiemannHypothesis) :
    MassSpan SignedMassAbove ((397351447 / 100000 : ℚ) : ℝ) ((198917297 / 50000 : ℚ) : ℝ) := by
  have h :=
    cut_window 4208093 22 (512840923 / 250000) (2051363693 / 1000000) (1525252011 / 100000000)
      (95328251 / 6250000) (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel)
  have hz : CorrectedBoundary 4208093 (-117) :=
    (fixedShort_ticks_33 psiTick_after_32).2.2.2.2.2.2.2.2.2.2.2.2.2.1
  refine
    mid_row_34_valid.box_span (by decide +kernel) hrh (ShortRow.arc_prefix (mid_34_prefix le_rfl)) h
      hz 1525 314 573 (397351447 / 100000) (198917297 / 50000) 10 (by decide) (by decide)
      (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ?_
  rw [ShortRow.boxBase, ShortRow.arcCredit, left1525, right1525]
  decide +kernel

private theorem cell4218411 (hrh : RiemannHypothesis) :
    MassSpan SignedMassAbove ((198917297 / 50000 : ℚ) : ℝ) ((398335967 / 100000 : ℚ) : ℝ) := by
  have h :=
    cut_window 4218411 22 (410775413 / 200000) (1026938533 / 500000) (305099381 / 20000000)
      (152549691 / 10000000) (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel)
  have hz : CorrectedBoundary 4218411 (-95) :=
    (fixedShort_ticks_33 psiTick_after_32).2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  refine
    mid_row_34_valid.box_span (by decide +kernel) hrh (ShortRow.arc_prefix (mid_34_prefix le_rfl)) h
      hz 1525 314 573 (198917297 / 50000) (398335967 / 100000) 10 (by decide) (by decide)
      (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ?_
  rw [ShortRow.boxBase, ShortRow.arcCredit, left1525, right1525]
  decide +kernel

private theorem cell4229131 (hrh : RiemannHypothesis) :
    MassSpan SignedMassAbove ((398335967 / 100000 : ℚ) : ℝ) ((199429561 / 50000 : ℚ) : ℝ) := by
  have h :=
    cut_window 4229131 22 (514121277 / 250000) (2056485109 / 1000000) (1525750707 / 100000000)
      (190718839 / 12500000) (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel)
  have hz : CorrectedBoundary 4229131 (-112) :=
    (fixedShort_ticks_33 psiTick_after_32).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  refine
    mid_row_34_valid.box_span (by decide +kernel) hrh (ShortRow.arc_prefix (mid_34_prefix le_rfl)) h
      hz 1525 314 573 (398335967 / 100000) (199429561 / 50000) 10 (by decide) (by decide)
      (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ?_
  rw [ShortRow.boxBase, ShortRow.arcCredit, left1525, right1525]
  decide +kernel

private theorem left1526 :
    midRow34.midSum true 1210 316 = 189798412155143117304242997256601756430978981372 := by
  exact ShortRow.mid_forward left1525 (k := 1525) (by decide) (by decide +kernel)

private theorem right1526 :
    midRow34.midSum false 1527 572 = -23311056121373451697818535694213699702147045324 := by
  exact ShortRow.mid_backward (k := 1526) (i := 572) right1525 (by decide +kernel)

private theorem cell4240331 (hrh : RiemannHypothesis) :
    MassSpan SignedMassAbove ((199429561 / 50000 : ℚ) : ℝ) ((99845323 / 25000 : ℚ) : ℝ) := by
  have h :=
    cut_window 4240331 22 (1287004 / 625) (2059206401 / 1000000) (1526015187 / 100000000)
      (190751899 / 12500000) (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel)
  have hz : CorrectedBoundary 4240331 (96) :=
    (fixedShort_ticks_33 psiTick_after_32).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2
  refine
    mid_row_34_valid.box_span (by decide +kernel) hrh (ShortRow.arc_prefix (mid_34_prefix le_rfl)) h
      hz 1526 315 572 (199429561 / 50000) (99845323 / 25000) 10 (by decide) (by decide) (by decide)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ?_
  rw [ShortRow.boxBase, ShortRow.arcCredit, left1526, right1526]
  decide +kernel

private theorem cell4251525 (hrh : RiemannHypothesis) :
    MassSpan SignedMassAbove ((99845323 / 25000 : ℚ) : ℝ) ((199965647 / 50000 : ℚ) : ℝ) := by
  have h :=
    cut_window 4251525 22 (1030961323 / 500000) (2061922647 / 1000000) (381569707 / 25000000)
      (1526278833 / 100000000) (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel)
  have hz : CorrectedBoundary 4251525 (3) := (fixedShort_ticks_34 psiTick_after_33).2.1
  refine
    mid_row_34_valid.box_span (by decide +kernel) hrh (ShortRow.arc_prefix (mid_34_prefix le_rfl)) h
      hz 1526 315 572 (99845323 / 25000) (199965647 / 50000) 10 (by decide) (by decide) (by decide)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ?_
  rw [ShortRow.boxBase, ShortRow.arcCredit, left1526, right1526]
  decide +kernel

private theorem cell4263332 (hrh : RiemannHypothesis) :
    MassSpan SignedMassAbove ((199965647 / 50000 : ℚ) : ℝ) ((20025053 / 5000 : ℚ) : ℝ) := by
  have h :=
    cut_window 4263332 22 (412956753 / 200000) (1032391883 / 500000) (305311231 / 20000000)
      (1192622 / 78125) (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel)
  have hz : CorrectedBoundary 4263332 (-12) := (fixedShort_ticks_34 psiTick_after_33).2.2.1
  refine
    mid_row_34_valid.box_span (by decide +kernel) hrh (ShortRow.arc_prefix (mid_34_prefix le_rfl)) h
      hz 1526 315 572 (199965647 / 50000) (20025053 / 5000) 10 (by decide) (by decide) (by decide)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ?_
  rw [ShortRow.boxBase, ShortRow.arcCredit, left1526, right1526]
  decide +kernel

private theorem cell4275580 (hrh : RiemannHypothesis) :
    MassSpan SignedMassAbove ((20025053 / 5000 : ℚ) : ℝ) ((100272033 / 25000 : ℚ) : ℝ) := by
  have h :=
    cut_window 4275580 22 (1033873783 / 500000) (2067747567 / 1000000) (152684303 / 10000000)
      (305368607 / 20000000) (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel)
  have hz : CorrectedBoundary 4275580 (-10) := (fixedShort_ticks_34 psiTick_after_33).2.2.2.1
  refine
    mid_row_34_valid.box_span (by decide +kernel) hrh (ShortRow.arc_prefix (mid_34_prefix le_rfl)) h
      hz 1526 315 572 (20025053 / 5000) (100272033 / 25000) 10 (by decide) (by decide) (by decide)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ?_
  rw [ShortRow.boxBase, ShortRow.arcCredit, left1526, right1526]
  decide +kernel

private theorem left1527 :
    midRow34.midSum true 1210 317 = 190563860129322400420757225200283128935996803268 := by
  exact ShortRow.mid_forward left1526 (k := 1526) (by decide) (by decide +kernel)

private theorem right1527 :
    midRow34.midSum false 1528 571 = -23055893514265480488336660474671763389008954680 := by
  exact ShortRow.mid_backward (k := 1527) (i := 571) right1526 (by decide +kernel)

private theorem cell4288219 (hrh : RiemannHypothesis) :
    MassSpan SignedMassAbove ((100272033 / 25000 : ℚ) : ℝ) ((100419089 / 25000 : ℚ) : ℝ) := by
  have h :=
    cut_window 4288219 22 (414160307 / 200000) (32356274 / 15625) (1527138203 / 100000000)
      (47723069 / 3125000) (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel)
  have hz : CorrectedBoundary 4288219 (146) := (fixedShort_ticks_34 psiTick_after_33).2.2.2.2.1
  refine
    mid_row_34_valid.box_span (by decide +kernel) hrh (ShortRow.arc_prefix (mid_34_prefix le_rfl)) h
      hz 1527 316 571 (100272033 / 25000) (100419089 / 25000) 10 (by decide) (by decide) (by decide)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ?_
  rw [ShortRow.boxBase, ShortRow.arcCredit, left1527, right1527]
  decide +kernel

private theorem cell4300901 (hrh : RiemannHypothesis) :
    MassSpan SignedMassAbove ((100419089 / 25000 : ℚ) : ℝ) ((100567141 / 25000 : ℚ) : ℝ) := by
  have h :=
    cut_window 4300901 22 (1036930687 / 500000) (16590891 / 8000) (1527433507 / 100000000)
      (190929189 / 12500000) (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel)
  have hz : CorrectedBoundary 4300901 (259) := (fixedShort_ticks_34 psiTick_after_33).2.2.2.2.2.1
  refine
    mid_row_34_valid.box_span (by decide +kernel) hrh (ShortRow.arc_prefix (mid_34_prefix le_rfl)) h
      hz 1527 316 571 (100419089 / 25000) (100567141 / 25000) 10 (by decide) (by decide) (by decide)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ?_
  rw [ShortRow.boxBase, ShortRow.arcCredit, left1527, right1527]
  decide +kernel

private theorem cell4313688 (hrh : RiemannHypothesis) :
    MassSpan SignedMassAbove ((100567141 / 25000 : ℚ) : ℝ) ((402883137 / 100000 : ℚ) : ℝ) := by
  have h :=
    cut_window 4313688 22 (1038470991 / 500000) (2076941983 / 1000000) (190966297 / 12500000)
      (1527730381 / 100000000) (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel)
  have hz : CorrectedBoundary 4313688 (171) := (fixedShort_ticks_34 psiTick_after_33).2.2.2.2.2.2.1
  refine
    mid_row_34_valid.box_span (by decide +kernel) hrh (ShortRow.arc_prefix (mid_34_prefix le_rfl)) h
      hz 1527 316 571 (100567141 / 25000) (402883137 / 100000) 10 (by decide) (by decide)
      (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ?_
  rw [ShortRow.boxBase, ShortRow.arcCredit, left1527, right1527]
  decide +kernel

private theorem left1528 :
    midRow34.midSum true 1210 318 = 191326599030368933795392079224885855101467849548 := by
  exact ShortRow.mid_forward left1527 (k := 1527) (by decide) (by decide +kernel)

private theorem right1528 :
    midRow34.midSum false 1529 570 = -22801633957175623491010408352079197239039617692 := by
  exact ShortRow.mid_backward (k := 1528) (i := 570) right1527 (by decide +kernel)

private theorem cell4326978 (hrh : RiemannHypothesis) :
    MassSpan SignedMassAbove ((402883137 / 100000 : ℚ) : ℝ) ((201749461 / 50000 : ℚ) : ℝ) := by
  have h :=
    cut_window 4326978 22 (2080138937 / 1000000) (1040069469 / 500000) (1528037991 / 100000000)
      (382009499 / 25000000) (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel)
  have hz : CorrectedBoundary 4326978 (287) :=
    (fixedShort_ticks_34 psiTick_after_33).2.2.2.2.2.2.2.1
  refine
    mid_row_34_valid.box_span (by decide +kernel) hrh (ShortRow.arc_prefix (mid_34_prefix le_rfl)) h
      hz 1528 317 570 (402883137 / 100000) (201749461 / 50000) 10 (by decide) (by decide)
      (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ?_
  rw [ShortRow.boxBase, ShortRow.arcCredit, left1528, right1528]
  decide +kernel

private theorem cell4340315 (hrh : RiemannHypothesis) :
    MassSpan SignedMassAbove ((201749461 / 50000 : ℚ) : ℝ) ((10103297 / 2500 : ℚ) : ℝ) := by
  have h :=
    cut_window 4340315 22 (1041671133 / 500000) (2083342267 / 1000000) (764172873 / 50000000)
      (1528345751 / 100000000) (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel)
  have hz : CorrectedBoundary 4340315 (224) :=
    (fixedShort_ticks_34 psiTick_after_33).2.2.2.2.2.2.2.2.1
  refine
    mid_row_34_valid.box_span (by decide +kernel) hrh (ShortRow.arc_prefix (mid_34_prefix le_rfl)) h
      hz 1528 317 570 (201749461 / 50000) (10103297 / 2500) 10 (by decide) (by decide) (by decide)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ?_
  rw [ShortRow.boxBase, ShortRow.arcCredit, left1528, right1528]
  decide +kernel

private theorem cell4354045 (hrh : RiemannHypothesis) :
    MassSpan SignedMassAbove ((10103297 / 2500 : ℚ) : ℝ) ((202381799 / 50000 : ℚ) : ℝ) := by
  have h :=
    cut_window 4354045 22 (41732697 / 20000) (2086634851 / 1000000) (1528661583 / 100000000)
      (382165397 / 25000000) (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel)
  have hz : CorrectedBoundary 4354045 (335) :=
    (fixedShort_ticks_34 psiTick_after_33).2.2.2.2.2.2.2.2.2.1
  refine
    mid_row_34_valid.box_span (by decide +kernel) hrh (ShortRow.arc_prefix (mid_34_prefix le_rfl)) h
      hz 1528 317 570 (10103297 / 2500) (202381799 / 50000) 10 (by decide) (by decide) (by decide)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ?_
  rw [ShortRow.boxBase, ShortRow.arcCredit, left1528, right1528]
  decide +kernel

private theorem cell4367769 (hrh : RiemannHypothesis) :
    MassSpan SignedMassAbove ((202381799 / 50000 : ℚ) : ℝ) ((202693501 / 50000 : ℚ) : ℝ) := by
  have h :=
    cut_window 4367769 22 (2089920811 / 1000000) (522480203 / 250000) (1528976289 / 100000000)
      (764488147 / 50000000) (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel)
  have hz : CorrectedBoundary 4367769 (501) :=
    (fixedShort_ticks_34 psiTick_after_33).2.2.2.2.2.2.2.2.2.2.1
  refine
    mid_row_34_valid.box_span (by decide +kernel) hrh (ShortRow.arc_prefix (mid_34_prefix le_rfl)) h
      hz 1528 317 570 (202381799 / 50000) (202693501 / 50000) 10 (by decide) (by decide) (by decide)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ?_
  rw [ShortRow.boxBase, ShortRow.arcCredit, left1528, right1528]
  decide +kernel

private theorem left1529 :
    midRow34.midSum true 1210 319 = 192086582466665365907092114755938827626613943928 := by
  exact ShortRow.mid_forward left1528 (k := 1528) (by decide) (by decide +kernel)

private theorem right1529 :
    midRow34.midSum false 1530 569 = -22548291268299062319555034047380664697983690696 := by
  exact ShortRow.mid_backward (k := 1529) (i := 569) right1528 (by decide +kernel)

private theorem cell4381335 (hrh : RiemannHypothesis) :
    MassSpan SignedMassAbove ((202693501 / 50000 : ℚ) : ℝ) ((40602707 / 10000 : ℚ) : ℝ) := by
  have h :=
    cut_window 4381335 22 (2093163873 / 1000000) (1046581937 / 500000) (1529286401 / 100000000)
      (764643203 / 50000000) (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel)
  have hz : CorrectedBoundary 4381335 (392) :=
    (fixedShort_ticks_34 psiTick_after_33).2.2.2.2.2.2.2.2.2.2.2.1
  refine
    mid_row_34_valid.box_span (by decide +kernel) hrh (ShortRow.arc_prefix (mid_34_prefix le_rfl)) h
      hz 1529 318 569 (202693501 / 50000) (40602707 / 10000) 10 (by decide) (by decide) (by decide)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ?_
  rw [ShortRow.boxBase, ShortRow.arcCredit, left1529, right1529]
  decide +kernel

private theorem cell4395285 (hrh : RiemannHypothesis) :
    MassSpan SignedMassAbove ((40602707 / 10000 : ℚ) : ℝ) ((406665343 / 100000 : ℚ) : ℝ) := by
  have h :=
    cut_window 4395285 22 (2096493501 / 1000000) (1048246751 / 500000) (1529604291 / 100000000)
      (191200537 / 12500000) (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel)
  have hz : CorrectedBoundary 4395285 (457) :=
    (fixedShort_ticks_34 psiTick_after_33).2.2.2.2.2.2.2.2.2.2.2.2.1
  refine
    mid_row_34_valid.box_span (by decide +kernel) hrh (ShortRow.arc_prefix (mid_34_prefix le_rfl)) h
      hz 1529 318 569 (40602707 / 10000) (406665343 / 100000) 10 (by decide) (by decide) (by decide)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ?_
  rw [ShortRow.boxBase, ShortRow.arcCredit, left1529, right1529]
  decide +kernel

/-- The fixed cuts on row 34 cover the closed interval from
3973.51447 to 4066.65343. Each cut uses its own signed psi bound. -/
theorem fixed_cuts_4208093 (hrh : RiemannHypothesis) :
    MassSpan SignedMassAbove 3973.51447 4066.65343 := by
  have h := cell4208093 hrh
  have h := h.join (cell4218411 hrh)
  have h := h.join (cell4229131 hrh)
  have h := h.join (cell4240331 hrh)
  have h := h.join (cell4251525 hrh)
  have h := h.join (cell4263332 hrh)
  have h := h.join (cell4275580 hrh)
  have h := h.join (cell4288219 hrh)
  have h := h.join (cell4300901 hrh)
  have h := h.join (cell4313688 hrh)
  have h := h.join (cell4326978 hrh)
  have h := h.join (cell4340315 hrh)
  have h := h.join (cell4354045 hrh)
  have h := h.join (cell4367769 hrh)
  have h := h.join (cell4381335 hrh)
  have h := h.join (cell4395285 hrh)
  norm_num only at h ⊢
  exact h

end PseudoPrime.PrimeTestBounds.MillerRabin
