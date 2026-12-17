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

/-! # Fixed cuts from 1321236 to 1378490 on row 22 -/

@[expose] public section

namespace PseudoPrime.PrimeTestBounds.MillerRabin

private theorem left1409 :
    midRow22.midSum true 1210 199 = 80767346316811839899371850086783703007236735536 := by
  decide +kernel

private theorem right1409 :
    midRow22.midSum false 1410 689 = -12539835761537406712355463038161693039557895576 := by
  decide +kernel

private theorem cell1321236 (hrh : RiemannHypothesis) :
    MassSpan SignedMassAbove ((111948673 / 50000 : ℚ) : ℝ) ((224215359 / 100000 : ℚ) : ℝ) := by
  have h :=
    cut_window 1321236 20 (1149450303 / 1000000) (17960161 / 15625) (70470391 / 5000000)
      (56376313 / 4000000) (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel)
  have hz : CorrectedBoundary 1321236 (159) :=
    (fixedShort_ticks_07 psiTick_after_06).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  refine
    mid_row_22_valid.box_span (by decide +kernel) hrh (ShortRow.arc_prefix (mid_22_prefix le_rfl)) h
      hz 1409 198 689 (111948673 / 50000) (224215359 / 100000) 9 (by decide) (by decide) (by decide)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ?_
  rw [ShortRow.boxBase, ShortRow.arcCredit, left1409, right1409]
  decide +kernel

private theorem cell1325038 (hrh : RiemannHypothesis) :
    MassSpan SignedMassAbove ((224215359 / 100000 : ℚ) : ℝ) ((112281197 / 50000 : ℚ) : ℝ) := by
  have h :=
    cut_window 1325038 20 (1151102949 / 1000000) (23022059 / 20000) (1409695167 / 100000000)
      (352423793 / 25000000) (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel)
  have hz : CorrectedBoundary 1325038 (-120) :=
    (fixedShort_ticks_07 psiTick_after_06).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2
  refine
    mid_row_22_valid.box_span (by decide +kernel) hrh (ShortRow.arc_prefix (mid_22_prefix le_rfl)) h
      hz 1409 198 689 (224215359 / 100000) (112281197 / 50000) 9 (by decide) (by decide) (by decide)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ?_
  rw [ShortRow.boxBase, ShortRow.arcCredit, left1409, right1409]
  decide +kernel

private theorem left1410 :
    midRow22.midSum true 1210 200 = 81183482176420832083858924189400560011400349976 := by
  exact ShortRow.mid_forward left1409 (k := 1409) (by decide) (by decide +kernel)

private theorem right1410 :
    midRow22.midSum false 1411 688 = -12401108951031414165593906160005334101838016972 := by
  exact ShortRow.mid_backward (k := 1410) (i := 688) right1409 (by decide +kernel)

private theorem cell1329193 (hrh : RiemannHypothesis) :
    MassSpan SignedMassAbove ((112281197 / 50000 : ℚ) : ℝ) ((224900301 / 100000 : ℚ) : ℝ) := by
  have h :=
    cut_window 1329193 20 (1152906327 / 1000000) (144113291 / 125000) (352502063 / 25000000)
      (1410008257 / 100000000) (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel)
  have hz : CorrectedBoundary 1329193 (-13) := (fixedShort_ticks_08 psiTick_after_07).2.1
  refine
    mid_row_22_valid.box_span (by decide +kernel) hrh (ShortRow.arc_prefix (mid_22_prefix le_rfl)) h
      hz 1410 199 688 (112281197 / 50000) (224900301 / 100000) 9 (by decide) (by decide) (by decide)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ?_
  rw [ShortRow.boxBase, ShortRow.arcCredit, left1410, right1410]
  decide +kernel

private theorem cell1333245 (hrh : RiemannHypothesis) :
    MassSpan SignedMassAbove ((224900301 / 100000 : ℚ) : ℝ) ((112617589 / 50000 : ℚ) : ℝ) := by
  have h :=
    cut_window 1333245 20 (72166393 / 62500) (1154662289 / 1000000) (282062527 / 20000000)
      (4407227 / 312500) (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel)
  have hz : CorrectedBoundary 1333245 (22) := (fixedShort_ticks_08 psiTick_after_07).2.2.1
  refine
    mid_row_22_valid.box_span (by decide +kernel) hrh (ShortRow.arc_prefix (mid_22_prefix le_rfl)) h
      hz 1410 199 688 (224900301 / 100000) (112617589 / 50000) 9 (by decide) (by decide) (by decide)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ?_
  rw [ShortRow.boxBase, ShortRow.arcCredit, left1410, right1410]
  decide +kernel

private theorem cell1337267 (hrh : RiemannHypothesis) :
    MassSpan SignedMassAbove ((112617589 / 50000 : ℚ) : ℝ) ((112780597 / 50000 : ℚ) : ℝ) := by
  have h :=
    cut_window 1337267 20 (1156402611 / 1000000) (289100653 / 250000) (1410613851 / 100000000)
      (44081683 / 3125000) (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel)
  have hz : CorrectedBoundary 1337267 (109) := (fixedShort_ticks_08 psiTick_after_07).2.2.2.1
  refine
    mid_row_22_valid.box_span (by decide +kernel) hrh (ShortRow.arc_prefix (mid_22_prefix le_rfl)) h
      hz 1410 199 688 (112617589 / 50000) (112780597 / 50000) 9 (by decide) (by decide) (by decide)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ?_
  rw [ShortRow.boxBase, ShortRow.arcCredit, left1410, right1410]
  decide +kernel

private theorem cell1341189 (hrh : RiemannHypothesis) :
    MassSpan SignedMassAbove ((112780597 / 50000 : ℚ) : ℝ) ((45179753 / 20000 : ℚ) : ℝ) := by
  have h :=
    cut_window 1341189 20 (579048573 / 500000) (1158097147 / 1000000) (1410906707 / 100000000)
      (176363339 / 12500000) (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel)
  have hz : CorrectedBoundary 1341189 (-25) := (fixedShort_ticks_08 psiTick_after_07).2.2.2.2.1
  refine
    mid_row_22_valid.box_span (by decide +kernel) hrh (ShortRow.arc_prefix (mid_22_prefix le_rfl)) h
      hz 1410 199 688 (112780597 / 50000) (45179753 / 20000) 9 (by decide) (by decide) (by decide)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ?_
  rw [ShortRow.boxBase, ShortRow.arcCredit, left1410, right1410]
  decide +kernel

private theorem left1411 :
    midRow22.midSum true 1210 201 = 81598081867250086259762810533969958917601681988 := by
  exact ShortRow.mid_forward left1410 (k := 1410) (by decide) (by decide +kernel)

private theorem right1411 :
    midRow22.midSum false 1412 687 = -12262895924819221219922682067151263396858618220 := by
  exact ShortRow.mid_backward (k := 1411) (i := 687) right1410 (by decide +kernel)

private theorem cell1345255 (hrh : RiemannHypothesis) :
    MassSpan SignedMassAbove ((45179753 / 20000 : ℚ) : ℝ) ((113116909 / 50000 : ℚ) : ℝ) := by
  have h :=
    cut_window 1345255 20 (1159851283 / 1000000) (289962821 / 250000) (352802353 / 25000000)
      (1411209417 / 100000000) (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel)
  have hz : CorrectedBoundary 1345255 (-23) := (fixedShort_ticks_08 psiTick_after_07).2.2.2.2.2.1
  refine
    mid_row_22_valid.box_span (by decide +kernel) hrh (ShortRow.arc_prefix (mid_22_prefix le_rfl)) h
      hz 1411 200 687 (45179753 / 20000) (113116909 / 50000) 9 (by decide) (by decide) (by decide)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ?_
  rw [ShortRow.boxBase, ShortRow.arcCredit, left1411, right1411]
  decide +kernel

private theorem cell1349297 (hrh : RiemannHypothesis) :
    MassSpan SignedMassAbove ((113116909 / 50000 : ℚ) : ℝ) ((226554879 / 100000 : ℚ) : ℝ) := by
  have h :=
    cut_window 1349297 20 (1161592441 / 1000000) (580796221 / 500000) (56460377 / 4000000)
      (141150943 / 10000000) (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel)
  have hz : CorrectedBoundary 1349297 (91) := (fixedShort_ticks_08 psiTick_after_07).2.2.2.2.2.2.1
  refine
    mid_row_22_valid.box_span (by decide +kernel) hrh (ShortRow.arc_prefix (mid_22_prefix le_rfl)) h
      hz 1411 200 687 (113116909 / 50000) (226554879 / 100000) 9 (by decide) (by decide) (by decide)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ?_
  rw [ShortRow.boxBase, ShortRow.arcCredit, left1411, right1411]
  decide +kernel

private theorem cell1353176 (hrh : RiemannHypothesis) :
    MassSpan SignedMassAbove ((226554879 / 100000 : ℚ) : ℝ) ((113433037 / 50000 : ℚ) : ℝ) := by
  have h :=
    cut_window 1353176 20 (1163260933 / 1000000) (581630467 / 500000) (282359299 / 20000000)
      (2823593 / 200000) (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel)
  have hz : CorrectedBoundary 1353176 (155) :=
    (fixedShort_ticks_08 psiTick_after_07).2.2.2.2.2.2.2.1
  refine
    mid_row_22_valid.box_span (by decide +kernel) hrh (ShortRow.arc_prefix (mid_22_prefix le_rfl)) h
      hz 1411 200 687 (226554879 / 100000) (113433037 / 50000) 9 (by decide) (by decide) (by decide)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ?_
  rw [ShortRow.boxBase, ShortRow.arcCredit, left1411, right1411]
  decide +kernel

private theorem left1412 :
    midRow22.midSum true 1210 202 = 82011114373775065969884365994156032442523697976 := by
  exact ShortRow.mid_forward left1411 (k := 1411) (by decide) (by decide +kernel)

private theorem right1412 :
    midRow22.midSum false 1413 686 = -12125205318878512293108497322529368142410060784 := by
  exact ShortRow.mid_backward (k := 1412) (i := 686) right1411 (by decide +kernel)

private theorem cell1356941 (hrh : RiemannHypothesis) :
    MassSpan SignedMassAbove ((113433037 / 50000 : ℚ) : ℝ) ((113592943 / 50000 : ℚ) : ℝ) := by
  have h :=
    cut_window 1356941 20 (232975621 / 200000) (582439053 / 500000) (1412074343 / 100000000)
      (353018587 / 25000000) (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel)
  have hz : CorrectedBoundary 1356941 (17) :=
    (fixedShort_ticks_08 psiTick_after_07).2.2.2.2.2.2.2.2.1
  refine
    mid_row_22_valid.box_span (by decide +kernel) hrh (ShortRow.arc_prefix (mid_22_prefix le_rfl)) h
      hz 1412 201 686 (113433037 / 50000) (113592943 / 50000) 9 (by decide) (by decide) (by decide)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ?_
  rw [ShortRow.boxBase, ShortRow.arcCredit, left1412, right1412]
  decide +kernel

private theorem cell1360816 (hrh : RiemannHypothesis) :
    MassSpan SignedMassAbove ((113592943 / 50000 : ℚ) : ℝ) ((227490723 / 100000 : ℚ) : ℝ) := by
  have h :=
    cut_window 1360816 20 (1166540183 / 1000000) (145817523 / 125000) (282471901 / 20000000)
      (141235951 / 10000000) (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel)
  have hz : CorrectedBoundary 1360816 (119) :=
    (fixedShort_ticks_08 psiTick_after_07).2.2.2.2.2.2.2.2.2.1
  refine
    mid_row_22_valid.box_span (by decide +kernel) hrh (ShortRow.arc_prefix (mid_22_prefix le_rfl)) h
      hz 1412 201 686 (113592943 / 50000) (227490723 / 100000) 9 (by decide) (by decide) (by decide)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ?_
  rw [ShortRow.boxBase, ShortRow.arcCredit, left1412, right1412]
  decide +kernel

private theorem cell1364514 (hrh : RiemannHypothesis) :
    MassSpan SignedMassAbove ((227490723 / 100000 : ℚ) : ℝ) ((227794511 / 100000 : ℚ) : ℝ) := by
  have h :=
    cut_window 1364514 20 (1168124137 / 1000000) (584062069 / 500000) (282526177 / 20000000)
      (141263089 / 10000000) (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel)
  have hz : CorrectedBoundary 1364514 (68) :=
    (fixedShort_ticks_08 psiTick_after_07).2.2.2.2.2.2.2.2.2.2.1
  refine
    mid_row_22_valid.box_span (by decide +kernel) hrh (ShortRow.arc_prefix (mid_22_prefix le_rfl)) h
      hz 1412 201 686 (227490723 / 100000) (227794511 / 100000) 9 (by decide) (by decide)
      (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ?_
  rw [ShortRow.boxBase, ShortRow.arcCredit, left1412, right1412]
  decide +kernel

private theorem cell1368205 (hrh : RiemannHypothesis) :
    MassSpan SignedMassAbove ((227794511 / 100000 : ℚ) : ℝ) ((228083523 / 100000 : ℚ) : ℝ) := by
  have h :=
    cut_window 1368205 20 (1169702953 / 1000000) (584851477 / 500000) (1412901019 / 100000000)
      (44153157 / 3125000) (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel)
  have hz : CorrectedBoundary 1368205 (156) :=
    (fixedShort_ticks_08 psiTick_after_07).2.2.2.2.2.2.2.2.2.2.2.1
  refine
    mid_row_22_valid.box_span (by decide +kernel) hrh (ShortRow.arc_prefix (mid_22_prefix le_rfl)) h
      hz 1412 201 686 (227794511 / 100000) (228083523 / 100000) 9 (by decide) (by decide)
      (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ?_
  rw [ShortRow.boxBase, ShortRow.arcCredit, left1412, right1412]
  decide +kernel

private theorem left1413 :
    midRow22.midSum true 1210 203 = 82422553567060700028923291629538972465001657956 := by
  exact ShortRow.mid_forward left1412 (k := 1412) (by decide) (by decide +kernel)

private theorem right1413 :
    midRow22.midSum false 1414 685 = -11988045842854311100598228508958150875363187512 := by
  exact ShortRow.mid_backward (k := 1413) (i := 685) right1412 (by decide +kernel)

private theorem cell1371721 (hrh : RiemannHypothesis) :
    MassSpan SignedMassAbove ((228083523 / 100000 : ℚ) : ℝ) ((228366521 / 100000 : ℚ) : ℝ) := by
  have h :=
    cut_window 1371721 20 (234240987 / 200000) (146400617 / 125000) (1413157669 / 100000000)
      (706578837 / 50000000) (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel)
  have hz : CorrectedBoundary 1371721 (147) :=
    (fixedShort_ticks_08 psiTick_after_07).2.2.2.2.2.2.2.2.2.2.2.2.1
  refine
    mid_row_22_valid.box_span (by decide +kernel) hrh (ShortRow.arc_prefix (mid_22_prefix le_rfl)) h
      hz 1413 202 685 (228083523 / 100000) (228366521 / 100000) 9 (by decide) (by decide)
      (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ?_
  rw [ShortRow.boxBase, ShortRow.arcCredit, left1413, right1413]
  decide +kernel

private theorem cell1375168 (hrh : RiemannHypothesis) :
    MassSpan SignedMassAbove ((228366521 / 100000 : ℚ) : ℝ) ((7144966 / 3125 : ℚ) : ℝ) := by
  have h :=
    cut_window 1375168 20 (1172675573 / 1000000) (586337787 / 500000) (353352161 / 25000000)
      (1413408649 / 100000000) (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel)
  have hz : CorrectedBoundary 1375168 (182) :=
    (fixedShort_ticks_08 psiTick_after_07).2.2.2.2.2.2.2.2.2.2.2.2.2.1
  refine
    mid_row_22_valid.box_span (by decide +kernel) hrh (ShortRow.arc_prefix (mid_22_prefix le_rfl)) h
      hz 1413 202 685 (228366521 / 100000) (7144966 / 3125) 9 (by decide) (by decide) (by decide)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ?_
  rw [ShortRow.boxBase, ShortRow.arcCredit, left1413, right1413]
  decide +kernel

private theorem cell1378490 (hrh : RiemannHypothesis) :
    MassSpan SignedMassAbove ((7144966 / 3125 : ℚ) : ℝ) ((4578253 / 2000 : ℚ) : ℝ) := by
  have h :=
    cut_window 1378490 20 (1174091137 / 1000000) (587045569 / 500000) (1413649923 / 100000000)
      (176706241 / 12500000) (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel)
  have hz : CorrectedBoundary 1378490 (86) :=
    (fixedShort_ticks_08 psiTick_after_07).2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  refine
    mid_row_22_valid.box_span (by decide +kernel) hrh (ShortRow.arc_prefix (mid_22_prefix le_rfl)) h
      hz 1413 202 685 (7144966 / 3125) (4578253 / 2000) 9 (by decide) (by decide) (by decide)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ?_
  rw [ShortRow.boxBase, ShortRow.arcCredit, left1413, right1413]
  decide +kernel

/-- The fixed cuts on row 22 cover the closed interval from
2238.97346 to 2289.1265. Each cut uses its own signed psi bound. -/
theorem fixed_cuts_1321236 (hrh : RiemannHypothesis) :
    MassSpan SignedMassAbove 2238.97346 2289.1265 := by
  have h := cell1321236 hrh
  have h := h.join (cell1325038 hrh)
  have h := h.join (cell1329193 hrh)
  have h := h.join (cell1333245 hrh)
  have h := h.join (cell1337267 hrh)
  have h := h.join (cell1341189 hrh)
  have h := h.join (cell1345255 hrh)
  have h := h.join (cell1349297 hrh)
  have h := h.join (cell1353176 hrh)
  have h := h.join (cell1356941 hrh)
  have h := h.join (cell1360816 hrh)
  have h := h.join (cell1364514 hrh)
  have h := h.join (cell1368205 hrh)
  have h := h.join (cell1371721 hrh)
  have h := h.join (cell1375168 hrh)
  have h := h.join (cell1378490 hrh)
  norm_num only at h ⊢
  exact h

end PseudoPrime.PrimeTestBounds.MillerRabin
