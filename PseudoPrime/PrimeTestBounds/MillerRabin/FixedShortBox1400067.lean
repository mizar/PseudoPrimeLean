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

/-! # Fixed cuts from 1400067 to 1453433 on row 23 -/

@[expose] public section

namespace PseudoPrime.PrimeTestBounds.MillerRabin

private theorem left1415 :
    midRow23.midSum true 1210 205 = 86093103276342130518856654660614435903977091920 := by
  decide +kernel

private theorem right1415 :
    midRow23.midSum false 1416 683 = -13759505625753456423663305152921565702012207168 := by
  decide +kernel

private theorem cell1400067 (hrh : RiemannHypothesis) :
    MassSpan SignedMassAbove ((115200081 / 50000 : ℚ) : ℝ) ((46132251 / 20000 : ℚ) : ℝ) := by
  have h :=
    cut_window 1400067 21 (295811067 / 250000) (1183244269 / 1000000) (1415203063 / 100000000)
      (353800767 / 25000000) (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel)
  have hz : CorrectedBoundary 1400067 (-310) := (fixedShort_ticks_09 psiTick_after_08).2.2.2.2.2.1
  refine
    mid_row_23_valid.box_span (by decide +kernel) hrh (ShortRow.arc_prefix (mid_23_prefix le_rfl)) h
      hz 1415 204 683 (115200081 / 50000) (46132251 / 20000) 9 (by decide) (by decide) (by decide)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ?_
  rw [ShortRow.boxBase, ShortRow.arcCredit, left1415, right1415]
  decide +kernel

private theorem cell1403280 (hrh : RiemannHypothesis) :
    MassSpan SignedMassAbove ((46132251 / 20000 : ℚ) : ℝ) ((115454113 / 50000 : ℚ) : ℝ) := by
  have h :=
    cut_window 1403280 21 (592300599 / 500000) (1184601199 / 1000000) (1415432289 / 100000000)
      (707716147 / 50000000) (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel)
  have hz : CorrectedBoundary 1403280 (-58) := (fixedShort_ticks_09 psiTick_after_08).2.2.2.2.2.2.1
  refine
    mid_row_23_valid.box_span (by decide +kernel) hrh (ShortRow.arc_prefix (mid_23_prefix le_rfl)) h
      hz 1415 204 683 (46132251 / 20000) (115454113 / 50000) 9 (by decide) (by decide) (by decide)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ?_
  rw [ShortRow.boxBase, ShortRow.arcCredit, left1415, right1415]
  decide +kernel

private theorem cell1406323 (hrh : RiemannHypothesis) :
    MassSpan SignedMassAbove ((115454113 / 50000 : ℚ) : ℝ) ((23115583 / 10000 : ℚ) : ℝ) := by
  have h :=
    cut_window 1406323 21 (1185884901 / 1000000) (592942451 / 500000) (1415648903 / 100000000)
      (353912227 / 25000000) (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel)
  have hz : CorrectedBoundary 1406323 (37) := (fixedShort_ticks_09 psiTick_after_08).2.2.2.2.2.2.2.1
  refine
    mid_row_23_valid.box_span (by decide +kernel) hrh (ShortRow.arc_prefix (mid_23_prefix le_rfl)) h
      hz 1415 204 683 (115454113 / 50000) (23115583 / 10000) 9 (by decide) (by decide) (by decide)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ?_
  rw [ShortRow.boxBase, ShortRow.arcCredit, left1415, right1415]
  decide +kernel

private theorem cell1409377 (hrh : RiemannHypothesis) :
    MassSpan SignedMassAbove ((23115583 / 10000 : ℚ) : ℝ) ((115708219 / 50000 : ℚ) : ℝ) := by
  have h :=
    cut_window 1409377 21 (1187171849 / 1000000) (23743437 / 20000) (141586583 / 10000000)
      (283173167 / 20000000) (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel)
  have hz : CorrectedBoundary 1409377 (4) :=
    (fixedShort_ticks_09 psiTick_after_08).2.2.2.2.2.2.2.2.1
  refine
    mid_row_23_valid.box_span (by decide +kernel) hrh (ShortRow.arc_prefix (mid_23_prefix le_rfl)) h
      hz 1415 204 683 (23115583 / 10000) (115708219 / 50000) 9 (by decide) (by decide) (by decide)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ?_
  rw [ShortRow.boxBase, ShortRow.arcCredit, left1415, right1415]
  decide +kernel

private theorem left1416 :
    midRow23.midSum true 1210 206 = 86536742023197069247045185592606863792309431644 := by
  exact ShortRow.mid_forward left1415 (k := 1415) (by decide) (by decide +kernel)

private theorem right1416 :
    midRow23.midSum false 1417 682 = -13611612813604100283829842839509533141224995324 := by
  exact ShortRow.mid_backward (k := 1416) (i := 682) right1415 (by decide +kernel)

private theorem cell1412594 (hrh : RiemannHypothesis) :
    MassSpan SignedMassAbove ((115708219 / 50000 : ℚ) : ℝ) ((115846219 / 50000 : ℚ) : ℝ) := by
  have h :=
    cut_window 1412594 21 (1188525977 / 1000000) (594262989 / 500000) (708046913 / 50000000)
      (1416093831 / 100000000) (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel)
  have hz : CorrectedBoundary 1412594 (-54) :=
    (fixedShort_ticks_09 psiTick_after_08).2.2.2.2.2.2.2.2.2.1
  refine
    mid_row_23_valid.box_span (by decide +kernel) hrh (ShortRow.arc_prefix (mid_23_prefix le_rfl)) h
      hz 1416 205 682 (115708219 / 50000) (115846219 / 50000) 9 (by decide) (by decide) (by decide)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ?_
  rw [ShortRow.boxBase, ShortRow.arcCredit, left1416, right1416]
  decide +kernel

private theorem cell1416006 (hrh : RiemannHypothesis) :
    MassSpan SignedMassAbove ((115846219 / 50000 : ℚ) : ℝ) ((28994309 / 12500 : ℚ) : ℝ) := by
  have h :=
    cut_window 1416006 21 (1189960503 / 1000000) (148745063 / 125000) (1416335077 / 100000000)
      (708167541 / 50000000) (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel)
  have hz : CorrectedBoundary 1416006 (184) :=
    (fixedShort_ticks_09 psiTick_after_08).2.2.2.2.2.2.2.2.2.2.1
  refine
    mid_row_23_valid.box_span (by decide +kernel) hrh (ShortRow.arc_prefix (mid_23_prefix le_rfl)) h
      hz 1416 205 682 (115846219 / 50000) (28994309 / 12500) 9 (by decide) (by decide) (by decide)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ?_
  rw [ShortRow.boxBase, ShortRow.arcCredit, left1416, right1416]
  decide +kernel

private theorem cell1419249 (hrh : RiemannHypothesis) :
    MassSpan SignedMassAbove ((28994309 / 12500 : ℚ) : ℝ) ((232212319 / 100000 : ℚ) : ℝ) := by
  have h :=
    cut_window 1419249 21 (595661187 / 500000) (9530579 / 8000) (1416563839 / 100000000)
      (354140961 / 25000000) (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel)
  have hz : CorrectedBoundary 1419249 (314) :=
    (fixedShort_ticks_09 psiTick_after_08).2.2.2.2.2.2.2.2.2.2.2.1
  refine
    mid_row_23_valid.box_span (by decide +kernel) hrh (ShortRow.arc_prefix (mid_23_prefix le_rfl)) h
      hz 1416 205 682 (28994309 / 12500) (232212319 / 100000) 9 (by decide) (by decide) (by decide)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ?_
  rw [ShortRow.boxBase, ShortRow.arcCredit, left1416, right1416]
  decide +kernel

private theorem cell1422443 (hrh : RiemannHypothesis) :
    MassSpan SignedMassAbove ((232212319 / 100000 : ℚ) : ℝ) ((232475623 / 100000 : ℚ) : ℝ) := by
  have h :=
    cut_window 1422443 21 (298165537 / 250000) (1192662149 / 1000000) (283357727 / 20000000)
      (8854929 / 625000) (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel)
  have hz : CorrectedBoundary 1422443 (340) :=
    (fixedShort_ticks_09 psiTick_after_08).2.2.2.2.2.2.2.2.2.2.2.2.1
  refine
    mid_row_23_valid.box_span (by decide +kernel) hrh (ShortRow.arc_prefix (mid_23_prefix le_rfl)) h
      hz 1416 205 682 (232212319 / 100000) (232475623 / 100000) 9 (by decide) (by decide)
      (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ?_
  rw [ShortRow.boxBase, ShortRow.arcCredit, left1416, right1416]
  decide +kernel

private theorem left1417 :
    midRow23.midSum true 1210 207 = 86978876578315302441666229949125595172869179292 := by
  exact ShortRow.mid_forward left1416 (k := 1416) (by decide) (by decide +kernel)

private theorem right1417 :
    midRow23.midSum false 1418 681 = -13464221424137387235288460535080729355379490444 := by
  exact ShortRow.mid_backward (k := 1417) (i := 681) right1416 (by decide +kernel)

private theorem cell1425709 (hrh : RiemannHypothesis) :
    MassSpan SignedMassAbove ((232475623 / 100000 : ℚ) : ℝ) ((9310147 / 4000 : ℚ) : ℝ) := by
  have h :=
    cut_window 1425709 21 (1194030569 / 1000000) (119403057 / 100000) (1417017977 / 100000000)
      (708508991 / 50000000) (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel)
  have hz : CorrectedBoundary 1425709 (269) :=
    (fixedShort_ticks_09 psiTick_after_08).2.2.2.2.2.2.2.2.2.2.2.2.2.1
  refine
    mid_row_23_valid.box_span (by decide +kernel) hrh (ShortRow.arc_prefix (mid_23_prefix le_rfl)) h
      hz 1417 206 681 (232475623 / 100000) (9310147 / 4000) 9 (by decide) (by decide) (by decide)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ?_
  rw [ShortRow.boxBase, ShortRow.arcCredit, left1417, right1417]
  decide +kernel

private theorem cell1429162 (hrh : RiemannHypothesis) :
    MassSpan SignedMassAbove ((9310147 / 4000 : ℚ) : ℝ) ((233043281 / 100000 : ℚ) : ℝ) := by
  have h :=
    cut_window 1429162 21 (1195475637 / 1000000) (597737819 / 500000) (1417259879 / 100000000)
      (354314971 / 25000000) (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel)
  have hz : CorrectedBoundary 1429162 (229) :=
    (fixedShort_ticks_09 psiTick_after_08).2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  refine
    mid_row_23_valid.box_span (by decide +kernel) hrh (ShortRow.arc_prefix (mid_23_prefix le_rfl)) h
      hz 1417 206 681 (9310147 / 4000) (233043281 / 100000) 9 (by decide) (by decide) (by decide)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ?_
  rw [ShortRow.boxBase, ShortRow.arcCredit, left1417, right1417]
  decide +kernel

private theorem cell1432763 (hrh : RiemannHypothesis) :
    MassSpan SignedMassAbove ((233043281 / 100000 : ℚ) : ℝ) ((233354177 / 100000 : ℚ) : ℝ) := by
  have h :=
    cut_window 1432763 21 (239396157 / 200000) (598490393 / 500000) (177188941 / 12500000)
      (1417511533 / 100000000) (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel)
  have hz : CorrectedBoundary 1432763 (87) :=
    (fixedShort_ticks_09 psiTick_after_08).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  refine
    mid_row_23_valid.box_span (by decide +kernel) hrh (ShortRow.arc_prefix (mid_23_prefix le_rfl)) h
      hz 1417 206 681 (233043281 / 100000) (233354177 / 100000) 9 (by decide) (by decide)
      (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ?_
  rw [ShortRow.boxBase, ShortRow.arcCredit, left1417, right1417]
  decide +kernel

private theorem cell1436634 (hrh : RiemannHypothesis) :
    MassSpan SignedMassAbove ((233354177 / 100000 : ℚ) : ℝ) ((233686057 / 100000 : ℚ) : ℝ) := by
  have h :=
    cut_window 1436634 21 (1198596679 / 1000000) (29964917 / 25000) (1417781341 / 100000000)
      (708890673 / 50000000) (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel)
  have hz : CorrectedBoundary 1436634 (-54) :=
    (fixedShort_ticks_09 psiTick_after_08).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2
  refine
    mid_row_23_valid.box_span (by decide +kernel) hrh (ShortRow.arc_prefix (mid_23_prefix le_rfl)) h
      hz 1417 206 681 (233354177 / 100000) (233686057 / 100000) 9 (by decide) (by decide)
      (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ?_
  rw [ShortRow.boxBase, ShortRow.arcCredit, left1417, right1417]
  decide +kernel

private theorem left1418 :
    midRow23.midSum true 1210 208 = 87419480714645190217301523413291402516117245708 := by
  exact ShortRow.mid_forward left1417 (k := 1417) (by decide) (by decide +kernel)

private theorem right1418 :
    midRow23.midSum false 1419 680 = -13317340199703863892258429305236771572295154164 := by
  exact ShortRow.mid_backward (k := 1418) (i := 680) right1417 (by decide +kernel)

private theorem cell1440772 (hrh : RiemannHypothesis) :
    MassSpan SignedMassAbove ((233686057 / 100000 : ℚ) : ℝ) ((234021447 / 100000 : ℚ) : ℝ) := by
  have h :=
    cut_window 1440772 21 (1200321623 / 1000000) (150040203 / 125000) (1418068961 / 100000000)
      (709034483 / 50000000) (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel)
  have hz : CorrectedBoundary 1440772 (-21) := (fixedShort_ticks_10 psiTick_after_09).2.1
  refine
    mid_row_23_valid.box_span (by decide +kernel) hrh (ShortRow.arc_prefix (mid_23_prefix le_rfl)) h
      hz 1418 207 680 (233686057 / 100000) (234021447 / 100000) 9 (by decide) (by decide)
      (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ?_
  rw [ShortRow.boxBase, ShortRow.arcCredit, left1418, right1418]
  decide +kernel

private theorem cell1444959 (hrh : RiemannHypothesis) :
    MassSpan SignedMassAbove ((234021447 / 100000 : ℚ) : ℝ) ((117178263 / 50000 : ℚ) : ℝ) := by
  have h :=
    cut_window 1444959 21 (601032237 / 500000) (48082579 / 40000) (354589787 / 25000000)
      (1418359153 / 100000000) (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel)
  have hz : CorrectedBoundary 1444959 (43) := (fixedShort_ticks_10 psiTick_after_09).2.2.1
  refine
    mid_row_23_valid.box_span (by decide +kernel) hrh (ShortRow.arc_prefix (mid_23_prefix le_rfl)) h
      hz 1418 207 680 (234021447 / 100000) (117178263 / 50000) 9 (by decide) (by decide) (by decide)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ?_
  rw [ShortRow.boxBase, ShortRow.arcCredit, left1418, right1418]
  decide +kernel

private theorem cell1449149 (hrh : RiemannHypothesis) :
    MassSpan SignedMassAbove ((117178263 / 50000 : ℚ) : ℝ) ((46939729 / 20000 : ℚ) : ℝ) := by
  have h :=
    cut_window 1449149 21 (1203806047 / 1000000) (37618939 / 31250) (709324351 / 50000000)
      (1418648707 / 100000000) (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel)
  have hz : CorrectedBoundary 1449149 (24) := (fixedShort_ticks_10 psiTick_after_09).2.2.2.1
  refine
    mid_row_23_valid.box_span (by decide +kernel) hrh (ShortRow.arc_prefix (mid_23_prefix le_rfl)) h
      hz 1418 207 680 (117178263 / 50000) (46939729 / 20000) 9 (by decide) (by decide) (by decide)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ?_
  rw [ShortRow.boxBase, ShortRow.arcCredit, left1418, right1418]
  decide +kernel

private theorem cell1453433 (hrh : RiemannHypothesis) :
    MassSpan SignedMassAbove ((46939729 / 20000 : ℚ) : ℝ) ((235047503 / 100000 : ℚ) : ℝ) := by
  have h :=
    cut_window 1453433 21 (120558409 / 100000) (1205584091 / 1000000) (88683993 / 6250000)
      (1418943893 / 100000000) (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel)
  have hz : CorrectedBoundary 1453433 (0) := (fixedShort_ticks_10 psiTick_after_09).2.2.2.2.1
  refine
    mid_row_23_valid.box_span (by decide +kernel) hrh (ShortRow.arc_prefix (mid_23_prefix le_rfl)) h
      hz 1418 207 680 (46939729 / 20000) (235047503 / 100000) 9 (by decide) (by decide) (by decide)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ?_
  rw [ShortRow.boxBase, ShortRow.arcCredit, left1418, right1418]
  decide +kernel

/-- The fixed cuts on row 23 cover the closed interval from
2304.00162 to 2350.47503. Each cut uses its own signed psi bound. -/
theorem fixed_cuts_1400067 (hrh : RiemannHypothesis) :
    MassSpan SignedMassAbove 2304.00162 2350.47503 := by
  have h := cell1400067 hrh
  have h := h.join (cell1403280 hrh)
  have h := h.join (cell1406323 hrh)
  have h := h.join (cell1409377 hrh)
  have h := h.join (cell1412594 hrh)
  have h := h.join (cell1416006 hrh)
  have h := h.join (cell1419249 hrh)
  have h := h.join (cell1422443 hrh)
  have h := h.join (cell1425709 hrh)
  have h := h.join (cell1429162 hrh)
  have h := h.join (cell1432763 hrh)
  have h := h.join (cell1436634 hrh)
  have h := h.join (cell1440772 hrh)
  have h := h.join (cell1444959 hrh)
  have h := h.join (cell1449149 hrh)
  have h := h.join (cell1453433 hrh)
  norm_num only at h ⊢
  exact h

end PseudoPrime.PrimeTestBounds.MillerRabin
