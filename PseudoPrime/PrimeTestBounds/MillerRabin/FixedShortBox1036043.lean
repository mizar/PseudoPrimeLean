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

/-! # Fixed cuts from 1036043 to 1070046 on row 20 -/

@[expose] public section

namespace PseudoPrime.PrimeTestBounds.MillerRabin

private theorem left1385 :
    midRow20.midSum true 1210 175 = 66048128667045964398572678934077240751901147168 := by
  decide +kernel

private theorem right1385 :
    midRow20.midSum false 1386 713 = -11899134619775869320677938102222879281484718520 := by
  decide +kernel

private theorem cell1036043 (hrh : RiemannHypothesis) :
    MassSpan SignedMassAbove ((4964303 / 2500 : ℚ) : ℝ) ((9937791 / 5000 : ℚ) : ℝ) := by
  have h :=
    cut_window 1036043 20 (508930987 / 500000) (40714479 / 40000) (692545959 / 50000000)
      (1385091923 / 100000000) (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel)
  have hz : CorrectedBoundary 1036043 (30) :=
    (fixedShort_ticks_01 psiTick_million).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  refine
    mid_row_20_valid.box_span (by decide +kernel) hrh (ShortRow.arc_prefix (mid_20_prefix le_rfl)) h
      hz 1385 174 713 (4964303 / 2500) (9937791 / 5000) 9 (by decide) (by decide) (by decide)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ?_
  rw [ShortRow.boxBase, ShortRow.arcCredit, left1385, right1385]
  decide +kernel

private theorem cell1037987 (hrh : RiemannHypothesis) :
    MassSpan SignedMassAbove ((9937791 / 5000 : ℚ) : ℝ) ((99472853 / 50000 : ℚ) : ℝ) := by
  have h :=
    cut_window 1037987 20 (101881647 / 100000) (1018816471 / 1000000) (1385279379 / 100000000)
      (173159923 / 12500000) (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel)
  have hz : CorrectedBoundary 1037987 (48) :=
    (fixedShort_ticks_01 psiTick_million).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2
  refine
    mid_row_20_valid.box_span (by decide +kernel) hrh (ShortRow.arc_prefix (mid_20_prefix le_rfl)) h
      hz 1385 174 713 (9937791 / 5000) (99472853 / 50000) 9 (by decide) (by decide) (by decide)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ?_
  rw [ShortRow.boxBase, ShortRow.arcCredit, left1385, right1385]
  decide +kernel

private theorem cell1039998 (hrh : RiemannHypothesis) :
    MassSpan SignedMassAbove ((99472853 / 50000 : ℚ) : ℝ) ((199127581 / 100000 : ℚ) : ℝ) := by
  have h :=
    cut_window 1039998 20 (509901461 / 500000) (1019802923 / 1000000) (346368233 / 25000000)
      (1385472937 / 100000000) (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel)
  have hz : CorrectedBoundary 1039998 (207) := (fixedShort_ticks_02 psiTick_after_01).2.1
  refine
    mid_row_20_valid.box_span (by decide +kernel) hrh (ShortRow.arc_prefix (mid_20_prefix le_rfl)) h
      hz 1385 174 713 (99472853 / 50000) (199127581 / 100000) 9 (by decide) (by decide) (by decide)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ?_
  rw [ShortRow.boxBase, ShortRow.arcCredit, left1385, right1385]
  decide +kernel

private theorem cell1041926 (hrh : RiemannHypothesis) :
    MassSpan SignedMassAbove ((199127581 / 100000 : ℚ) : ℝ) ((19932887 / 10000 : ℚ) : ℝ) := by
  have h :=
    cut_window 1041926 20 (204149553 / 200000) (510373883 / 500000) (692829073 / 50000000)
      (1385658151 / 100000000) (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel)
  have hz : CorrectedBoundary 1041926 (86) := (fixedShort_ticks_02 psiTick_after_01).2.2.1
  refine
    mid_row_20_valid.box_span (by decide +kernel) hrh (ShortRow.arc_prefix (mid_20_prefix le_rfl)) h
      hz 1385 174 713 (199127581 / 100000) (19932887 / 10000) 9 (by decide) (by decide) (by decide)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ?_
  rw [ShortRow.boxBase, ShortRow.arcCredit, left1385, right1385]
  decide +kernel

private theorem cell1044062 (hrh : RiemannHypothesis) :
    MassSpan SignedMassAbove ((19932887 / 10000 : ℚ) : ℝ) ((199534311 / 100000 : ℚ) : ℝ) := by
  have h :=
    cut_window 1044062 20 (1021793521 / 1000000) (510896761 / 500000) (1385862941 / 100000000)
      (692931473 / 50000000) (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel)
  have hz : CorrectedBoundary 1044062 (122) := (fixedShort_ticks_02 psiTick_after_01).2.2.2.1
  refine
    mid_row_20_valid.box_span (by decide +kernel) hrh (ShortRow.arc_prefix (mid_20_prefix le_rfl)) h
      hz 1385 174 713 (19932887 / 10000) (199534311 / 100000) 9 (by decide) (by decide) (by decide)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ?_
  rw [ShortRow.boxBase, ShortRow.arcCredit, left1385, right1385]
  decide +kernel

private theorem left1386 :
    midRow20.midSum true 1210 176 = 66429872554188465819929777569319736871073853708 := by
  exact ShortRow.mid_forward left1385 (k := 1385) (by decide) (by decide +kernel)

private theorem right1386 :
    midRow20.midSum false 1387 712 = -11771873468316150590858245049969361224236994420 := by
  exact ShortRow.mid_backward (k := 1386) (i := 712) right1385 (by decide +kernel)

private theorem cell1046244 (hrh : RiemannHypothesis) :
    MassSpan SignedMassAbove ((199534311 / 100000 : ℚ) : ℝ) ((49938357 / 25000 : ℚ) : ℝ) := by
  have h :=
    cut_window 1046244 20 (511430347 / 500000) (204572139 / 200000) (693035857 / 50000000)
      (1386071719 / 100000000) (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel)
  have hz : CorrectedBoundary 1046244 (60) := (fixedShort_ticks_02 psiTick_after_01).2.2.2.2.1
  refine
    mid_row_20_valid.box_span (by decide +kernel) hrh (ShortRow.arc_prefix (mid_20_prefix le_rfl)) h
      hz 1386 175 712 (199534311 / 100000) (49938357 / 25000) 9 (by decide) (by decide) (by decide)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ?_
  rw [ShortRow.boxBase, ShortRow.arcCredit, left1386, right1386]
  decide +kernel

private theorem cell1048574 (hrh : RiemannHypothesis) :
    MassSpan SignedMassAbove ((49938357 / 25000 : ℚ) : ℝ) ((24996501 / 12500 : ℚ) : ℝ) := by
  have h :=
    cut_window 1048574 20 (1023999023 / 1000000) (63999939 / 62500) (173286771 / 12500000)
      (1386294173 / 100000000) (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel)
  have hz : CorrectedBoundary 1048574 (142) := (fixedShort_ticks_02 psiTick_after_01).2.2.2.2.2.1
  refine
    mid_row_20_valid.box_span (by decide +kernel) hrh (ShortRow.arc_prefix (mid_20_prefix le_rfl)) h
      hz 1386 175 712 (49938357 / 25000) (24996501 / 12500) 9 (by decide) (by decide) (by decide)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ?_
  rw [ShortRow.boxBase, ShortRow.arcCredit, left1386, right1386]
  decide +kernel

private theorem cell1050901 (hrh : RiemannHypothesis) :
    MassSpan SignedMassAbove ((24996501 / 12500 : ℚ) : ℝ) ((200195319 / 100000 : ℚ) : ℝ) := by
  have h :=
    cut_window 1050901 20 (8201077 / 8000) (512567313 / 500000) (693257921 / 50000000)
      (1386515847 / 100000000) (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel)
  have hz : CorrectedBoundary 1050901 (167) := (fixedShort_ticks_02 psiTick_after_01).2.2.2.2.2.2.1
  refine
    mid_row_20_valid.box_span (by decide +kernel) hrh (ShortRow.arc_prefix (mid_20_prefix le_rfl)) h
      hz 1386 175 712 (24996501 / 12500) (200195319 / 100000) 9 (by decide) (by decide) (by decide)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ?_
  rw [ShortRow.boxBase, ShortRow.arcCredit, left1386, right1386]
  decide +kernel

private theorem cell1053281 (hrh : RiemannHypothesis) :
    MassSpan SignedMassAbove ((200195319 / 100000 : ℚ) : ℝ) ((200415361 / 100000 : ℚ) : ℝ) := by
  have h :=
    cut_window 1053281 20 (1026294791 / 1000000) (128286849 / 125000) (1386742059 / 100000000)
      (86671379 / 6250000) (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel)
  have hz : CorrectedBoundary 1053281 (270) :=
    (fixedShort_ticks_02 psiTick_after_01).2.2.2.2.2.2.2.1
  refine
    mid_row_20_valid.box_span (by decide +kernel) hrh (ShortRow.arc_prefix (mid_20_prefix le_rfl)) h
      hz 1386 175 712 (200195319 / 100000) (200415361 / 100000) 9 (by decide) (by decide)
      (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ?_
  rw [ShortRow.boxBase, ShortRow.arcCredit, left1386, right1386]
  decide +kernel

private theorem cell1055629 (hrh : RiemannHypothesis) :
    MassSpan SignedMassAbove ((200415361 / 100000 : ℚ) : ℝ) ((100318109 / 50000 : ℚ) : ℝ) := by
  have h :=
    cut_window 1055629 20 (41097523 / 40000) (256859519 / 250000) (1386964733 / 100000000)
      (693482369 / 50000000) (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel)
  have hz : CorrectedBoundary 1055629 (327) :=
    (fixedShort_ticks_02 psiTick_after_01).2.2.2.2.2.2.2.2.1
  refine
    mid_row_20_valid.box_span (by decide +kernel) hrh (ShortRow.arc_prefix (mid_20_prefix le_rfl)) h
      hz 1386 175 712 (200415361 / 100000) (100318109 / 50000) 9 (by decide) (by decide) (by decide)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ?_
  rw [ShortRow.boxBase, ShortRow.arcCredit, left1386, right1386]
  decide +kernel

private theorem left1387 :
    midRow20.midSum true 1210 177 = 66810333894631622043284297396482463925153436952 := by
  exact ShortRow.mid_forward left1386 (k := 1386) (by decide) (by decide +kernel)

private theorem right1387 :
    midRow20.midSum false 1388 711 = -11645039857760045417876780842953710859882798164 := by
  exact ShortRow.mid_backward (k := 1387) (i := 711) right1386 (by decide +kernel)

private theorem cell1057988 (hrh : RiemannHypothesis) :
    MassSpan SignedMassAbove ((100318109 / 50000 : ℚ) : ℝ) ((40170997 / 20000 : ℚ) : ℝ) := by
  have h :=
    cut_window 1057988 20 (257146359 / 250000) (1028585437 / 1000000) (86699247 / 6250000)
      (1387187957 / 100000000) (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel)
  have hz : CorrectedBoundary 1057988 (409) :=
    (fixedShort_ticks_02 psiTick_after_01).2.2.2.2.2.2.2.2.2.1
  refine
    mid_row_20_valid.box_span (by decide +kernel) hrh (ShortRow.arc_prefix (mid_20_prefix le_rfl)) h
      hz 1387 176 711 (100318109 / 50000) (40170997 / 20000) 9 (by decide) (by decide) (by decide)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ?_
  rw [ShortRow.boxBase, ShortRow.arcCredit, left1387, right1387]
  decide +kernel

private theorem cell1060327 (hrh : RiemannHypothesis) :
    MassSpan SignedMassAbove ((40170997 / 20000 : ℚ) : ℝ) ((100542607 / 50000 : ℚ) : ℝ) := by
  have h :=
    cut_window 1060327 20 (1029721807 / 1000000) (64357613 / 62500) (346852197 / 25000000)
      (1387408793 / 100000000) (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel)
  have hz : CorrectedBoundary 1060327 (349) :=
    (fixedShort_ticks_02 psiTick_after_01).2.2.2.2.2.2.2.2.2.2.1
  refine
    mid_row_20_valid.box_span (by decide +kernel) hrh (ShortRow.arc_prefix (mid_20_prefix le_rfl)) h
      hz 1387 176 711 (40170997 / 20000) (100542607 / 50000) 9 (by decide) (by decide) (by decide)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ?_
  rw [ShortRow.boxBase, ShortRow.arcCredit, left1387, right1387]
  decide +kernel

private theorem cell1062792 (hrh : RiemannHypothesis) :
    MassSpan SignedMassAbove ((100542607 / 50000 : ℚ) : ℝ) ((6290506 / 3125 : ℚ) : ℝ) := by
  have h :=
    cut_window 1062792 20 (1030918037 / 1000000) (515459019 / 500000) (693820497 / 50000000)
      (1387640999 / 100000000) (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel)
  have hz : CorrectedBoundary 1062792 (600) :=
    (fixedShort_ticks_02 psiTick_after_01).2.2.2.2.2.2.2.2.2.2.2.1
  refine
    mid_row_20_valid.box_span (by decide +kernel) hrh (ShortRow.arc_prefix (mid_20_prefix le_rfl)) h
      hz 1387 176 711 (100542607 / 50000) (6290506 / 3125) 9 (by decide) (by decide) (by decide)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ?_
  rw [ShortRow.boxBase, ShortRow.arcCredit, left1387, right1387]
  decide +kernel

private theorem cell1065053 (hrh : RiemannHypothesis) :
    MassSpan SignedMassAbove ((6290506 / 3125 : ℚ) : ℝ) ((40306221 / 20000 : ℚ) : ℝ) := by
  have h :=
    cut_window 1065053 20 (20640281 / 20000) (1032014051 / 1000000) (138785351 / 10000000)
      (277570703 / 20000000) (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel)
  have hz : CorrectedBoundary 1065053 (403) :=
    (fixedShort_ticks_02 psiTick_after_01).2.2.2.2.2.2.2.2.2.2.2.2.1
  refine
    mid_row_20_valid.box_span (by decide +kernel) hrh (ShortRow.arc_prefix (mid_20_prefix le_rfl)) h
      hz 1387 176 711 (6290506 / 3125) (40306221 / 20000) 9 (by decide) (by decide) (by decide)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ?_
  rw [ShortRow.boxBase, ShortRow.arcCredit, left1387, right1387]
  decide +kernel

private theorem left1388 :
    midRow20.midSum true 1210 178 = 67189490238458547915945420649255494857244256144 := by
  exact ShortRow.mid_forward left1387 (k := 1387) (by decide) (by decide +kernel)

private theorem right1388 :
    midRow20.midSum false 1389 710 = -11518641271413182175406926492621395938422135052 := by
  exact ShortRow.mid_backward (k := 1388) (i := 710) right1387 (by decide +kernel)

private theorem cell1067574 (hrh : RiemannHypothesis) :
    MassSpan SignedMassAbove ((40306221 / 20000 : ℚ) : ℝ) ((40352253 / 20000 : ℚ) : ℝ) := by
  have h :=
    cut_window 1067574 20 (516617363 / 500000) (1033234727 / 1000000) (347022483 / 25000000)
      (1388089937 / 100000000) (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel)
  have hz : CorrectedBoundary 1067574 (499) :=
    (fixedShort_ticks_02 psiTick_after_01).2.2.2.2.2.2.2.2.2.2.2.2.2.1
  refine
    mid_row_20_valid.box_span (by decide +kernel) hrh (ShortRow.arc_prefix (mid_20_prefix le_rfl)) h
      hz 1388 177 710 (40306221 / 20000) (40352253 / 20000) 9 (by decide) (by decide) (by decide)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ?_
  rw [ShortRow.boxBase, ShortRow.arcCredit, left1388, right1388]
  decide +kernel

private theorem cell1070046 (hrh : RiemannHypothesis) :
    MassSpan SignedMassAbove ((40352253 / 20000 : ℚ) : ℝ) ((202005951 / 100000 : ℚ) : ℝ) := by
  have h :=
    cut_window 1070046 20 (1034430277 / 1000000) (517215139 / 500000) (1388321217 / 100000000)
      (694160611 / 50000000) (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel)
  have hz : CorrectedBoundary 1070046 (392) :=
    (fixedShort_ticks_02 psiTick_after_01).2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  refine
    mid_row_20_valid.box_span (by decide +kernel) hrh (ShortRow.arc_prefix (mid_20_prefix le_rfl)) h
      hz 1388 177 710 (40352253 / 20000) (202005951 / 100000) 9 (by decide) (by decide) (by decide)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ?_
  rw [ShortRow.boxBase, ShortRow.arcCredit, left1388, right1388]
  decide +kernel

/-- The fixed cuts on row 20 cover the closed interval from
1985.7212 to 2020.05951. Each cut uses its own signed psi bound. -/
theorem fixed_cuts_1036043 (hrh : RiemannHypothesis) :
    MassSpan SignedMassAbove 1985.7212 2020.05951 := by
  have h := cell1036043 hrh
  have h := h.join (cell1037987 hrh)
  have h := h.join (cell1039998 hrh)
  have h := h.join (cell1041926 hrh)
  have h := h.join (cell1044062 hrh)
  have h := h.join (cell1046244 hrh)
  have h := h.join (cell1048574 hrh)
  have h := h.join (cell1050901 hrh)
  have h := h.join (cell1053281 hrh)
  have h := h.join (cell1055629 hrh)
  have h := h.join (cell1057988 hrh)
  have h := h.join (cell1060327 hrh)
  have h := h.join (cell1062792 hrh)
  have h := h.join (cell1065053 hrh)
  have h := h.join (cell1067574 hrh)
  have h := h.join (cell1070046 hrh)
  norm_num only at h ⊢
  exact h

end PseudoPrime.PrimeTestBounds.MillerRabin
