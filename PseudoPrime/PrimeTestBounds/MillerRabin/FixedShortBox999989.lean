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

/-! # Fixed cuts from 999989 to 1034045 on row 19 -/

@[expose] public section

namespace PseudoPrime.PrimeTestBounds.MillerRabin

private theorem left1381 :
    midRow19.midSum true 1210 171 = 62184712401989014866678036837043372415723469904 := by
  decide +kernel

private theorem right1381 :
    midRow19.midSum false 1382 717 = -10603261653360665647069331278294191033407419464 := by
  decide +kernel

private theorem cell999989 (hrh : RiemannHypothesis) :
    MassSpan SignedMassAbove ((19513281 / 10000 : ℚ) : ℝ) ((48832841 / 25000 : ℚ) : ℝ) := by
  have h :=
    cut_window 999989 20 (999994499 / 1000000) (1999989 / 2000) (1381549953 / 100000000)
      (690774979 / 50000000) (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel)
  have hz : CorrectedBoundary 999989 (716) := correctedBoundary_early.2
  refine
    mid_row_19_valid.box_span (by decide +kernel) hrh (ShortRow.arc_prefix (mid_19_prefix le_rfl)) h
      hz 1381 170 717 (19513281 / 10000) (48832841 / 25000) 9 (by decide) (by decide) (by decide)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ?_
  rw [ShortRow.boxBase, ShortRow.arcCredit, left1381, right1381]
  decide +kernel

private theorem cell1002053 (hrh : RiemannHypothesis) :
    MassSpan SignedMassAbove ((48832841 / 25000 : ℚ) : ℝ) ((97785687 / 50000 : ℚ) : ℝ) := by
  have h :=
    cut_window 1002053 20 (1001025973 / 1000000) (500512987 / 500000) (1381756143 / 100000000)
      (345439037 / 25000000) (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel)
  have hz : CorrectedBoundary 1002053 (340) := (fixedShort_ticks_01 psiTick_million).2.1
  refine
    mid_row_19_valid.box_span (by decide +kernel) hrh (ShortRow.arc_prefix (mid_19_prefix le_rfl)) h
      hz 1381 170 717 (48832841 / 25000) (97785687 / 50000) 9 (by decide) (by decide) (by decide)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ?_
  rw [ShortRow.boxBase, ShortRow.arcCredit, left1381, right1381]
  decide +kernel

private theorem left1382 :
    midRow19.midSum true 1210 172 = 62540299068742636636085897206992152359787322616 := by
  exact ShortRow.mid_forward left1381 (k := 1381) (by decide) (by decide +kernel)

private theorem right1382 :
    midRow19.midSum false 1383 716 = -10484719692402657703306236226180947501950252144 := by
  exact ShortRow.mid_backward (k := 1382) (i := 716) right1381 (by decide +kernel)

private theorem cell1004551 (hrh : RiemannHypothesis) :
    MassSpan SignedMassAbove ((97785687 / 50000 : ℚ) : ℝ) ((24477197 / 12500 : ℚ) : ℝ) := by
  have h :=
    cut_window 1004551 20 (250568229 / 250000) (1002272917 / 1000000) (1382005121 / 100000000)
      (691002563 / 50000000) (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel)
  have hz : CorrectedBoundary 1004551 (240) := (fixedShort_ticks_01 psiTick_million).2.2.1
  refine
    mid_row_19_valid.box_span (by decide +kernel) hrh (ShortRow.arc_prefix (mid_19_prefix le_rfl)) h
      hz 1382 171 716 (97785687 / 50000) (24477197 / 12500) 9 (by decide) (by decide) (by decide)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ?_
  rw [ShortRow.boxBase, ShortRow.arcCredit, left1382, right1382]
  decide +kernel

private theorem cell1007116 (hrh : RiemannHypothesis) :
    MassSpan SignedMassAbove ((24477197 / 12500 : ℚ) : ℝ) ((196063029 / 100000 : ℚ) : ℝ) := by
  have h :=
    cut_window 1007116 20 (250887923 / 250000) (1003551693 / 1000000) (1382260133 / 100000000)
      (691130069 / 50000000) (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel)
  have hz : CorrectedBoundary 1007116 (206) := (fixedShort_ticks_01 psiTick_million).2.2.2.1
  refine
    mid_row_19_valid.box_span (by decide +kernel) hrh (ShortRow.arc_prefix (mid_19_prefix le_rfl)) h
      hz 1382 171 716 (24477197 / 12500) (196063029 / 100000) 9 (by decide) (by decide) (by decide)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ?_
  rw [ShortRow.boxBase, ShortRow.arcCredit, left1382, right1382]
  decide +kernel

private theorem cell1009677 (hrh : RiemannHypothesis) :
    MassSpan SignedMassAbove ((196063029 / 100000 : ℚ) : ℝ) ((196327061 / 100000 : ℚ) : ℝ) := by
  have h :=
    cut_window 1009677 20 (20096537 / 20000) (1004826851 / 1000000) (1382514101 / 100000000)
      (691257053 / 50000000) (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel)
  have hz : CorrectedBoundary 1009677 (-38) := (fixedShort_ticks_01 psiTick_million).2.2.2.2.1
  refine
    mid_row_19_valid.box_span (by decide +kernel) hrh (ShortRow.arc_prefix (mid_19_prefix le_rfl)) h
      hz 1382 171 716 (196063029 / 100000) (196327061 / 100000) 9 (by decide) (by decide)
      (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ?_
  rw [ShortRow.boxBase, ShortRow.arcCredit, left1382, right1382]
  decide +kernel

private theorem cell1012436 (hrh : RiemannHypothesis) :
    MassSpan SignedMassAbove ((196327061 / 100000 : ℚ) : ℝ) ((196577229 / 100000 : ℚ) : ℝ) := by
  have h :=
    cut_window 1012436 20 (1006198787 / 1000000) (251549697 / 250000) (172848373 / 12500000)
      (1382786989 / 100000000) (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel)
  have hz : CorrectedBoundary 1012436 (52) := (fixedShort_ticks_01 psiTick_million).2.2.2.2.2.1
  refine
    mid_row_19_valid.box_span (by decide +kernel) hrh (ShortRow.arc_prefix (mid_19_prefix le_rfl)) h
      hz 1382 171 716 (196327061 / 100000) (196577229 / 100000) 9 (by decide) (by decide)
      (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ?_
  rw [ShortRow.boxBase, ShortRow.arcCredit, left1382, right1382]
  decide +kernel

private theorem left1383 :
    midRow19.midSum true 1210 173 = 62894524827363250169647283084626082731746034880 := by
  exact ShortRow.mid_forward left1382 (k := 1382) (by decide) (by decide +kernel)

private theorem right1383 :
    midRow19.midSum false 1384 715 = -10366631392911358474805680716179552239067832736 := by
  exact ShortRow.mid_backward (k := 1383) (i := 715) right1382 (by decide +kernel)

private theorem cell1015053 (hrh : RiemannHypothesis) :
    MassSpan SignedMassAbove ((196577229 / 100000 : ℚ) : ℝ) ((24602507 / 12500 : ℚ) : ℝ) := by
  have h :=
    cut_window 1015053 20 (1007498387 / 1000000) (251874597 / 250000) (86440321 / 6250000)
      (1383045141 / 100000000) (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel)
  have hz : CorrectedBoundary 1015053 (69) := (fixedShort_ticks_01 psiTick_million).2.2.2.2.2.2.1
  refine
    mid_row_19_valid.box_span (by decide +kernel) hrh (ShortRow.arc_prefix (mid_19_prefix le_rfl)) h
      hz 1383 172 715 (196577229 / 100000) (24602507 / 12500) 9 (by decide) (by decide) (by decide)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ?_
  rw [ShortRow.boxBase, ShortRow.arcCredit, left1383, right1383]
  decide +kernel

private theorem cell1017596 (hrh : RiemannHypothesis) :
    MassSpan SignedMassAbove ((24602507 / 12500 : ℚ) : ℝ) ((7882383 / 4000 : ℚ) : ℝ) := by
  have h :=
    cut_window 1017596 20 (504379817 / 500000) (201751927 / 200000) (172911919 / 12500000)
      (1383295357 / 100000000) (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel)
  have hz : CorrectedBoundary 1017596 (39) := (fixedShort_ticks_01 psiTick_million).2.2.2.2.2.2.2.1
  refine
    mid_row_19_valid.box_span (by decide +kernel) hrh (ShortRow.arc_prefix (mid_19_prefix le_rfl)) h
      hz 1383 172 715 (24602507 / 12500) (7882383 / 4000) 9 (by decide) (by decide) (by decide)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ?_
  rw [ShortRow.boxBase, ShortRow.arcCredit, left1383, right1383]
  decide +kernel

private theorem cell1020108 (hrh : RiemannHypothesis) :
    MassSpan SignedMassAbove ((7882383 / 4000 : ℚ) : ℝ) ((24662041 / 12500 : ℚ) : ℝ) := by
  have h :=
    cut_window 1020108 20 (25250099 / 25000) (1010003961 / 1000000) (86471369 / 6250000)
      (1383541909 / 100000000) (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel)
  have hz : CorrectedBoundary 1020108 (-1) :=
    (fixedShort_ticks_01 psiTick_million).2.2.2.2.2.2.2.2.1
  refine
    mid_row_19_valid.box_span (by decide +kernel) hrh (ShortRow.arc_prefix (mid_19_prefix le_rfl)) h
      hz 1383 172 715 (7882383 / 4000) (24662041 / 12500) 9 (by decide) (by decide) (by decide)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ?_
  rw [ShortRow.boxBase, ShortRow.arcCredit, left1383, right1383]
  decide +kernel

private theorem cell1022594 (hrh : RiemannHypothesis) :
    MassSpan SignedMassAbove ((24662041 / 12500 : ℚ) : ℝ) ((3950659 / 2000 : ℚ) : ℝ) := by
  have h :=
    cut_window 1022594 20 (1011233899 / 1000000) (10112339 / 10000) (1383785307 / 100000000)
      (43243291 / 3125000) (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel)
  have hz : CorrectedBoundary 1022594 (-74) :=
    (fixedShort_ticks_01 psiTick_million).2.2.2.2.2.2.2.2.2.1
  refine
    mid_row_19_valid.box_span (by decide +kernel) hrh (ShortRow.arc_prefix (mid_19_prefix le_rfl)) h
      hz 1383 172 715 (24662041 / 12500) (3950659 / 2000) 9 (by decide) (by decide) (by decide)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ?_
  rw [ShortRow.boxBase, ShortRow.arcCredit, left1383, right1383]
  decide +kernel

private theorem left1384 :
    midRow19.midSum true 1210 174 = 63247367099570174332184572891962655439760948548 := by
  exact ShortRow.mid_forward left1383 (k := 1383) (by decide) (by decide +kernel)

private theorem right1384 :
    midRow19.midSum false 1385 714 = -10249004030669310795145662698994892563823214864 := by
  exact ShortRow.mid_backward (k := 1384) (i := 714) right1383 (by decide +kernel)

private theorem cell1025082 (hrh : RiemannHypothesis) :
    MassSpan SignedMassAbove ((3950659 / 2000 : ℚ) : ℝ) ((49438693 / 25000 : ℚ) : ℝ) := by
  have h :=
    cut_window 1025082 20 (253115833 / 250000) (1012463333 / 1000000) (692014157 / 50000000)
      (1384028319 / 100000000) (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel)
  have hz : CorrectedBoundary 1025082 (5) :=
    (fixedShort_ticks_01 psiTick_million).2.2.2.2.2.2.2.2.2.2.1
  refine
    mid_row_19_valid.box_span (by decide +kernel) hrh (ShortRow.arc_prefix (mid_19_prefix le_rfl)) h
      hz 1384 173 714 (3950659 / 2000) (49438693 / 25000) 9 (by decide) (by decide) (by decide)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ?_
  rw [ShortRow.boxBase, ShortRow.arcCredit, left1384, right1384]
  decide +kernel

private theorem cell1027417 (hrh : RiemannHypothesis) :
    MassSpan SignedMassAbove ((49438693 / 25000 : ℚ) : ℝ) ((98988267 / 50000 : ℚ) : ℝ) := by
  have h :=
    cut_window 1027417 20 (253403951 / 250000) (202723161 / 200000) (692127921 / 50000000)
      (1384255847 / 100000000) (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel)
  have hz : CorrectedBoundary 1027417 (-74) :=
    (fixedShort_ticks_01 psiTick_million).2.2.2.2.2.2.2.2.2.2.2.1
  refine
    mid_row_19_valid.box_span (by decide +kernel) hrh (ShortRow.arc_prefix (mid_19_prefix le_rfl)) h
      hz 1384 173 714 (49438693 / 25000) (98988267 / 50000) 9 (by decide) (by decide) (by decide)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ?_
  rw [ShortRow.boxBase, ShortRow.arcCredit, left1384, right1384]
  decide +kernel

private theorem cell1029754 (hrh : RiemannHypothesis) :
    MassSpan SignedMassAbove ((98988267 / 50000 : ℚ) : ℝ) ((198190631 / 100000 : ℚ) : ℝ) := by
  have h :=
    cut_window 1029754 20 (1014767953 / 1000000) (507383977 / 500000) (1384483047 / 100000000)
      (346120763 / 25000000) (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel)
  have hz : CorrectedBoundary 1029754 (-76) :=
    (fixedShort_ticks_01 psiTick_million).2.2.2.2.2.2.2.2.2.2.2.2.1
  refine
    mid_row_19_valid.box_span (by decide +kernel) hrh (ShortRow.arc_prefix (mid_19_prefix le_rfl)) h
      hz 1384 173 714 (98988267 / 50000) (198190631 / 100000) 9 (by decide) (by decide) (by decide)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ?_
  rw [ShortRow.boxBase, ShortRow.arcCredit, left1384, right1384]
  decide +kernel

private theorem cell1032012 (hrh : RiemannHypothesis) :
    MassSpan SignedMassAbove ((198190631 / 100000 : ℚ) : ℝ) ((99191577 / 50000 : ℚ) : ℝ) := by
  have h :=
    cut_window 1032012 20 (507939957 / 500000) (203175983 / 200000) (1384702083 / 100000000)
      (173087761 / 12500000) (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel)
  have hz : CorrectedBoundary 1032012 (70) :=
    (fixedShort_ticks_01 psiTick_million).2.2.2.2.2.2.2.2.2.2.2.2.2.1
  refine
    mid_row_19_valid.box_span (by decide +kernel) hrh (ShortRow.arc_prefix (mid_19_prefix le_rfl)) h
      hz 1384 173 714 (198190631 / 100000) (99191577 / 50000) 9 (by decide) (by decide) (by decide)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ?_
  rw [ShortRow.boxBase, ShortRow.arcCredit, left1384, right1384]
  decide +kernel

private theorem cell1034045 (hrh : RiemannHypothesis) :
    MassSpan SignedMassAbove ((99191577 / 50000 : ℚ) : ℝ) ((4964303 / 2500 : ℚ) : ℝ) := by
  have h :=
    cut_window 1034045 20 (31777501 / 31250) (1016880033 / 1000000) (1384898883 / 100000000)
      (173112361 / 12500000) (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel)
  have hz : CorrectedBoundary 1034045 (27) :=
    (fixedShort_ticks_01 psiTick_million).2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  refine
    mid_row_19_valid.box_span (by decide +kernel) hrh (ShortRow.arc_prefix (mid_19_prefix le_rfl)) h
      hz 1384 173 714 (99191577 / 50000) (4964303 / 2500) 9 (by decide) (by decide) (by decide)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ?_
  rw [ShortRow.boxBase, ShortRow.arcCredit, left1384, right1384]
  decide +kernel

/-- The fixed cuts on row 19 cover the closed interval from
1951.3281 to 1985.7212. Each cut uses its own signed psi bound. -/
theorem fixed_cuts_999989 (hrh : RiemannHypothesis) :
    MassSpan SignedMassAbove 1951.3281 1985.7212 := by
  have h := cell999989 hrh
  have h := h.join (cell1002053 hrh)
  have h := h.join (cell1004551 hrh)
  have h := h.join (cell1007116 hrh)
  have h := h.join (cell1009677 hrh)
  have h := h.join (cell1012436 hrh)
  have h := h.join (cell1015053 hrh)
  have h := h.join (cell1017596 hrh)
  have h := h.join (cell1020108 hrh)
  have h := h.join (cell1022594 hrh)
  have h := h.join (cell1025082 hrh)
  have h := h.join (cell1027417 hrh)
  have h := h.join (cell1029754 hrh)
  have h := h.join (cell1032012 hrh)
  have h := h.join (cell1034045 hrh)
  norm_num only at h ⊢
  exact h

end PseudoPrime.PrimeTestBounds.MillerRabin
