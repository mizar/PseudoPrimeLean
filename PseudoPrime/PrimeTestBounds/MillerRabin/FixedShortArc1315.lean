/-
Copyright (c) 2026 Mizar. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mizar
-/

module

public import PseudoPrime.PrimeTestBounds.MillerRabin.FixedShortMidStep
public import PseudoPrime.PrimeTestBounds.MillerRabin.FixedShortMidPrefix12
import all PseudoPrime.PrimeTestBounds.MillerRabin.FixedShortMidRow12

/-! # Moving comparisons on row 13 from knot 1315 through 1326 -/

@[expose] public section

namespace PseudoPrime.PrimeTestBounds.MillerRabin

private theorem point1315 : ArcPoint 1315 (2812461 / 2000) (17923640609 / 25000000) := by
  exact
    arc_point _ _ _ 8 (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel)

private theorem point1316 : ArcPoint 1316 (14131551 / 10000) (2882157317 / 4000000) := by
  exact
    arc_point _ _ _ 8 (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel)

private theorem point1317 : ArcPoint 1317 (7100571 / 5000) (72415104767 / 100000000) := by
  exact
    arc_point _ _ _ 8 (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel)

private theorem point1318 : ArcPoint 1318 (356777 / 250) (7277808699 / 10000000) := by
  exact
    arc_point _ _ _ 8 (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel)

private theorem point1319 : ArcPoint 1319 (14341369 / 10000) (7314288867 / 10000000) := by
  exact
    arc_point _ _ _ 8 (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel)

private theorem point1320 : ArcPoint 1320 (1801501 / 1250) (2940380757 / 4000000) := by
  exact
    arc_point _ _ _ 8 (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel)

private theorem point1321 : ArcPoint 1321 (14483 / 10) (36938993461 / 50000000) := by
  exact
    arc_point _ _ _ 8 (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel)

private theorem point1322 : ArcPoint 1322 (14554347 / 10000) (4640518867 / 6250000) := by
  exact
    arc_point _ _ _ 8 (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel)

private theorem point1323 : ArcPoint 1323 (292521 / 200) (37310236517 / 50000000) := by
  exact
    arc_point _ _ _ 8 (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel)

private theorem point1324 : ArcPoint 1324 (14698111 / 10000) (4687156857 / 6250000) := by
  exact
    arc_point _ _ _ 8 (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel)

private theorem point1325 : ArcPoint 1325 (14770533 / 10000) (9421302657 / 12500000) := by
  exact
    arc_point _ _ _ 8 (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel)

private theorem point1326 : ArcPoint 1326 (3710829 / 2500) (15149643413 / 20000000) := by
  exact
    arc_point _ _ _ 8 (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel)

private theorem left1315 :
    midRow13.midSum true 1210 105 = 43136460754285576187713187434800198501488454288 := by
  decide +kernel

private theorem right1315 :
    midRow13.midSum false 1316 783 = -12230147413206100167895498595113805266174763372 := by
  decide +kernel

private theorem cell1315 (hrh : RiemannHypothesis) :
    MassSpan SignedMassAbove ((2812461 / 2000 : ℚ) : ℝ) ((14131551 / 10000 : ℚ) : ℝ) := by
  refine
    mid_row_13_valid.arc_of_points (by decide +kernel) hrh
      (ShortRow.arc_prefix (mid_13_prefix le_rfl)) point1315 point1316 104 783 0 (by decide)
      (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) ?sub_left
      ?sub_right
  all_goals
    rw [ShortRow.arcTotal, ShortRow.arcCredit, left1315, right1315]
    decide +kernel

private theorem left1316 :
    midRow13.midSum true 1210 106 = 43524235935706770091851933959251294853521349464 := by
  exact ShortRow.mid_forward left1315 (k := 1315) (by decide) (by decide +kernel)

private theorem right1316 :
    midRow13.midSum false 1317 782 = -12100870152860683235352676635804137128660504976 := by
  exact ShortRow.mid_backward (k := 1316) (i := 782) right1315 (by decide +kernel)

private theorem cell1316 (hrh : RiemannHypothesis) :
    MassSpan SignedMassAbove ((14131551 / 10000 : ℚ) : ℝ) ((7100571 / 5000 : ℚ) : ℝ) := by
  refine
    mid_row_13_valid.arc_of_points (by decide +kernel) hrh
      (ShortRow.arc_prefix (mid_13_prefix le_rfl)) point1316 point1317 105 782 0 (by decide)
      (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) ?sub_left
      ?sub_right
  all_goals
    rw [ShortRow.arcTotal, ShortRow.arcCredit, left1316, right1316]
    decide +kernel

private theorem left1317 :
    midRow13.midSum true 1210 107 = 43910740647629509283653001878186557437793792772 := by
  exact ShortRow.mid_forward left1316 (k := 1316) (by decide) (by decide +kernel)

private theorem right1317 :
    midRow13.midSum false 1318 781 = -11972016418508128115382649878682909510378608780 := by
  exact ShortRow.mid_backward (k := 1317) (i := 781) right1316 (by decide +kernel)

private theorem cell1317 (hrh : RiemannHypothesis) :
    MassSpan SignedMassAbove ((7100571 / 5000 : ℚ) : ℝ) ((356777 / 250 : ℚ) : ℝ) := by
  refine
    mid_row_13_valid.arc_of_points (by decide +kernel) hrh
      (ShortRow.arc_prefix (mid_13_prefix le_rfl)) point1317 point1318 106 781 0 (by decide)
      (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) ?sub_left
      ?sub_right
  all_goals
    rw [ShortRow.arcTotal, ShortRow.arcCredit, left1317, right1317]
    decide +kernel

private theorem left1318 :
    midRow13.midSum true 1210 108 = 44295952409296154040362363972357995461420771140 := by
  exact ShortRow.mid_forward left1317 (k := 1317) (by decide) (by decide +kernel)

private theorem right1318 :
    midRow13.midSum false 1319 780 = -11843593703734314708012447343151543052507773740 := by
  exact ShortRow.mid_backward (k := 1318) (i := 780) right1317 (by decide +kernel)

private theorem cell1318 (hrh : RiemannHypothesis) :
    MassSpan SignedMassAbove ((356777 / 250 : ℚ) : ℝ) ((14341369 / 10000 : ℚ) : ℝ) := by
  refine
    mid_row_13_valid.arc_of_points (by decide +kernel) hrh
      (ShortRow.arc_prefix (mid_13_prefix le_rfl)) point1318 point1319 107 780 0 (by decide)
      (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) ?sub_left
      ?sub_right
  all_goals
    rw [ShortRow.arcTotal, ShortRow.arcCredit, left1318, right1318]
    decide +kernel

private theorem left1319 :
    midRow13.midSum true 1210 109 = 44679848546500903878099266262325037322974031648 := by
  exact ShortRow.mid_forward left1318 (k := 1318) (by decide) (by decide +kernel)

private theorem right1319 :
    midRow13.midSum false 1320 779 = -11715606632080505039289131289961551920612704956 := by
  exact ShortRow.mid_backward (k := 1319) (i := 779) right1318 (by decide +kernel)

private theorem cell1319 (hrh : RiemannHypothesis) :
    MassSpan SignedMassAbove ((14341369 / 10000 : ℚ) : ℝ) ((1801501 / 1250 : ℚ) : ℝ) := by
  refine
    mid_row_13_valid.arc_of_points (by decide +kernel) hrh
      (ShortRow.arc_prefix (mid_13_prefix le_rfl)) point1319 point1320 108 779 0 (by decide)
      (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) ?sub_left
      ?sub_right
  all_goals
    rw [ShortRow.arcTotal, ShortRow.arcCredit, left1319, right1319]
    decide +kernel

private theorem left1320 :
    midRow13.midSum true 1210 110 = 45062390673002725403199523459538674139898040392 := by
  exact ShortRow.mid_forward left1319 (k := 1319) (by decide) (by decide +kernel)

private theorem right1320 :
    midRow13.midSum false 1321 778 = -11588070874797167740371614829780265073751165036 := by
  exact ShortRow.mid_backward (k := 1320) (i := 778) right1319 (by decide +kernel)

private theorem cell1320 (hrh : RiemannHypothesis) :
    MassSpan SignedMassAbove ((1801501 / 1250 : ℚ) : ℝ) ((14483 / 10 : ℚ) : ℝ) := by
  refine
    mid_row_13_valid.arc_of_points (by decide +kernel) hrh
      (ShortRow.arc_prefix (mid_13_prefix le_rfl)) point1320 point1321 109 778 0 (by decide)
      (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) ?sub_left
      ?sub_right
  all_goals
    rw [ShortRow.arcTotal, ShortRow.arcCredit, left1320, right1320]
    decide +kernel

private theorem left1321 :
    midRow13.midSum true 1210 111 = 45443566704848268491650331380587828002301074928 := by
  exact ShortRow.mid_forward left1320 (k := 1320) (by decide) (by decide +kernel)

private theorem right1321 :
    midRow13.midSum false 1322 777 = -11460993453233364623795605492934459629234575992 := by
  exact ShortRow.mid_backward (k := 1321) (i := 777) right1320 (by decide +kernel)

private theorem cell1321 (hrh : RiemannHypothesis) :
    MassSpan SignedMassAbove ((14483 / 10 : ℚ) : ℝ) ((14554347 / 10000 : ℚ) : ℝ) := by
  refine
    mid_row_13_valid.arc_of_points (by decide +kernel) hrh
      (ShortRow.arc_prefix (mid_13_prefix le_rfl)) point1321 point1322 110 777 0 (by decide)
      (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) ?sub_left
      ?sub_right
  all_goals
    rw [ShortRow.arcTotal, ShortRow.arcCredit, left1321, right1321]
    decide +kernel

private theorem left1322 :
    midRow13.midSum true 1210 112 = 45823344442057661933596991388963565516074273208 := by
  exact ShortRow.mid_forward left1321 (k := 1321) (by decide) (by decide +kernel)

private theorem right1322 :
    midRow13.midSum false 1323 776 = -11334382166188381290898916957981965726436150796 := by
  exact ShortRow.mid_backward (k := 1322) (i := 776) right1321 (by decide +kernel)

private theorem cell1322 (hrh : RiemannHypothesis) :
    MassSpan SignedMassAbove ((14554347 / 10000 : ℚ) : ℝ) ((292521 / 200 : ℚ) : ℝ) := by
  refine
    mid_row_13_valid.arc_of_points (by decide +kernel) hrh
      (ShortRow.arc_prefix (mid_13_prefix le_rfl)) point1322 point1323 111 776 0 (by decide)
      (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) ?sub_left
      ?sub_right
  all_goals
    rw [ShortRow.arcTotal, ShortRow.arcCredit, left1322, right1322]
    decide +kernel

private theorem left1323 :
    midRow13.midSum true 1210 113 = 46201700288229374907914652537702651949356122396 := by
  exact ShortRow.mid_forward left1322 (k := 1322) (by decide) (by decide +kernel)

private theorem right1323 :
    midRow13.midSum false 1324 775 = -11208244879129394674442403247403878527724154576 := by
  exact ShortRow.mid_backward (k := 1323) (i := 775) right1322 (by decide +kernel)

private theorem cell1323 (hrh : RiemannHypothesis) :
    MassSpan SignedMassAbove ((292521 / 200 : ℚ) : ℝ) ((14698111 / 10000 : ℚ) : ℝ) := by
  refine
    mid_row_13_valid.arc_of_points (by decide +kernel) hrh
      (ShortRow.arc_prefix (mid_13_prefix le_rfl)) point1323 point1324 112 775 0 (by decide)
      (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) ?sub_left
      ?sub_right
  all_goals
    rw [ShortRow.arcTotal, ShortRow.arcCredit, left1323, right1323]
    decide +kernel

private theorem left1324 :
    midRow13.midSum true 1210 114 = 46578610445540996825687745338023362329026324040 := by
  exact ShortRow.mid_forward left1323 (k := 1323) (by decide) (by decide +kernel)

private theorem right1324 :
    midRow13.midSum false 1325 774 = -11082589524663874963107643384502537903734192160 := by
  exact ShortRow.mid_backward (k := 1324) (i := 774) right1323 (by decide +kernel)

private theorem cell1324 (hrh : RiemannHypothesis) :
    MassSpan SignedMassAbove ((14698111 / 10000 : ℚ) : ℝ) ((14770533 / 10000 : ℚ) : ℝ) := by
  refine
    mid_row_13_valid.arc_of_points (by decide +kernel) hrh
      (ShortRow.arc_prefix (mid_13_prefix le_rfl)) point1324 point1325 113 774 0 (by decide)
      (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) ?sub_left
      ?sub_right
  all_goals
    rw [ShortRow.arcTotal, ShortRow.arcCredit, left1324, right1324]
    decide +kernel

private theorem left1325 :
    midRow13.midSum true 1210 115 = 46954050913322855322582052948678717766133485400 := by
  exact ShortRow.mid_forward left1324 (k := 1324) (by decide) (by decide +kernel)

private theorem right1325 :
    midRow13.midSum false 1326 773 = -10957424100153133765053999100390934930572848148 := by
  exact ShortRow.mid_backward (k := 1325) (i := 773) right1324 (by decide +kernel)

private theorem cell1325 (hrh : RiemannHypothesis) :
    MassSpan SignedMassAbove ((14770533 / 10000 : ℚ) : ℝ) ((3710829 / 2500 : ℚ) : ℝ) := by
  refine
    mid_row_13_valid.arc_of_points (by decide +kernel) hrh
      (ShortRow.arc_prefix (mid_13_prefix le_rfl)) point1325 point1326 114 773 0 (by decide)
      (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) ?sub_left
      ?sub_right
  all_goals
    rw [ShortRow.arcTotal, ShortRow.arcCredit, left1325, right1325]
    decide +kernel

/-- The two endpoint tests on each cell of row 13 give the continuous
comparison from 1406.2305 through 1484.3316. The exponential bounds
at the internal knots are shared by both adjacent cells. -/
theorem arc_1315_through_1326 (hrh : RiemannHypothesis) :
    MassSpan SignedMassAbove 1406.2305 1484.3316 := by
  have h := cell1315 hrh
  have h := h.join (cell1316 hrh)
  have h := h.join (cell1317 hrh)
  have h := h.join (cell1318 hrh)
  have h := h.join (cell1319 hrh)
  have h := h.join (cell1320 hrh)
  have h := h.join (cell1321 hrh)
  have h := h.join (cell1322 hrh)
  have h := h.join (cell1323 hrh)
  have h := h.join (cell1324 hrh)
  have h := h.join (cell1325 hrh)
  norm_num only at h ⊢
  exact h

end PseudoPrime.PrimeTestBounds.MillerRabin
