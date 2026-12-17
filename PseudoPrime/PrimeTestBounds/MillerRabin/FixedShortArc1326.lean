/-
Copyright (c) 2026 Mizar. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mizar
-/

module

public import PseudoPrime.PrimeTestBounds.MillerRabin.FixedShortMidStep
public import PseudoPrime.PrimeTestBounds.MillerRabin.FixedShortMidPrefix12
import all PseudoPrime.PrimeTestBounds.MillerRabin.FixedShortMidRow12

/-! # Moving comparisons on row 14 from knot 1326 through 1335 -/

@[expose] public section

namespace PseudoPrime.PrimeTestBounds.MillerRabin

private theorem point1326 : ArcPoint 1326 (3710829 / 2500) (15149643413 / 20000000) := by
  exact
    arc_point _ _ _ 8 (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel)

private theorem point1327 : ArcPoint 1327 (14916463 / 10000) (76127906583 / 100000000) := by
  exact
    arc_point _ _ _ 8 (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel)

private theorem point1328 : ArcPoint 1328 (599599 / 400) (76509499303 / 100000000) := by
  exact
    arc_point _ _ _ 8 (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel)

private theorem point1329 : ArcPoint 1329 (7531927 / 5000) (19223251191 / 25000000) := by
  exact
    arc_point _ _ _ 8 (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel)

private theorem point1330 : ArcPoint 1330 (15138103 / 10000) (38639216277 / 50000000) := by
  exact
    arc_point _ _ _ 8 (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel)

private theorem point1331 : ArcPoint 1331 (15212723 / 10000) (77665792309 / 100000000) := by
  exact
    arc_point _ _ _ 8 (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel)

private theorem point1332 : ArcPoint 1332 (3057543 / 2000) (78055093713 / 100000000) := by
  exact
    arc_point _ _ _ 8 (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel)

private theorem point1333 : ArcPoint 1333 (7681541 / 5000) (78446346499 / 100000000) := by
  exact
    arc_point _ _ _ 8 (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel)

private theorem point1334 : ArcPoint 1334 (7719413 / 5000) (78839560447 / 100000000) := by
  exact
    arc_point _ _ _ 8 (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel)

private theorem point1335 : ArcPoint 1335 (3878737 / 2500) (19808686347 / 25000000) := by
  exact
    arc_point _ _ _ 8 (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel)

private theorem left1326 :
    midRow14.midSum true 1210 116 = 138176405283776753536914328014115817336463994244 := by
  decide +kernel

private theorem right1326 :
    midRow14.midSum false 1327 772 = -35269105681709583363500716785424562275053080864 := by
  decide +kernel

private theorem cell1326 (hrh : RiemannHypothesis) :
    MassSpan SignedMassAbove ((3710829 / 2500 : ℚ) : ℝ) ((14916463 / 10000 : ℚ) : ℝ) := by
  refine
    mid_row_14_valid.arc_of_points (by decide +kernel) hrh
      (ShortRow.arc_prefix (mid_14_prefix le_rfl)) point1326 point1327 115 772 0 (by decide)
      (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) ?sub_left
      ?sub_right
  all_goals
    rw [ShortRow.arcTotal, ShortRow.arcCredit, left1326, right1326]
    decide +kernel

private theorem left1327 :
    midRow14.midSum true 1210 117 = 139305175062534064830625507038090154260328192464 := by
  exact ShortRow.mid_forward left1326 (k := 1326) (by decide) (by decide +kernel)

private theorem right1327 :
    midRow14.midSum false 1328 771 = -34892796804988468151933994174008010710933655128 := by
  exact ShortRow.mid_backward (k := 1327) (i := 771) right1326 (by decide +kernel)

private theorem cell1327 (hrh : RiemannHypothesis) :
    MassSpan SignedMassAbove ((14916463 / 10000 : ℚ) : ℝ) ((599599 / 400 : ℚ) : ℝ) := by
  refine
    mid_row_14_valid.arc_of_points (by decide +kernel) hrh
      (ShortRow.arc_prefix (mid_14_prefix le_rfl)) point1327 point1328 116 771 0 (by decide)
      (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) ?sub_left
      ?sub_right
  all_goals
    rw [ShortRow.arcTotal, ShortRow.arcCredit, left1327, right1327]
    decide +kernel

private theorem left1328 :
    midRow14.midSum true 1210 118 = 140430175230502193892272239209208392564880013340 := by
  exact ShortRow.mid_forward left1327 (k := 1327) (by decide) (by decide +kernel)

private theorem right1328 :
    midRow14.midSum false 1329 770 = -34517744565582150347729577521073389439199408652 := by
  exact ShortRow.mid_backward (k := 1328) (i := 770) right1327 (by decide +kernel)

private theorem cell1328 (hrh : RiemannHypothesis) :
    MassSpan SignedMassAbove ((599599 / 400 : ℚ) : ℝ) ((7531927 / 5000 : ℚ) : ℝ) := by
  refine
    mid_row_14_valid.arc_of_points (by decide +kernel) hrh
      (ShortRow.arc_prefix (mid_14_prefix le_rfl)) point1328 point1329 117 770 0 (by decide)
      (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) ?sub_left
      ?sub_right
  all_goals
    rw [ShortRow.arcTotal, ShortRow.arcCredit, left1328, right1328]
    decide +kernel

private theorem left1329 :
    midRow14.midSum true 1210 119 = 141551339632942588250868280139323665602323269704 := by
  exact ShortRow.mid_forward left1328 (k := 1328) (by decide) (by decide +kernel)

private theorem right1329 :
    midRow14.midSum false 1330 769 = -34143957134212336033466600355420358370161588836 := by
  exact ShortRow.mid_backward (k := 1329) (i := 769) right1328 (by decide +kernel)

private theorem cell1329 (hrh : RiemannHypothesis) :
    MassSpan SignedMassAbove ((7531927 / 5000 : ℚ) : ℝ) ((15138103 / 10000 : ℚ) : ℝ) := by
  refine
    mid_row_14_valid.arc_of_points (by decide +kernel) hrh
      (ShortRow.arc_prefix (mid_14_prefix le_rfl)) point1329 point1330 118 769 0 (by decide)
      (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) ?sub_left
      ?sub_right
  all_goals
    rw [ShortRow.arcTotal, ShortRow.arcCredit, left1329, right1329]
    decide +kernel

private theorem left1330 :
    midRow14.midSum true 1210 120 = 142668526540488796607162364559303309847306376612 := by
  exact ShortRow.mid_forward left1329 (k := 1329) (by decide) (by decide +kernel)

private theorem right1330 :
    midRow14.midSum false 1331 768 = -33771495357241828035061251669401356049296439144 := by
  exact ShortRow.mid_backward (k := 1330) (i := 768) right1329 (by decide +kernel)

private theorem cell1330 (hrh : RiemannHypothesis) :
    MassSpan SignedMassAbove ((15138103 / 10000 : ℚ) : ℝ) ((15212723 / 10000 : ℚ) : ℝ) := by
  refine
    mid_row_14_valid.arc_of_points (by decide +kernel) hrh
      (ShortRow.arc_prefix (mid_14_prefix le_rfl)) point1330 point1331 119 768 0 (by decide)
      (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) ?sub_left
      ?sub_right
  all_goals
    rw [ShortRow.arcTotal, ShortRow.arcCredit, left1330, right1330]
    decide +kernel

private theorem left1331 :
    midRow14.midSum true 1210 121 = 143781718972559359709195108527986594398554072624 := by
  exact ShortRow.mid_forward left1330 (k := 1330) (by decide) (by decide +kernel)

private theorem right1331 :
    midRow14.midSum false 1332 767 = -33400379054033459309658256231661719305772205476 := by
  exact ShortRow.mid_backward (k := 1331) (i := 767) right1330 (by decide +kernel)

private theorem cell1331 (hrh : RiemannHypothesis) :
    MassSpan SignedMassAbove ((15212723 / 10000 : ℚ) : ℝ) ((3057543 / 2000 : ℚ) : ℝ) := by
  refine
    mid_row_14_valid.arc_of_points (by decide +kernel) hrh
      (ShortRow.arc_prefix (mid_14_prefix le_rfl)) point1331 point1332 120 767 0 (by decide)
      (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) ?sub_left
      ?sub_right
  all_goals
    rw [ShortRow.arcTotal, ShortRow.arcCredit, left1331, right1331]
    decide +kernel

private theorem left1332 :
    midRow14.midSum true 1210 122 = 144890806750063931879201986746858544576710464980 := by
  exact ShortRow.mid_forward left1331 (k := 1331) (by decide) (by decide +kernel)

private theorem right1332 :
    midRow14.midSum false 1333 766 = -33030631070092867008659221427069483789476575468 := by
  exact ShortRow.mid_backward (k := 1332) (i := 766) right1331 (by decide +kernel)

private theorem cell1332 (hrh : RiemannHypothesis) :
    MassSpan SignedMassAbove ((3057543 / 2000 : ℚ) : ℝ) ((7681541 / 5000 : ℚ) : ℝ) := by
  refine
    mid_row_14_valid.arc_of_points (by decide +kernel) hrh
      (ShortRow.arc_prefix (mid_14_prefix le_rfl)) point1332 point1333 121 766 0 (by decide)
      (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) ?sub_left
      ?sub_right
  all_goals
    rw [ShortRow.arcTotal, ShortRow.arcCredit, left1332, right1332]
    decide +kernel

private theorem left1333 :
    midRow14.midSum true 1210 123 = 145995720750816904583904330684716357071115585440 := by
  exact ShortRow.mid_forward left1332 (k := 1332) (by decide) (by decide +kernel)

private theorem right1333 :
    midRow14.midSum false 1334 765 = -32662274446148587286447823838403015811470726432 := by
  exact ShortRow.mid_backward (k := 1333) (i := 765) right1332 (by decide +kernel)

private theorem cell1333 (hrh : RiemannHypothesis) :
    MassSpan SignedMassAbove ((7681541 / 5000 : ℚ) : ℝ) ((7719413 / 5000 : ℚ) : ℝ) := by
  refine
    mid_row_14_valid.arc_of_points (by decide +kernel) hrh
      (ShortRow.arc_prefix (mid_14_prefix le_rfl)) point1333 point1334 122 765 0 (by decide)
      (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) ?sub_left
      ?sub_right
  all_goals
    rw [ShortRow.arcTotal, ShortRow.arcCredit, left1333, right1333]
    decide +kernel

private theorem left1334 :
    midRow14.midSum true 1210 124 = 147096391262814635320471359682160404270513749564 := by
  exact ShortRow.mid_forward left1333 (k := 1333) (by decide) (by decide +kernel)

private theorem right1334 :
    midRow14.midSum false 1335 764 = -32295332419535167620563019351376843549585361220 := by
  exact ShortRow.mid_backward (k := 1334) (i := 764) right1333 (by decide +kernel)

private theorem cell1334 (hrh : RiemannHypothesis) :
    MassSpan SignedMassAbove ((7719413 / 5000 : ℚ) : ℝ) ((3878737 / 2500 : ℚ) : ℝ) := by
  refine
    mid_row_14_valid.arc_of_points (by decide +kernel) hrh
      (ShortRow.arc_prefix (mid_14_prefix le_rfl)) point1334 point1335 123 764 0 (by decide)
      (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) ?sub_left
      ?sub_right
  all_goals
    rw [ShortRow.arcTotal, ShortRow.arcCredit, left1334, right1334]
    decide +kernel

/-- The two endpoint tests on each cell of row 14 give the continuous
comparison from 1484.3316 through 1551.4948. The exponential bounds
at the internal knots are shared by both adjacent cells. -/
theorem arc_1326_through_1335 (hrh : RiemannHypothesis) :
    MassSpan SignedMassAbove 1484.3316 1551.4948 := by
  have h := cell1326 hrh
  have h := h.join (cell1327 hrh)
  have h := h.join (cell1328 hrh)
  have h := h.join (cell1329 hrh)
  have h := h.join (cell1330 hrh)
  have h := h.join (cell1331 hrh)
  have h := h.join (cell1332 hrh)
  have h := h.join (cell1333 hrh)
  have h := h.join (cell1334 hrh)
  norm_num only at h ⊢
  exact h

end PseudoPrime.PrimeTestBounds.MillerRabin
