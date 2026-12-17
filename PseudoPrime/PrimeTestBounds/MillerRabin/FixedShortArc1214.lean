/-
Copyright (c) 2026 Mizar. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mizar
-/

module

public import PseudoPrime.PrimeTestBounds.MillerRabin.FixedShortMidStep
public import PseudoPrime.PrimeTestBounds.MillerRabin.FixedShortMidPrefix70
import all PseudoPrime.PrimeTestBounds.MillerRabin.FixedShortMidRow70

/-! # Moving comparisons on row 76 from knot 1214 through 1218 -/

@[expose] public section

namespace PseudoPrime.PrimeTestBounds.MillerRabin

private theorem point1214 : ArcPoint 1214 (8579767 / 10000) (21634034079 / 50000000) := by
  exact
    arc_point _ _ _ 7 (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel)

private theorem point1215 : ArcPoint 1215 (172433 / 200) (10871237563 / 25000000) := by
  exact
    arc_point _ _ _ 7 (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel)

private theorem point1216 : ArcPoint 1216 (4331871 / 5000) (2731432467 / 6250000) := by
  exact
    arc_point _ _ _ 7 (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel)

private theorem point1217 : ArcPoint 1217 (8706043 / 10000) (10980495317 / 25000000) := by
  exact
    arc_point _ _ _ 7 (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel)

private theorem point1218 : ArcPoint 1218 (2187139 / 2500) (8828428223 / 20000000) := by
  exact
    arc_point _ _ _ 7 (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel)

private theorem left1214 :
    midRow76.midSum true 1210 4 = 318426102726237396935331421660218841834157061436 := by
  decide +kernel

private theorem right1214 :
    midRow76.midSum false 1215 884 = -1981170876159316296706059690545160493314030896224 := by
  decide +kernel

private theorem cell1214 (hrh : RiemannHypothesis) :
    MassSpan SignedMassAbove ((8579767 / 10000 : ℚ) : ℝ) ((172433 / 200 : ℚ) : ℝ) := by
  refine
    mid_row_76_valid.arc_of_points (by decide +kernel) hrh
      (ShortRow.arc_prefix (mid_76_prefix le_rfl)) point1214 point1215 3 884 0 (by decide)
      (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) ?sub_left
      ?sub_right
  all_goals
    rw [ShortRow.arcTotal, ShortRow.arcCredit, left1214, right1214]
    decide +kernel

private theorem left1215 :
    midRow76.midSum true 1210 5 = 381492835977452420851961691646728385335112227628 := by
  exact ShortRow.mid_forward left1214 (k := 1214) (by decide) (by decide +kernel)

private theorem right1215 :
    midRow76.midSum false 1216 883 = -1960143486676998011284746294713845877433000716488 := by
  exact ShortRow.mid_backward (k := 1215) (i := 883) right1214 (by decide +kernel)

private theorem cell1215 (hrh : RiemannHypothesis) :
    MassSpan SignedMassAbove ((172433 / 200 : ℚ) : ℝ) ((4331871 / 5000 : ℚ) : ℝ) := by
  refine
    mid_row_76_valid.arc_of_points (by decide +kernel) hrh
      (ShortRow.arc_prefix (mid_76_prefix le_rfl)) point1215 point1216 4 883 0 (by decide)
      (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) ?sub_left
      ?sub_right
  all_goals
    rw [ShortRow.arcTotal, ShortRow.arcCredit, left1215, right1215]
    decide +kernel

private theorem left1216 :
    midRow76.midSum true 1210 6 = 444344833395733441411052417842637855307771193104 := by
  exact ShortRow.mid_forward left1215 (k := 1215) (by decide) (by decide +kernel)

private theorem right1216 :
    midRow76.midSum false 1217 882 = -1939187685701921930648239888046459349096074909312 := by
  exact ShortRow.mid_backward (k := 1216) (i := 882) right1215 (by decide +kernel)

private theorem cell1216 (hrh : RiemannHypothesis) :
    MassSpan SignedMassAbove ((4331871 / 5000 : ℚ) : ℝ) ((8706043 / 10000 : ℚ) : ℝ) := by
  refine
    mid_row_76_valid.arc_of_points (by decide +kernel) hrh
      (ShortRow.arc_prefix (mid_76_prefix le_rfl)) point1216 point1217 5 882 0 (by decide)
      (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) ?sub_left
      ?sub_right
  all_goals
    rw [ShortRow.arcTotal, ShortRow.arcCredit, left1216, right1216]
    decide +kernel

private theorem left1217 :
    midRow76.midSum true 1210 7 = 506978357327958177078806505823520020485301046088 := by
  exact ShortRow.mid_forward left1216 (k := 1216) (by decide) (by decide +kernel)

private theorem right1217 :
    midRow76.midSum false 1218 881 = -1918304719118462147899396534433906039867424514888 := by
  exact ShortRow.mid_backward (k := 1217) (i := 881) right1216 (by decide +kernel)

private theorem cell1217 (hrh : RiemannHypothesis) :
    MassSpan SignedMassAbove ((8706043 / 10000 : ℚ) : ℝ) ((2187139 / 2500 : ℚ) : ℝ) := by
  refine
    mid_row_76_valid.arc_of_points (by decide +kernel) hrh
      (ShortRow.arc_prefix (mid_76_prefix le_rfl)) point1217 point1218 6 881 0 (by decide)
      (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) ?sub_left
      ?sub_right
  all_goals
    rw [ShortRow.arcTotal, ShortRow.arcCredit, left1217, right1217]
    decide +kernel

/-- The two endpoint tests on each cell of row 76 give the continuous
comparison from 857.9767 through 874.8556. The exponential bounds
at the internal knots are shared by both adjacent cells. -/
theorem arc_1214_through_1218 (hrh : RiemannHypothesis) :
    MassSpan SignedMassAbove 857.9767 874.8556 := by
  have h := cell1214 hrh
  have h := h.join (cell1215 hrh)
  have h := h.join (cell1216 hrh)
  have h := h.join (cell1217 hrh)
  norm_num only at h ⊢
  exact h

end PseudoPrime.PrimeTestBounds.MillerRabin
