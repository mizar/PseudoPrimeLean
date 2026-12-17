/-
Copyright (c) 2026 Mizar. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mizar
-/

module

public import PseudoPrime.PrimeTestBounds.MillerRabin.FixedShortMidStep
public import PseudoPrime.PrimeTestBounds.MillerRabin.FixedShortMidPrefix03
import all PseudoPrime.PrimeTestBounds.MillerRabin.FixedShortMidRow03

/-! # Moving comparisons on row 3 from knot 1218 through 1223 -/

@[expose] public section

namespace PseudoPrime.PrimeTestBounds.MillerRabin

private theorem point1218 : ArcPoint 1218 (2187139 / 2500) (8828428223 / 20000000) := by
  exact
    arc_point _ _ _ 7 (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel)

private theorem point1219 : ArcPoint 1219 (109891 / 125) (22181702259 / 50000000) := by
  exact
    arc_point _ _ _ 7 (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel)

private theorem point1220 : ArcPoint 1220 (4417109 / 5000) (44585777009 / 100000000) := by
  exact
    arc_point _ _ _ 7 (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel)

private theorem point1221 : ArcPoint 1221 (8877369 / 10000) (22404632073 / 50000000) := by
  exact
    arc_point _ _ _ 7 (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel)

private theorem point1222 : ArcPoint 1222 (557546 / 625) (45033871517 / 100000000) := by
  exact
    arc_point _ _ _ 7 (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel)

private theorem point1223 : ArcPoint 1223 (8964319 / 10000) (22629802369 / 50000000) := by
  exact
    arc_point _ _ _ 7 (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel)

private theorem left1218 :
    midRow3.midSum true 1210 8 = 5930011431728503398459902647658063005344292364 := by decide +kernel

private theorem right1218 :
    midRow3.midSum false 1219 880 = -20489934117274844765191016505078270057133513320 := by
  decide +kernel

private theorem cell1218 (hrh : RiemannHypothesis) :
    MassSpan SignedMassAbove ((2187139 / 2500 : ℚ) : ℝ) ((109891 / 125 : ℚ) : ℝ) := by
  refine
    mid_row_3_valid.arc_of_points (by decide +kernel) hrh
      (ShortRow.arc_prefix (mid_3_prefix le_rfl)) point1218 point1219 7 880 0 (by decide)
      (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) ?sub_left
      ?sub_right
  all_goals
    rw [ShortRow.arcTotal, ShortRow.arcCredit, left1218, right1218]
    decide +kernel

private theorem left1219 :
    midRow3.midSum true 1210 9 = 6578852881090120901228564720973696579110337492 := by
  exact ShortRow.mid_forward left1218 (k := 1218) (by decide) (by decide +kernel)

private theorem right1219 :
    midRow3.midSum false 1220 879 = -20273587833383879028084281032963298945278321504 := by
  exact ShortRow.mid_backward (k := 1219) (i := 879) right1218 (by decide +kernel)

private theorem cell1219 (hrh : RiemannHypothesis) :
    MassSpan SignedMassAbove ((109891 / 125 : ℚ) : ℝ) ((4417109 / 5000 : ℚ) : ℝ) := by
  refine
    mid_row_3_valid.arc_of_points (by decide +kernel) hrh
      (ShortRow.arc_prefix (mid_3_prefix le_rfl)) point1219 point1220 8 879 0 (by decide)
      (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) ?sub_left
      ?sub_right
  all_goals
    rw [ShortRow.arcTotal, ShortRow.arcCredit, left1219, right1219]
    decide +kernel

private theorem left1220 :
    midRow3.midSum true 1210 10 = 7225486176211638438024150145544501748730839708 := by
  exact ShortRow.mid_forward left1219 (k := 1219) (by decide) (by decide +kernel)

private theorem right1220 :
    midRow3.midSum false 1221 878 = -20057977411790983868698784314407795175647199028 := by
  exact ShortRow.mid_backward (k := 1220) (i := 878) right1219 (by decide +kernel)

private theorem cell1220 (hrh : RiemannHypothesis) :
    MassSpan SignedMassAbove ((4417109 / 5000 : ℚ) : ℝ) ((8877369 / 10000 : ℚ) : ℝ) := by
  refine
    mid_row_3_valid.arc_of_points (by decide +kernel) hrh
      (ShortRow.arc_prefix (mid_3_prefix le_rfl)) point1220 point1221 9 878 0 (by decide)
      (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) ?sub_left
      ?sub_right
  all_goals
    rw [ShortRow.arcTotal, ShortRow.arcCredit, left1220, right1220]
    decide +kernel

private theorem left1221 :
    midRow3.midSum true 1210 11 = 7869940297737383743997674036370700410760477232 := by
  exact ShortRow.mid_forward left1220 (k := 1220) (by decide) (by decide +kernel)

private theorem right1221 :
    midRow3.midSum false 1222 877 = -19843107867595039962140697830322211904983254256 := by
  exact ShortRow.mid_backward (k := 1221) (i := 877) right1220 (by decide +kernel)

private theorem cell1221 (hrh : RiemannHypothesis) :
    MassSpan SignedMassAbove ((8877369 / 10000 : ℚ) : ℝ) ((557546 / 625 : ℚ) : ℝ) := by
  refine
    mid_row_3_valid.arc_of_points (by decide +kernel) hrh
      (ShortRow.arc_prefix (mid_3_prefix le_rfl)) point1221 point1222 10 877 0 (by decide)
      (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) ?sub_left
      ?sub_right
  all_goals
    rw [ShortRow.arcTotal, ShortRow.arcCredit, left1221, right1221]
    decide +kernel

private theorem left1222 :
    midRow3.midSum true 1210 12 = 8512133554682217308632141176810453149429682356 := by
  exact ShortRow.mid_forward left1221 (k := 1221) (by decide) (by decide +kernel)

private theorem right1222 :
    midRow3.midSum false 1223 876 = -19628992044267257730297675908697012888376276276 := by
  exact ShortRow.mid_backward (k := 1222) (i := 876) right1221 (by decide +kernel)

private theorem cell1222 (hrh : RiemannHypothesis) :
    MassSpan SignedMassAbove ((557546 / 625 : ℚ) : ℝ) ((8964319 / 10000 : ℚ) : ℝ) := by
  refine
    mid_row_3_valid.arc_of_points (by decide +kernel) hrh
      (ShortRow.arc_prefix (mid_3_prefix le_rfl)) point1222 point1223 11 876 0 (by decide)
      (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) ?sub_left
      ?sub_right
  all_goals
    rw [ShortRow.arcTotal, ShortRow.arcCredit, left1222, right1222]
    decide +kernel

/-- The two endpoint tests on each cell of row 3 give the continuous
comparison from 874.8556 through 896.4319. The exponential bounds
at the internal knots are shared by both adjacent cells. -/
theorem arc_1218_through_1223 (hrh : RiemannHypothesis) :
    MassSpan SignedMassAbove 874.8556 896.4319 := by
  have h := cell1218 hrh
  have h := h.join (cell1219 hrh)
  have h := h.join (cell1220 hrh)
  have h := h.join (cell1221 hrh)
  have h := h.join (cell1222 hrh)
  norm_num only at h ⊢
  exact h

end PseudoPrime.PrimeTestBounds.MillerRabin
