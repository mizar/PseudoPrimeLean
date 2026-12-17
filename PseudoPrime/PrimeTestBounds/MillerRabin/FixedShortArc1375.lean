/-
Copyright (c) 2026 Mizar. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mizar
-/

module

public import PseudoPrime.PrimeTestBounds.MillerRabin.FixedShortMidStep
public import PseudoPrime.PrimeTestBounds.MillerRabin.FixedShortMidPrefix12
import all PseudoPrime.PrimeTestBounds.MillerRabin.FixedShortMidRow12

/-! # Moving comparisons on row 19 from knot 1375 through 1381 -/

@[expose] public section

namespace PseudoPrime.PrimeTestBounds.MillerRabin

private theorem point1375 : ArcPoint 1375 (2361631 / 1250) (96777536559 / 100000000) := by
  exact
    arc_point _ _ _ 8 (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel)

private theorem point1376 : ArcPoint 1376 (3797287 / 2000) (4863131799 / 5000000) := by
  exact
    arc_point _ _ _ 9 (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel)

private theorem point1377 : ArcPoint 1377 (1192518 / 625) (97750166971 / 100000000) := by
  exact
    arc_point _ _ _ 9 (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel)

private theorem point1378 : ArcPoint 1378 (19174611 / 10000) (49120070861 / 50000000) := by
  exact
    arc_point _ _ _ 9 (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel)

private theorem point1379 : ArcPoint 1379 (3853881 / 2000) (49366286241 / 50000000) := by
  exact
    arc_point _ _ _ 9 (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel)

private theorem point1380 : ArcPoint 1380 (19364673 / 10000) (99227471561 / 100000000) := by
  exact
    arc_point _ _ _ 9 (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel)

private theorem point1381 : ArcPoint 1381 (9730209 / 5000) (24931212833 / 25000000) := by
  exact
    arc_point _ _ _ 9 (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel)

private theorem left1375 :
    midRow19.midSum true 1210 165 = 60023940271737101323271124583170864021477214892 := by
  decide +kernel

private theorem right1375 :
    midRow19.midSum false 1376 723 = -11323601259632623985228770654609467832747032136 := by
  decide +kernel

private theorem cell1375 (hrh : RiemannHypothesis) :
    MassSpan SignedMassAbove ((2361631 / 1250 : ℚ) : ℝ) ((3797287 / 2000 : ℚ) : ℝ) := by
  refine
    mid_row_19_valid.arc_of_points (by decide +kernel) hrh
      (ShortRow.arc_prefix (mid_19_prefix le_rfl)) point1375 point1376 164 723 0 (by decide)
      (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) ?sub_left
      ?sub_right
  all_goals
    rw [ShortRow.arcTotal, ShortRow.arcCredit, left1375, right1375]
    decide +kernel

private theorem left1376 :
    midRow19.midSum true 1210 166 = 60387193367755037868606040277898745155569633152 := by
  exact ShortRow.mid_forward left1375 (k := 1375) (by decide) (by decide +kernel)

private theorem right1376 :
    midRow19.midSum false 1377 722 = -11202503704061685722011297545167180246485189500 := by
  exact ShortRow.mid_backward (k := 1376) (i := 722) right1375 (by decide +kernel)

private theorem cell1376 (hrh : RiemannHypothesis) :
    MassSpan SignedMassAbove ((3797287 / 2000 : ℚ) : ℝ) ((1192518 / 625 : ℚ) : ℝ) := by
  refine
    mid_row_19_valid.arc_of_points (by decide +kernel) hrh
      (ShortRow.arc_prefix (mid_19_prefix le_rfl)) point1376 point1377 165 722 0 (by decide)
      (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) ?sub_left
      ?sub_right
  all_goals
    rw [ShortRow.arcTotal, ShortRow.arcCredit, left1376, right1376]
    decide +kernel

private theorem left1377 :
    midRow19.midSum true 1210 167 = 60749227087227478826214972668466893350772574576 := by
  exact ShortRow.mid_forward left1376 (k := 1376) (by decide) (by decide +kernel)

private theorem right1377 :
    midRow19.midSum false 1378 721 = -11081812632676611894347778448272204132944399444 := by
  exact ShortRow.mid_backward (k := 1377) (i := 721) right1376 (by decide +kernel)

private theorem cell1377 (hrh : RiemannHypothesis) :
    MassSpan SignedMassAbove ((1192518 / 625 : ℚ) : ℝ) ((19174611 / 10000 : ℚ) : ℝ) := by
  refine
    mid_row_19_valid.arc_of_points (by decide +kernel) hrh
      (ShortRow.arc_prefix (mid_19_prefix le_rfl)) point1377 point1378 166 721 0 (by decide)
      (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) ?sub_left
      ?sub_right
  all_goals
    rw [ShortRow.arcTotal, ShortRow.arcCredit, left1377, right1377]
    decide +kernel

private theorem left1378 :
    midRow19.midSum true 1210 168 = 61110020078108802065180591491073979192660266012 := by
  exact ShortRow.mid_forward left1377 (k := 1377) (by decide) (by decide +kernel)

private theorem right1378 :
    midRow19.midSum false 1379 720 = -10961535162825943202988323716612667224785165628 := by
  exact ShortRow.mid_backward (k := 1378) (i := 720) right1377 (by decide +kernel)

private theorem cell1378 (hrh : RiemannHypothesis) :
    MassSpan SignedMassAbove ((19174611 / 10000 : ℚ) : ℝ) ((3853881 / 2000 : ℚ) : ℝ) := by
  refine
    mid_row_19_valid.arc_of_points (by decide +kernel) hrh
      (ShortRow.arc_prefix (mid_19_prefix le_rfl)) point1378 point1379 167 720 0 (by decide)
      (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) ?sub_left
      ?sub_right
  all_goals
    rw [ShortRow.arcTotal, ShortRow.arcCredit, left1378, right1378]
    decide +kernel

private theorem left1379 :
    midRow19.midSum true 1210 169 = 61469550804936469887866652411407495430489263676 := by
  exact ShortRow.mid_forward left1378 (k := 1378) (by decide) (by decide +kernel)

private theorem right1379 :
    midRow19.midSum false 1380 719 = -10841676772861379416961657218479969627919668708 := by
  exact ShortRow.mid_backward (k := 1379) (i := 719) right1378 (by decide +kernel)

private theorem cell1379 (hrh : RiemannHypothesis) :
    MassSpan SignedMassAbove ((3853881 / 2000 : ℚ) : ℝ) ((19364673 / 10000 : ℚ) : ℝ) := by
  refine
    mid_row_19_valid.arc_of_points (by decide +kernel) hrh
      (ShortRow.arc_prefix (mid_19_prefix le_rfl)) point1379 point1380 168 719 0 (by decide)
      (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) ?sub_left
      ?sub_right
  all_goals
    rw [ShortRow.arcTotal, ShortRow.arcCredit, left1379, right1379]
    decide +kernel

private theorem left1380 :
    midRow19.midSum true 1210 170 = 61827787214579450525135072662186447455292393800 := by
  exact ShortRow.mid_forward left1379 (k := 1379) (by decide) (by decide +kernel)

private theorem right1380 :
    midRow19.midSum false 1381 718 = -10722249813293027094480929010552483886029734656 := by
  exact ShortRow.mid_backward (k := 1380) (i := 718) right1379 (by decide +kernel)

private theorem cell1380 (hrh : RiemannHypothesis) :
    MassSpan SignedMassAbove ((19364673 / 10000 : ℚ) : ℝ) ((9730209 / 5000 : ℚ) : ℝ) := by
  refine
    mid_row_19_valid.arc_of_points (by decide +kernel) hrh
      (ShortRow.arc_prefix (mid_19_prefix le_rfl)) point1380 point1381 169 718 0 (by decide)
      (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) ?sub_left
      ?sub_right
  all_goals
    rw [ShortRow.arcTotal, ShortRow.arcCredit, left1380, right1380]
    decide +kernel

/-- The two endpoint tests on each cell of row 19 give the continuous
comparison from 1889.3048 through 1946.0418. The exponential bounds
at the internal knots are shared by both adjacent cells. -/
theorem arc_1375_through_1381 (hrh : RiemannHypothesis) :
    MassSpan SignedMassAbove 1889.3048 1946.0418 := by
  have h := cell1375 hrh
  have h := h.join (cell1376 hrh)
  have h := h.join (cell1377 hrh)
  have h := h.join (cell1378 hrh)
  have h := h.join (cell1379 hrh)
  have h := h.join (cell1380 hrh)
  norm_num only at h ⊢
  exact h

end PseudoPrime.PrimeTestBounds.MillerRabin
