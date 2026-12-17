/-
Copyright (c) 2026 Mizar. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mizar
-/

module

public import PseudoPrime.PrimeTestBounds.MillerRabin.FixedShortMidStep
public import PseudoPrime.PrimeTestBounds.MillerRabin.FixedShortMidPrefix12
import all PseudoPrime.PrimeTestBounds.MillerRabin.FixedShortMidRow12

/-! # Moving comparisons on row 15 from knot 1335 through 1345 -/

@[expose] public section

namespace PseudoPrime.PrimeTestBounds.MillerRabin

private theorem point1335 : ArcPoint 1335 (3878737 / 2500) (19808686347 / 25000000) := by
  exact
    arc_point _ _ _ 8 (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel)

private theorem point1336 : ArcPoint 1336 (311829 / 200) (39815955601 / 50000000) := by
  exact
    arc_point _ _ _ 8 (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel)

private theorem point1337 : ArcPoint 1337 (3133667 / 2000) (40015533909 / 50000000) := by
  exact
    arc_point _ _ _ 8 (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel)

private theorem point1338 : ArcPoint 1338 (3936401 / 2500) (16086445043 / 20000000) := by
  exact
    arc_point _ _ _ 8 (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel)

private theorem point1339 : ArcPoint 1339 (15823259 / 10000) (40417696711 / 50000000) := by
  exact
    arc_point _ _ _ 8 (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel)

private theorem point1340 : ArcPoint 1340 (7950651 / 5000) (81240582517 / 100000000) := by
  exact
    arc_point _ _ _ 8 (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel)

private theorem point1341 : ArcPoint 1341 (3195947 / 2000) (10205975329 / 12500000) := by
  exact
    arc_point _ _ _ 8 (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel)

private theorem point1342 : ArcPoint 1342 (200732 / 125) (41028531973 / 50000000) := by
  exact
    arc_point _ _ _ 8 (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel)

private theorem point1343 : ArcPoint 1343 (16137779 / 10000) (8246837669 / 10000000) := by
  exact
    arc_point _ _ _ 8 (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel)

private theorem point1344 : ArcPoint 1344 (8108697 / 5000) (82881751149 / 100000000) := by
  exact
    arc_point _ _ _ 8 (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel)

private theorem point1345 : ArcPoint 1345 (16297407 / 10000) (16659439531 / 20000000) := by
  exact
    arc_point _ _ _ 8 (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel)

private theorem left1335 :
    midRow15.midSum true 1210 125 = 155310290200279719495795074974722706440189362384 := by
  decide +kernel

private theorem right1335 :
    midRow15.midSum false 1336 763 = -37374067406264067004107428791711967041737134928 := by
  decide +kernel

private theorem cell1335 (hrh : RiemannHypothesis) :
    MassSpan SignedMassAbove ((3878737 / 2500 : ℚ) : ℝ) ((311829 / 200 : ℚ) : ℝ) := by
  refine
    mid_row_15_valid.arc_of_points (by decide +kernel) hrh
      (ShortRow.arc_prefix (mid_15_prefix le_rfl)) point1335 point1336 124 763 0 (by decide)
      (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) ?sub_left
      ?sub_right
  all_goals
    rw [ShortRow.arcTotal, ShortRow.arcCredit, left1335, right1335]
    decide +kernel

private theorem left1336 :
    midRow15.midSum true 1210 126 = 156499886501168139622494989087547415824777495272 := by
  exact ShortRow.mid_forward left1335 (k := 1335) (by decide) (by decide +kernel)

private theorem right1336 :
    midRow15.midSum false 1337 762 = -36977482881881282234573287322541587460243035548 := by
  exact ShortRow.mid_backward (k := 1336) (i := 762) right1335 (by decide +kernel)

private theorem cell1336 (hrh : RiemannHypothesis) :
    MassSpan SignedMassAbove ((311829 / 200 : ℚ) : ℝ) ((3133667 / 2000 : ℚ) : ℝ) := by
  refine
    mid_row_15_valid.arc_of_points (by decide +kernel) hrh
      (ShortRow.arc_prefix (mid_15_prefix le_rfl)) point1336 point1337 125 762 0 (by decide)
      (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) ?sub_left
      ?sub_right
  all_goals
    rw [ShortRow.arcTotal, ShortRow.arcCredit, left1336, right1336]
    decide +kernel

private theorem left1337 :
    midRow15.midSum true 1210 127 = 157685571971963008405417441480719076389649289348 := by
  exact ShortRow.mid_forward left1336 (k := 1336) (by decide) (by decide +kernel)

private theorem right1337 :
    midRow15.midSum false 1338 761 = -36582202068038503698153201466842016569220028260 := by
  exact ShortRow.mid_backward (k := 1337) (i := 761) right1336 (by decide +kernel)

private theorem cell1337 (hrh : RiemannHypothesis) :
    MassSpan SignedMassAbove ((3133667 / 2000 : ℚ) : ℝ) ((3936401 / 2500 : ℚ) : ℝ) := by
  refine
    mid_row_15_valid.arc_of_points (by decide +kernel) hrh
      (ShortRow.arc_prefix (mid_15_prefix le_rfl)) point1337 point1338 126 761 0 (by decide)
      (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) ?sub_left
      ?sub_right
  all_goals
    rw [ShortRow.arcTotal, ShortRow.arcCredit, left1337, right1337]
    decide +kernel

private theorem left1338 :
    midRow15.midSum true 1210 128 = 158867277513900614451777548798755589419349819948 := by
  exact ShortRow.mid_forward left1337 (k := 1337) (by decide) (by decide +kernel)

private theorem right1338 :
    midRow15.midSum false 1339 760 = -36188247997656968500152598104220497147323383264 := by
  exact ShortRow.mid_backward (k := 1338) (i := 760) right1337 (by decide +kernel)

private theorem cell1338 (hrh : RiemannHypothesis) :
    MassSpan SignedMassAbove ((3936401 / 2500 : ℚ) : ℝ) ((15823259 / 10000 : ℚ) : ℝ) := by
  refine
    mid_row_15_valid.arc_of_points (by decide +kernel) hrh
      (ShortRow.arc_prefix (mid_15_prefix le_rfl)) point1338 point1339 127 760 0 (by decide)
      (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) ?sub_left
      ?sub_right
  all_goals
    rw [ShortRow.arcTotal, ShortRow.arcCredit, left1338, right1338]
    decide +kernel

private theorem left1339 :
    midRow15.midSum true 1210 129 = 160044933433764085970445902550269116543206420404 := by
  exact ShortRow.mid_forward left1338 (k := 1338) (by decide) (by decide +kernel)

private theorem right1339 :
    midRow15.midSum false 1340 759 = -35795630323889197463462210811868025440209177492 := by
  exact ShortRow.mid_backward (k := 1339) (i := 759) right1338 (by decide +kernel)

private theorem cell1339 (hrh : RiemannHypothesis) :
    MassSpan SignedMassAbove ((15823259 / 10000 : ℚ) : ℝ) ((7950651 / 5000 : ℚ) : ℝ) := by
  refine
    mid_row_15_valid.arc_of_points (by decide +kernel) hrh
      (ShortRow.arc_prefix (mid_15_prefix le_rfl)) point1339 point1340 128 759 0 (by decide)
      (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) ?sub_left
      ?sub_right
  all_goals
    rw [ShortRow.arcTotal, ShortRow.arcCredit, left1339, right1339]
    decide +kernel

private theorem left1340 :
    midRow15.midSum true 1210 130 = 161218394418095573255805586056625096371455225728 := by
  exact ShortRow.mid_forward left1339 (k := 1339) (by decide) (by decide +kernel)

private theorem right1340 :
    midRow15.midSum false 1341 758 = -35404410790915845188255339624790586814788785788 := by
  exact ShortRow.mid_backward (k := 1340) (i := 758) right1339 (by decide +kernel)

private theorem cell1340 (hrh : RiemannHypothesis) :
    MassSpan SignedMassAbove ((7950651 / 5000 : ℚ) : ℝ) ((3195947 / 2000 : ℚ) : ℝ) := by
  refine
    mid_row_15_valid.arc_of_points (by decide +kernel) hrh
      (ShortRow.arc_prefix (mid_15_prefix le_rfl)) point1340 point1341 129 758 0 (by decide)
      (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) ?sub_left
      ?sub_right
  all_goals
    rw [ShortRow.arcTotal, ShortRow.arcCredit, left1340, right1340]
    decide +kernel

private theorem left1341 :
    midRow15.midSum true 1210 131 = 162387637114705122104741182322626667141394872636 := by
  exact ShortRow.mid_forward left1340 (k := 1340) (by decide) (by decide +kernel)

private theorem right1341 :
    midRow15.midSum false 1342 757 = -35014611032957293796506999762384630120317809716 := by
  exact ShortRow.mid_backward (k := 1341) (i := 757) right1340 (by decide +kernel)

private theorem cell1341 (hrh : RiemannHypothesis) :
    MassSpan SignedMassAbove ((3195947 / 2000 : ℚ) : ℝ) ((200732 / 125 : ℚ) : ℝ) := by
  refine
    mid_row_15_valid.arc_of_points (by decide +kernel) hrh
      (ShortRow.arc_prefix (mid_15_prefix le_rfl)) point1341 point1342 130 757 0 (by decide)
      (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) ?sub_left
      ?sub_right
  all_goals
    rw [ShortRow.arcTotal, ShortRow.arcCredit, left1341, right1341]
    decide +kernel

private theorem left1342 :
    midRow15.midSum true 1210 132 = 163552548604813504674884914464047220966389227816 := by
  exact ShortRow.mid_forward left1341 (k := 1341) (by decide) (by decide +kernel)

private theorem right1342 :
    midRow15.midSum false 1343 756 = -34626255111686849461407613951815540484468917148 := by
  exact ShortRow.mid_backward (k := 1342) (i := 756) right1341 (by decide +kernel)

private theorem cell1342 (hrh : RiemannHypothesis) :
    MassSpan SignedMassAbove ((200732 / 125 : ℚ) : ℝ) ((16137779 / 10000 : ℚ) : ℝ) := by
  refine
    mid_row_15_valid.arc_of_points (by decide +kernel) hrh
      (ShortRow.arc_prefix (mid_15_prefix le_rfl)) point1342 point1343 131 756 0 (by decide)
      (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) ?sub_left
      ?sub_right
  all_goals
    rw [ShortRow.arcTotal, ShortRow.arcCredit, left1342, right1342]
    decide +kernel

private theorem left1343 :
    midRow15.midSum true 1210 133 = 164713056086756256671804396040335415300879108316 := by
  exact ShortRow.mid_forward left1342 (k := 1342) (by decide) (by decide +kernel)

private theorem right1343 :
    midRow15.midSum false 1344 755 = -34239367294326000255290109538668752003202547048 := by
  exact ShortRow.mid_backward (k := 1343) (i := 755) right1342 (by decide +kernel)

private theorem cell1343 (hrh : RiemannHypothesis) :
    MassSpan SignedMassAbove ((16137779 / 10000 : ℚ) : ℝ) ((8108697 / 5000 : ℚ) : ℝ) := by
  refine
    mid_row_15_valid.arc_of_points (by decide +kernel) hrh
      (ShortRow.arc_prefix (mid_15_prefix le_rfl)) point1343 point1344 132 755 0 (by decide)
      (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) ?sub_left
      ?sub_right
  all_goals
    rw [ShortRow.arcTotal, ShortRow.arcCredit, left1343, right1343]
    decide +kernel

private theorem left1344 :
    midRow15.midSum true 1210 134 = 165869086137856141879612947652579950346177840560 := by
  exact ShortRow.mid_forward left1343 (k := 1343) (by decide) (by decide +kernel)

private theorem right1344 :
    midRow15.midSum false 1345 754 = -33853972055100491557607539662153933676879385752 := by
  exact ShortRow.mid_backward (k := 1344) (i := 754) right1343 (by decide +kernel)

private theorem cell1344 (hrh : RiemannHypothesis) :
    MassSpan SignedMassAbove ((8108697 / 5000 : ℚ) : ℝ) ((16297407 / 10000 : ℚ) : ℝ) := by
  refine
    mid_row_15_valid.arc_of_points (by decide +kernel) hrh
      (ShortRow.arc_prefix (mid_15_prefix le_rfl)) point1344 point1345 133 754 0 (by decide)
      (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) ?sub_left
      ?sub_right
  all_goals
    rw [ShortRow.arcTotal, ShortRow.arcCredit, left1344, right1344]
    decide +kernel

/-- The two endpoint tests on each cell of row 15 give the continuous
comparison from 1551.4948 through 1629.7407. The exponential bounds
at the internal knots are shared by both adjacent cells. -/
theorem arc_1335_through_1345 (hrh : RiemannHypothesis) :
    MassSpan SignedMassAbove 1551.4948 1629.7407 := by
  have h := cell1335 hrh
  have h := h.join (cell1336 hrh)
  have h := h.join (cell1337 hrh)
  have h := h.join (cell1338 hrh)
  have h := h.join (cell1339 hrh)
  have h := h.join (cell1340 hrh)
  have h := h.join (cell1341 hrh)
  have h := h.join (cell1342 hrh)
  have h := h.join (cell1343 hrh)
  have h := h.join (cell1344 hrh)
  norm_num only at h ⊢
  exact h

end PseudoPrime.PrimeTestBounds.MillerRabin
