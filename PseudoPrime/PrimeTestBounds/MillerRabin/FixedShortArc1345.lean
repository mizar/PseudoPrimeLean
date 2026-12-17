/-
Copyright (c) 2026 Mizar. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mizar
-/

module

public import PseudoPrime.PrimeTestBounds.MillerRabin.FixedShortMidStep
public import PseudoPrime.PrimeTestBounds.MillerRabin.FixedShortMidPrefix12
import all PseudoPrime.PrimeTestBounds.MillerRabin.FixedShortMidRow12

/-! # Moving comparisons on row 16 from knot 1345 through 1355 -/

@[expose] public section

namespace PseudoPrime.PrimeTestBounds.MillerRabin

private theorem point1345 : ArcPoint 1345 (16297407 / 10000) (16659439531 / 20000000) := by
  exact
    arc_point _ _ _ 8 (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel)

private theorem point1346 : ArcPoint 1346 (16377819 / 10000) (20928681649 / 25000000) := by
  exact
    arc_point _ _ _ 8 (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel)

private theorem point1347 : ArcPoint 1347 (16458633 / 10000) (84134348409 / 100000000) := by
  exact
    arc_point _ _ _ 8 (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel)

private theorem point1348 : ArcPoint 1348 (4134963 / 2500) (42278036793 / 50000000) := by
  exact
    arc_point _ _ _ 8 (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel)

private theorem point1349 : ArcPoint 1349 (4155369 / 2500) (21244978167 / 25000000) := by
  exact
    arc_point _ _ _ 8 (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel)

private theorem point1350 : ArcPoint 1350 (4175877 / 2500) (85405876253 / 100000000) := by
  exact
    arc_point _ _ _ 8 (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel)

private theorem point1351 : ArcPoint 1351 (335719 / 200) (85833974989 / 100000000) := by
  exact
    arc_point _ _ _ 8 (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel)

private theorem point1352 : ArcPoint 1352 (4217201 / 2500) (86264219579 / 100000000) := by
  exact
    arc_point _ _ _ 8 (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel)

private theorem point1353 : ArcPoint 1353 (2119009 / 1250) (86696620779 / 100000000) := by
  exact
    arc_point _ _ _ 8 (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel)

private theorem point1354 : ArcPoint 1354 (4258939 / 2500) (435655947 / 500000) := by
  exact
    arc_point _ _ _ 8 (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel)

private theorem point1355 : ArcPoint 1355 (8559929 / 5000) (5472996019 / 6250000) := by
  exact
    arc_point _ _ _ 8 (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel)

private theorem left1345 :
    midRow16.midSum true 1210 135 = 174770344431741537415391853054130805399384061488 := by
  decide +kernel

private theorem right1345 :
    midRow16.midSum false 1346 753 = -39275480451480380493920784885752988870673054032 := by
  decide +kernel

private theorem cell1345 (hrh : RiemannHypothesis) :
    MassSpan SignedMassAbove ((16297407 / 10000 : ℚ) : ℝ) ((16377819 / 10000 : ℚ) : ℝ) := by
  refine
    mid_row_16_valid.arc_of_points (by decide +kernel) hrh
      (ShortRow.arc_prefix (mid_16_prefix le_rfl)) point1345 point1346 134 753 0 (by decide)
      (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) ?sub_left
      ?sub_right
  all_goals
    rw [ShortRow.arcTotal, ShortRow.arcCredit, left1345, right1345]
    decide +kernel

private theorem left1346 :
    midRow16.midSum true 1210 136 = 176021268479026822731065920854794353453836994700 := by
  exact ShortRow.mid_forward left1345 (k := 1345) (by decide) (by decide +kernel)

private theorem right1346 :
    midRow16.midSum false 1347 752 = -38858453309847480585731214661179712069058893120 := by
  exact ShortRow.mid_backward (k := 1346) (i := 752) right1345 (by decide +kernel)

private theorem cell1346 (hrh : RiemannHypothesis) :
    MassSpan SignedMassAbove ((16377819 / 10000 : ℚ) : ℝ) ((16458633 / 10000 : ℚ) : ℝ) := by
  refine
    mid_row_16_valid.arc_of_points (by decide +kernel) hrh
      (ShortRow.arc_prefix (mid_16_prefix le_rfl)) point1346 point1347 135 752 0 (by decide)
      (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) ?sub_left
      ?sub_right
  all_goals
    rw [ShortRow.arcTotal, ShortRow.arcCredit, left1346, right1346]
    decide +kernel

private theorem left1347 :
    midRow16.midSum true 1210 137 = 177268074616246169008987057459047876440914110884 := by
  exact ShortRow.mid_forward left1346 (k := 1346) (by decide) (by decide +kernel)

private theorem right1347 :
    midRow16.midSum false 1348 751 = -38442798905491670429029940386986294516298319620 := by
  exact ShortRow.mid_backward (k := 1347) (i := 751) right1346 (by decide +kernel)

private theorem cell1347 (hrh : RiemannHypothesis) :
    MassSpan SignedMassAbove ((16458633 / 10000 : ℚ) : ℝ) ((4134963 / 2500 : ℚ) : ℝ) := by
  refine
    mid_row_16_valid.arc_of_points (by decide +kernel) hrh
      (ShortRow.arc_prefix (mid_16_prefix le_rfl)) point1347 point1348 136 751 0 (by decide)
      (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) ?sub_left
      ?sub_right
  all_goals
    rw [ShortRow.arcTotal, ShortRow.arcCredit, left1347, right1347]
    decide +kernel

private theorem left1348 :
    midRow16.midSum true 1210 138 = 178510690127765942893733769502801818491036019304 := by
  exact ShortRow.mid_forward left1347 (k := 1347) (by decide) (by decide +kernel)

private theorem right1348 :
    midRow16.midSum false 1349 750 = -38028541476957494447299089163567101394230378812 := by
  exact ShortRow.mid_backward (k := 1348) (i := 750) right1347 (by decide +kernel)

private theorem cell1348 (hrh : RiemannHypothesis) :
    MassSpan SignedMassAbove ((4134963 / 2500 : ℚ) : ℝ) ((4155369 / 2500 : ℚ) : ℝ) := by
  refine
    mid_row_16_valid.arc_of_points (by decide +kernel) hrh
      (ShortRow.arc_prefix (mid_16_prefix le_rfl)) point1348 point1349 137 750 0 (by decide)
      (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) ?sub_left
      ?sub_right
  all_goals
    rw [ShortRow.arcTotal, ShortRow.arcCredit, left1348, right1348]
    decide +kernel

private theorem left1349 :
    midRow16.midSum true 1210 139 = 179749041672443043339783356137943843467211477568 := by
  exact ShortRow.mid_forward left1348 (k := 1348) (by decide) (by decide +kernel)

private theorem right1349 :
    midRow16.midSum false 1350 749 = -37615691893953759445954174173839272989974889828 := by
  exact ShortRow.mid_backward (k := 1349) (i := 749) right1348 (by decide +kernel)

private theorem cell1349 (hrh : RiemannHypothesis) :
    MassSpan SignedMassAbove ((4155369 / 2500 : ℚ) : ℝ) ((4175877 / 2500 : ℚ) : ℝ) := by
  refine
    mid_row_16_valid.arc_of_points (by decide +kernel) hrh
      (ShortRow.arc_prefix (mid_16_prefix le_rfl)) point1349 point1350 138 749 0 (by decide)
      (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) ?sub_left
      ?sub_right
  all_goals
    rw [ShortRow.arcTotal, ShortRow.arcCredit, left1349, right1349]
    decide +kernel

private theorem left1350 :
    midRow16.midSum true 1210 140 = 180982978523811712266479836886243600608237058928 := by
  exact ShortRow.mid_forward left1349 (k := 1349) (by decide) (by decide +kernel)

private theorem right1350 :
    midRow16.midSum false 1351 748 = -37204313704427830460247731646307343716302154364 := by
  exact ShortRow.mid_backward (k := 1350) (i := 748) right1349 (by decide +kernel)

private theorem cell1350 (hrh : RiemannHypothesis) :
    MassSpan SignedMassAbove ((4175877 / 2500 : ℚ) : ℝ) ((335719 / 200 : ℚ) : ℝ) := by
  refine
    mid_row_16_valid.arc_of_points (by decide +kernel) hrh
      (ShortRow.arc_prefix (mid_16_prefix le_rfl)) point1350 point1351 139 748 0 (by decide)
      (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) ?sub_left
      ?sub_right
  all_goals
    rw [ShortRow.arcTotal, ShortRow.arcCredit, left1350, right1350]
    decide +kernel

private theorem left1351 :
    midRow16.midSum true 1210 141 = 182212471856718642707694941484387075100806874692 := by
  exact ShortRow.mid_forward left1350 (k := 1350) (by decide) (by decide +kernel)

private theorem right1351 :
    midRow16.midSum false 1352 747 = -36794430366328684704769080147412013925902868064 := by
  exact ShortRow.mid_backward (k := 1351) (i := 747) right1350 (by decide +kernel)

private theorem cell1351 (hrh : RiemannHypothesis) :
    MassSpan SignedMassAbove ((335719 / 200 : ℚ) : ℝ) ((4217201 / 2500 : ℚ) : ℝ) := by
  refine
    mid_row_16_valid.arc_of_points (by decide +kernel) hrh
      (ShortRow.arc_prefix (mid_16_prefix le_rfl)) point1351 point1352 140 747 0 (by decide)
      (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) ?sub_left
      ?sub_right
  all_goals
    rw [ShortRow.arcTotal, ShortRow.arcCredit, left1351, right1351]
    decide +kernel

private theorem left1352 :
    midRow16.midSum true 1210 142 = 183437404976716423194678343701768236210840516572 := by
  exact ShortRow.mid_forward left1351 (k := 1351) (by decide) (by decide +kernel)

private theorem right1352 :
    midRow16.midSum false 1353 746 = -36386067200466565792551641122007264930979869284 := by
  exact ShortRow.mid_backward (k := 1352) (i := 746) right1351 (by decide +kernel)

private theorem cell1352 (hrh : RiemannHypothesis) :
    MassSpan SignedMassAbove ((4217201 / 2500 : ℚ) : ℝ) ((2119009 / 1250 : ℚ) : ℝ) := by
  refine
    mid_row_16_valid.arc_of_points (by decide +kernel) hrh
      (ShortRow.arc_prefix (mid_16_prefix le_rfl)) point1352 point1353 141 746 0 (by decide)
      (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) ?sub_left
      ?sub_right
  all_goals
    rw [ShortRow.arcTotal, ShortRow.arcCredit, left1352, right1352]
    decide +kernel

private theorem left1353 :
    midRow16.midSum true 1210 143 = 184657701272520041222654774957484032456410008556 := by
  exact ShortRow.mid_forward left1352 (k := 1352) (by decide) (by decide +kernel)

private theorem right1353 :
    midRow16.midSum false 1354 745 = -35979249743936477863321261841254059002272489272 := by
  exact ShortRow.mid_backward (k := 1353) (i := 745) right1352 (by decide +kernel)

private theorem cell1353 (hrh : RiemannHypothesis) :
    MassSpan SignedMassAbove ((2119009 / 1250 : ℚ) : ℝ) ((4258939 / 2500 : ℚ) : ℝ) := by
  refine
    mid_row_16_valid.arc_of_points (by decide +kernel) hrh
      (ShortRow.arc_prefix (mid_16_prefix le_rfl)) point1353 point1354 142 745 0 (by decide)
      (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) ?sub_left
      ?sub_right
  all_goals
    rw [ShortRow.arcTotal, ShortRow.arcCredit, left1353, right1353]
    decide +kernel

private theorem left1354 :
    midRow16.midSum true 1210 144 = 185873283479393980752410618253780944858713751884 := by
  exact ShortRow.mid_forward left1353 (k := 1353) (by decide) (by decide +kernel)

private theorem right1354 :
    midRow16.midSum false 1355 744 = -35574003751650259568248771546582839402085702776 := by
  exact ShortRow.mid_backward (k := 1354) (i := 744) right1353 (by decide +kernel)

private theorem cell1354 (hrh : RiemannHypothesis) :
    MassSpan SignedMassAbove ((4258939 / 2500 : ℚ) : ℝ) ((8559929 / 5000 : ℚ) : ℝ) := by
  refine
    mid_row_16_valid.arc_of_points (by decide +kernel) hrh
      (ShortRow.arc_prefix (mid_16_prefix le_rfl)) point1354 point1355 143 744 0 (by decide)
      (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) ?sub_left
      ?sub_right
  all_goals
    rw [ShortRow.arcTotal, ShortRow.arcCredit, left1354, right1354]
    decide +kernel

/-- The two endpoint tests on each cell of row 16 give the continuous
comparison from 1629.7407 through 1711.9858. The exponential bounds
at the internal knots are shared by both adjacent cells. -/
theorem arc_1345_through_1355 (hrh : RiemannHypothesis) :
    MassSpan SignedMassAbove 1629.7407 1711.9858 := by
  have h := cell1345 hrh
  have h := h.join (cell1346 hrh)
  have h := h.join (cell1347 hrh)
  have h := h.join (cell1348 hrh)
  have h := h.join (cell1349 hrh)
  have h := h.join (cell1350 hrh)
  have h := h.join (cell1351 hrh)
  have h := h.join (cell1352 hrh)
  have h := h.join (cell1353 hrh)
  have h := h.join (cell1354 hrh)
  norm_num only at h ⊢
  exact h

end PseudoPrime.PrimeTestBounds.MillerRabin
