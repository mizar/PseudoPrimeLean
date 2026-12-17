/-
Copyright (c) 2026 Mizar. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mizar
-/

module

public import PseudoPrime.PrimeTestBounds.MillerRabin.FixedShortMidStep
public import PseudoPrime.PrimeTestBounds.MillerRabin.FixedShortMidPrefix06
import all PseudoPrime.PrimeTestBounds.MillerRabin.FixedShortMidRow06

/-! # Moving comparisons on row 8 from knot 1265 through 1275 -/

@[expose] public section

namespace PseudoPrime.PrimeTestBounds.MillerRabin

private theorem point1265 : ArcPoint 1265 (275129 / 250) (55835781367 / 100000000) := by
  exact
    arc_point _ _ _ 8 (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel)

private theorem point1266 : ArcPoint 1266 (552957 / 500) (28057829693 / 50000000) := by
  exact
    arc_point _ _ _ 8 (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel)

private theorem point1267 : ArcPoint 1267 (11113391 / 10000) (56396940299 / 100000000) := by
  exact
    arc_point _ _ _ 8 (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel)

private theorem point1268 : ArcPoint 1268 (1395989 / 1250) (56679631139 / 100000000) := by
  exact
    arc_point _ _ _ 8 (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel)

private theorem point1269 : ArcPoint 1269 (2244541 / 2000) (14240934743 / 25000000) := by
  exact
    arc_point _ _ _ 8 (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel)

private theorem point1270 : ArcPoint 1270 (11277771 / 10000) (28624635451 / 50000000) := by
  exact
    arc_point _ _ _ 8 (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel)

private theorem point1271 : ArcPoint 1271 (11333113 / 10000) (28768117033 / 50000000) := by
  exact
    arc_point _ _ _ 8 (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel)

private theorem point1272 : ArcPoint 1272 (1138873 / 1000) (1445615891 / 2500000) := by
  exact
    arc_point _ _ _ 8 (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel)

private theorem point1273 : ArcPoint 1273 (91557 / 80) (3632155177 / 6250000) := by
  exact
    arc_point _ _ _ 8 (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel)

private theorem point1274 : ArcPoint 1274 (28752 / 25) (5840578289 / 10000000) := by
  exact
    arc_point _ _ _ 8 (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel)

private theorem point1275 : ArcPoint 1275 (5778627 / 5000) (11739708619 / 20000000) := by
  exact
    arc_point _ _ _ 8 (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel)

private theorem left1265 :
    midRow8.midSum true 1210 55 = 12403139201483484515498791459504417464374659248 := by
  decide +kernel

private theorem right1265 :
    midRow8.midSum false 1266 833 = -6698840935753541466822420467692700577785964904 := by
  decide +kernel

private theorem cell1265 (hrh : RiemannHypothesis) :
    MassSpan SignedMassAbove ((275129 / 250 : ℚ) : ℝ) ((552957 / 500 : ℚ) : ℝ) := by
  refine
    mid_row_8_valid.arc_of_points (by decide +kernel) hrh
      (ShortRow.arc_prefix (mid_8_prefix le_rfl)) point1265 point1266 54 833 0 (by decide)
      (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) ?sub_left
      ?sub_right
  all_goals
    rw [ShortRow.arcTotal, ShortRow.arcCredit, left1265, right1265]
    decide +kernel

private theorem left1266 :
    midRow8.midSum true 1210 56 = 12613206001856883468325744766409977739347395660 := by
  exact ShortRow.mid_forward left1265 (k := 1265) (by decide) (by decide +kernel)

private theorem right1266 :
    midRow8.midSum false 1267 832 = -6628805631958735169870650952930341111291772236 := by
  exact ShortRow.mid_backward (k := 1266) (i := 832) right1265 (by decide +kernel)

private theorem cell1266 (hrh : RiemannHypothesis) :
    MassSpan SignedMassAbove ((552957 / 500 : ℚ) : ℝ) ((11113391 / 10000 : ℚ) : ℝ) := by
  refine
    mid_row_8_valid.arc_of_points (by decide +kernel) hrh
      (ShortRow.arc_prefix (mid_8_prefix le_rfl)) point1266 point1267 55 832 0 (by decide)
      (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) ?sub_left
      ?sub_right
  all_goals
    rw [ShortRow.arcTotal, ShortRow.arcCredit, left1266, right1266]
    decide +kernel

private theorem left1267 :
    midRow8.midSum true 1210 57 = 12822599517450994054045619315997270489014937996 := by
  exact ShortRow.mid_forward left1266 (k := 1266) (by decide) (by decide +kernel)

private theorem right1267 :
    midRow8.midSum false 1268 831 = -6558994781360484505453821870117607004562998376 := by
  exact ShortRow.mid_backward (k := 1267) (i := 831) right1266 (by decide +kernel)

private theorem cell1267 (hrh : RiemannHypothesis) :
    MassSpan SignedMassAbove ((11113391 / 10000 : ℚ) : ℝ) ((1395989 / 1250 : ℚ) : ℝ) := by
  refine
    mid_row_8_valid.arc_of_points (by decide +kernel) hrh
      (ShortRow.arc_prefix (mid_8_prefix le_rfl)) point1267 point1268 56 831 0 (by decide)
      (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) ?sub_left
      ?sub_right
  all_goals
    rw [ShortRow.arcTotal, ShortRow.arcCredit, left1267, right1267]
    decide +kernel

private theorem left1268 :
    midRow8.midSum true 1210 58 = 13031307719686376505176302028748770248637410188 := by
  exact ShortRow.mid_forward left1267 (k := 1267) (by decide) (by decide +kernel)

private theorem right1268 :
    midRow8.midSum false 1269 830 = -6489412393485269392877149022555506980640204432 := by
  exact ShortRow.mid_backward (k := 1268) (i := 830) right1267 (by decide +kernel)

private theorem cell1268 (hrh : RiemannHypothesis) :
    MassSpan SignedMassAbove ((1395989 / 1250 : ℚ) : ℝ) ((2244541 / 2000 : ℚ) : ℝ) := by
  refine
    mid_row_8_valid.arc_of_points (by decide +kernel) hrh
      (ShortRow.arc_prefix (mid_8_prefix le_rfl)) point1268 point1269 57 830 0 (by decide)
      (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) ?sub_left
      ?sub_right
  all_goals
    rw [ShortRow.arcTotal, ShortRow.arcCredit, left1268, right1268]
    decide +kernel

private theorem left1269 :
    midRow8.midSum true 1210 59 = 13239318476314047042859938823361338853745076192 := by
  exact ShortRow.mid_forward left1268 (k := 1268) (by decide) (by decide +kernel)

private theorem right1269 :
    midRow8.midSum false 1270 829 = -6420060786094049893035256972838355889363603196 := by
  exact ShortRow.mid_backward (k := 1269) (i := 829) right1268 (by decide +kernel)

private theorem cell1269 (hrh : RiemannHypothesis) :
    MassSpan SignedMassAbove ((2244541 / 2000 : ℚ) : ℝ) ((11277771 / 10000 : ℚ) : ℝ) := by
  refine
    mid_row_8_valid.arc_of_points (by decide +kernel) hrh
      (ShortRow.arc_prefix (mid_8_prefix le_rfl)) point1269 point1270 58 829 0 (by decide)
      (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) ?sub_left
      ?sub_right
  all_goals
    rw [ShortRow.arcTotal, ShortRow.arcCredit, left1269, right1269]
    decide +kernel

private theorem left1270 :
    midRow8.midSum true 1210 60 = 13446611284390032224960064770598031233185355464 := by
  exact ShortRow.mid_forward left1269 (k := 1269) (by decide) (by decide +kernel)

private theorem right1270 :
    midRow8.midSum false 1271 828 = -6350948485297077467995939175000707044726858156 := by
  exact ShortRow.mid_backward (k := 1270) (i := 828) right1269 (by decide +kernel)

private theorem cell1270 (hrh : RiemannHypothesis) :
    MassSpan SignedMassAbove ((11277771 / 10000 : ℚ) : ℝ) ((11333113 / 10000 : ℚ) : ℝ) := by
  refine
    mid_row_8_valid.arc_of_points (by decide +kernel) hrh
      (ShortRow.arc_prefix (mid_8_prefix le_rfl)) point1270 point1271 59 828 0 (by decide)
      (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) ?sub_left
      ?sub_right
  all_goals
    rw [ShortRow.arcTotal, ShortRow.arcCredit, left1270, right1270]
    decide +kernel

private theorem left1271 :
    midRow8.midSum true 1210 61 = 13653181135862332539096199560515489498302031928 := by
  exact ShortRow.mid_forward left1270 (k := 1270) (by decide) (by decide +kernel)

private theorem right1271 :
    midRow8.midSum false 1272 827 = -6282078921379810125980320535828294388407977044 := by
  exact ShortRow.mid_backward (k := 1271) (i := 827) right1270 (by decide +kernel)

private theorem cell1271 (hrh : RiemannHypothesis) :
    MassSpan SignedMassAbove ((11333113 / 10000 : ℚ) : ℝ) ((1138873 / 1000 : ℚ) : ℝ) := by
  refine
    mid_row_8_valid.arc_of_points (by decide +kernel) hrh
      (ShortRow.arc_prefix (mid_8_prefix le_rfl)) point1271 point1272 60 827 0 (by decide)
      (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) ?sub_left
      ?sub_right
  all_goals
    rw [ShortRow.arcTotal, ShortRow.arcCredit, left1271, right1271]
    decide +kernel

private theorem left1272 :
    midRow8.midSum true 1210 62 = 13859010342872549009908610657168709948188041152 := by
  exact ShortRow.mid_forward left1271 (k := 1271) (by decide) (by decide +kernel)

private theorem right1272 :
    midRow8.midSum false 1273 826 = -6213456263973012993368599075694773257436773496 := by
  exact ShortRow.mid_backward (k := 1272) (i := 826) right1271 (by decide +kernel)

private theorem cell1272 (hrh : RiemannHypothesis) :
    MassSpan SignedMassAbove ((1138873 / 1000 : ℚ) : ℝ) ((91557 / 80 : ℚ) : ℝ) := by
  refine
    mid_row_8_valid.arc_of_points (by decide +kernel) hrh
      (ShortRow.arc_prefix (mid_8_prefix le_rfl)) point1272 point1273 61 826 0 (by decide)
      (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) ?sub_left
      ?sub_right
  all_goals
    rw [ShortRow.arcTotal, ShortRow.arcCredit, left1272, right1272]
    decide +kernel

private theorem left1273 :
    midRow8.midSum true 1210 63 = 14064086289421833024441186997072613082972797844 := by
  exact ShortRow.mid_forward left1272 (k := 1272) (by decide) (by decide +kernel)

private theorem right1273 :
    midRow8.midSum false 1274 825 = -6145084718409635604598920505788392890680562300 := by
  exact ShortRow.mid_backward (k := 1273) (i := 825) right1272 (by decide +kernel)

private theorem cell1273 (hrh : RiemannHypothesis) :
    MassSpan SignedMassAbove ((91557 / 80 : ℚ) : ℝ) ((28752 / 25 : ℚ) : ℝ) := by
  refine
    mid_row_8_valid.arc_of_points (by decide +kernel) hrh
      (ShortRow.arc_prefix (mid_8_prefix le_rfl)) point1273 point1274 62 825 0 (by decide)
      (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) ?sub_left
      ?sub_right
  all_goals
    rw [ShortRow.arcTotal, ShortRow.arcCredit, left1273, right1273]
    decide +kernel

private theorem left1274 :
    midRow8.midSum true 1210 64 = 14268396251645328497512962134595516334673186672 := by
  exact ShortRow.mid_forward left1273 (k := 1273) (by decide) (by decide +kernel)

private theorem right1274 :
    midRow8.midSum false 1275 824 = -6076968189545036284052268212014192419980201292 := by
  exact ShortRow.mid_backward (k := 1274) (i := 824) right1273 (by decide +kernel)

private theorem cell1274 (hrh : RiemannHypothesis) :
    MassSpan SignedMassAbove ((28752 / 25 : ℚ) : ℝ) ((5778627 / 5000 : ℚ) : ℝ) := by
  refine
    mid_row_8_valid.arc_of_points (by decide +kernel) hrh
      (ShortRow.arc_prefix (mid_8_prefix le_rfl)) point1274 point1275 63 824 0 (by decide)
      (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) ?sub_left
      ?sub_right
  all_goals
    rw [ShortRow.arcTotal, ShortRow.arcCredit, left1274, right1274]
    decide +kernel

/-- The two endpoint tests on each cell of row 8 give the continuous
comparison from 1100.516 through 1155.7254. The exponential bounds
at the internal knots are shared by both adjacent cells. -/
theorem arc_1265_through_1275 (hrh : RiemannHypothesis) :
    MassSpan SignedMassAbove 1100.516 1155.7254 := by
  have h := cell1265 hrh
  have h := h.join (cell1266 hrh)
  have h := h.join (cell1267 hrh)
  have h := h.join (cell1268 hrh)
  have h := h.join (cell1269 hrh)
  have h := h.join (cell1270 hrh)
  have h := h.join (cell1271 hrh)
  have h := h.join (cell1272 hrh)
  have h := h.join (cell1273 hrh)
  have h := h.join (cell1274 hrh)
  norm_num only at h ⊢
  exact h

end PseudoPrime.PrimeTestBounds.MillerRabin
