/-
Copyright (c) 2026 Mizar. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mizar
-/

module

public import PseudoPrime.PrimeTestBounds.MillerRabin.FixedShortMidStep
public import PseudoPrime.PrimeTestBounds.MillerRabin.FixedShortMidPrefix12
import all PseudoPrime.PrimeTestBounds.MillerRabin.FixedShortMidRow12

/-! # Moving comparisons on row 17 from knot 1355 through 1365 -/

@[expose] public section

namespace PseudoPrime.PrimeTestBounds.MillerRabin

private theorem point1355 : ArcPoint 1355 (8559929 / 5000) (5472996019 / 6250000) := by
  exact
    arc_point _ _ _ 8 (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel)

private theorem point1356 : ArcPoint 1356 (17204381 / 10000) (88006872411 / 100000000) := by
  exact
    arc_point _ _ _ 8 (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel)

private theorem point1357 : ArcPoint 1357 (17289327 / 10000) (17689601739 / 20000000) := by
  exact
    arc_point _ _ _ 8 (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel)

private theorem point1358 : ArcPoint 1358 (17374697 / 10000) (11111419523 / 12500000) := by
  exact
    arc_point _ _ _ 8 (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel)

private theorem point1359 : ArcPoint 1359 (17460493 / 10000) (89336925961 / 100000000) := by
  exact
    arc_point _ _ _ 8 (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel)

private theorem point1360 : ArcPoint 1360 (17546719 / 10000) (44892364583 / 50000000) := by
  exact
    arc_point _ _ _ 8 (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel)

private theorem point1361 : ArcPoint 1361 (141067 / 80) (90234776993 / 100000000) := by
  exact
    arc_point _ _ _ 8 (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel)

private theorem point1362 : ArcPoint 1362 (3544093 / 2000) (18137416139 / 20000000) := by
  exact
    arc_point _ _ _ 8 (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel)

private theorem point1363 : ArcPoint 1363 (17807989 / 10000) (91141651579 / 100000000) := by
  exact
    arc_point _ _ _ 8 (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel)

private theorem point1364 : ArcPoint 1364 (1118497 / 625) (91598501009 / 100000000) := by
  exact
    arc_point _ _ _ 8 (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel)

private theorem point1365 : ArcPoint 1365 (8992177 / 5000) (46028820203 / 50000000) := by
  exact
    arc_point _ _ _ 8 (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel)

private theorem left1355 :
    midRow17.midSum true 1210 145 = 195300198236892530724346792182005945036963896344 := by
  decide +kernel

private theorem right1355 :
    midRow17.midSum false 1356 743 = -41269755429311160584360335815132320818666262992 := by
  decide +kernel

private theorem cell1355 (hrh : RiemannHypothesis) :
    MassSpan SignedMassAbove ((8559929 / 5000 : ℚ) : ℝ) ((17204381 / 10000 : ℚ) : ℝ) := by
  refine
    mid_row_17_valid.arc_of_points (by decide +kernel) hrh
      (ShortRow.arc_prefix (mid_17_prefix le_rfl)) point1355 point1356 144 743 0 (by decide)
      (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) ?sub_left
      ?sub_right
  all_goals
    rw [ShortRow.arcTotal, ShortRow.arcCredit, left1355, right1355]
    decide +kernel

private theorem left1356 :
    midRow17.midSum true 1210 146 = 196614944460914172298798662550002025956126014712 := by
  exact ShortRow.mid_forward left1355 (k := 1355) (by decide) (by decide +kernel)

private theorem right1356 :
    midRow17.midSum false 1357 742 = -40831454225667281219200213303933484800416630928 := by
  exact ShortRow.mid_backward (k := 1356) (i := 742) right1355 (by decide +kernel)

private theorem cell1356 (hrh : RiemannHypothesis) :
    MassSpan SignedMassAbove ((17204381 / 10000 : ℚ) : ℝ) ((17289327 / 10000 : ℚ) : ℝ) := by
  refine
    mid_row_17_valid.arc_of_points (by decide +kernel) hrh
      (ShortRow.arc_prefix (mid_17_prefix le_rfl)) point1356 point1357 145 742 0 (by decide)
      (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) ?sub_left
      ?sub_right
  all_goals
    rw [ShortRow.arcTotal, ShortRow.arcCredit, left1356, right1356]
    decide +kernel

private theorem left1357 :
    midRow17.midSum true 1210 147 = 197925358404594964922100321219869742778102927320 := by
  exact ShortRow.mid_forward left1356 (k := 1356) (by decide) (by decide +kernel)

private theorem right1357 :
    midRow17.midSum false 1358 741 = -40394597216073883604848916324731870868347096960 := by
  exact ShortRow.mid_backward (k := 1357) (i := 741) right1356 (by decide +kernel)

private theorem cell1357 (hrh : RiemannHypothesis) :
    MassSpan SignedMassAbove ((17289327 / 10000 : ℚ) : ℝ) ((17374697 / 10000 : ℚ) : ℝ) := by
  refine
    mid_row_17_valid.arc_of_points (by decide +kernel) hrh
      (ShortRow.arc_prefix (mid_17_prefix le_rfl)) point1357 point1358 146 741 0 (by decide)
      (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) ?sub_left
      ?sub_right
  all_goals
    rw [ShortRow.arcTotal, ShortRow.arcCredit, left1357, right1357]
    decide +kernel

private theorem left1358 :
    midRow17.midSum true 1210 148 = 199231363599674470373497096252541828419480414356 := by
  exact ShortRow.mid_forward left1357 (k := 1357) (by decide) (by decide +kernel)

private theorem right1358 :
    midRow17.midSum false 1359 740 = -39959209889951113783595002246054785940134115676 := by
  exact ShortRow.mid_backward (k := 1358) (i := 740) right1357 (by decide +kernel)

private theorem cell1358 (hrh : RiemannHypothesis) :
    MassSpan SignedMassAbove ((17374697 / 10000 : ℚ) : ℝ) ((17460493 / 10000 : ℚ) : ℝ) := by
  refine
    mid_row_17_valid.arc_of_points (by decide +kernel) hrh
      (ShortRow.arc_prefix (mid_17_prefix le_rfl)) point1358 point1359 147 740 0 (by decide)
      (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) ?sub_left
      ?sub_right
  all_goals
    rw [ShortRow.arcTotal, ShortRow.arcCredit, left1358, right1358]
    decide +kernel

private theorem left1359 :
    midRow17.midSum true 1210 149 = 200532882920148682018572078944275886217709979804 := by
  exact ShortRow.mid_forward left1358 (k := 1358) (by decide) (by decide +kernel)

private theorem right1359 :
    midRow17.midSum false 1360 739 = -39525304563669351961453546958431534345066524464 := by
  exact ShortRow.mid_backward (k := 1359) (i := 739) right1358 (by decide +kernel)

private theorem cell1359 (hrh : RiemannHypothesis) :
    MassSpan SignedMassAbove ((17460493 / 10000 : ℚ) : ℝ) ((17546719 / 10000 : ℚ) : ℝ) := by
  refine
    mid_row_17_valid.arc_of_points (by decide +kernel) hrh
      (ShortRow.arc_prefix (mid_17_prefix le_rfl)) point1359 point1360 148 739 0 (by decide)
      (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) ?sub_left
      ?sub_right
  all_goals
    rw [ShortRow.arcTotal, ShortRow.arcCredit, left1359, right1359]
    decide +kernel

private theorem left1360 :
    midRow17.midSum true 1210 150 = 201829761067116624756392603924456303674561037032 := by
  exact ShortRow.mid_forward left1359 (k := 1359) (by decide) (by decide +kernel)

private theorem right1360 :
    midRow17.midSum false 1361 738 = -39092946127980589105945609413373278903802319140 := by
  exact ShortRow.mid_backward (k := 1360) (i := 738) right1359 (by decide +kernel)

private theorem cell1360 (hrh : RiemannHypothesis) :
    MassSpan SignedMassAbove ((17546719 / 10000 : ℚ) : ℝ) ((141067 / 80 : ℚ) : ℝ) := by
  refine
    mid_row_17_valid.arc_of_points (by decide +kernel) hrh
      (ShortRow.arc_prefix (mid_17_prefix le_rfl)) point1360 point1361 149 738 0 (by decide)
      (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) ?sub_left
      ?sub_right
  all_goals
    rw [ShortRow.arcTotal, ShortRow.arcCredit, left1360, right1360]
    decide +kernel

private theorem left1361 :
    midRow17.midSum true 1210 151 = 203121962916224576837825833484372760002384182208 := by
  exact ShortRow.mid_forward left1360 (k := 1360) (by decide) (by decide +kernel)

private theorem right1361 :
    midRow17.midSum false 1362 737 = -38662159951815925281583314878039287331279398792 := by
  exact ShortRow.mid_backward (k := 1361) (i := 737) right1360 (by decide +kernel)

private theorem cell1361 (hrh : RiemannHypothesis) :
    MassSpan SignedMassAbove ((141067 / 80 : ℚ) : ℝ) ((3544093 / 2000 : ℚ) : ℝ) := by
  refine
    mid_row_17_valid.arc_of_points (by decide +kernel) hrh
      (ShortRow.arc_prefix (mid_17_prefix le_rfl)) point1361 point1362 150 737 0 (by decide)
      (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) ?sub_left
      ?sub_right
  all_goals
    rw [ShortRow.arcTotal, ShortRow.arcCredit, left1361, right1361]
    decide +kernel

private theorem left1362 :
    midRow17.midSum true 1210 152 = 204409368418681745639362883396862016756714060576 := by
  exact ShortRow.mid_forward left1361 (k := 1361) (by decide) (by decide +kernel)

private theorem right1362 :
    midRow17.midSum false 1363 736 = -38232972659141336023941644941483773533871365192 := by
  exact ShortRow.mid_backward (k := 1362) (i := 736) right1361 (by decide +kernel)

private theorem cell1362 (hrh : RiemannHypothesis) :
    MassSpan SignedMassAbove ((3544093 / 2000 : ℚ) : ℝ) ((17807989 / 10000 : ℚ) : ℝ) := by
  refine
    mid_row_17_valid.arc_of_points (by decide +kernel) hrh
      (ShortRow.arc_prefix (mid_17_prefix le_rfl)) point1362 point1363 151 736 0 (by decide)
      (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) ?sub_left
      ?sub_right
  all_goals
    rw [ShortRow.arcTotal, ShortRow.arcCredit, left1362, right1362]
    decide +kernel

private theorem left1363 :
    midRow17.midSum true 1210 153 = 205691897020378060002820307879262857650668682660 := by
  exact ShortRow.mid_forward left1362 (k := 1362) (by decide) (by decide +kernel)

private theorem right1363 :
    midRow17.midSum false 1364 735 = -37805411101326845020889919004998476986137713932 := by
  exact ShortRow.mid_backward (k := 1363) (i := 735) right1362 (by decide +kernel)

private theorem cell1363 (hrh : RiemannHypothesis) :
    MassSpan SignedMassAbove ((17807989 / 10000 : ℚ) : ℝ) ((1118497 / 625 : ℚ) : ℝ) := by
  refine
    mid_row_17_valid.arc_of_points (by decide +kernel) hrh
      (ShortRow.arc_prefix (mid_17_prefix le_rfl)) point1363 point1364 152 735 0 (by decide)
      (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) ?sub_left
      ?sub_right
  all_goals
    rw [ShortRow.arcTotal, ShortRow.arcCredit, left1363, right1363]
    decide +kernel

private theorem left1364 :
    midRow17.midSum true 1210 154 = 206969467480158910162439137020892584288864911764 := by
  exact ShortRow.mid_forward left1363 (k := 1363) (by decide) (by decide +kernel)

private theorem right1364 :
    midRow17.midSum false 1365 734 = -37379502358757322162784637284305030142332933640 := by
  exact ShortRow.mid_backward (k := 1364) (i := 734) right1363 (by decide +kernel)

private theorem cell1364 (hrh : RiemannHypothesis) :
    MassSpan SignedMassAbove ((1118497 / 625 : ℚ) : ℝ) ((8992177 / 5000 : ℚ) : ℝ) := by
  refine
    mid_row_17_valid.arc_of_points (by decide +kernel) hrh
      (ShortRow.arc_prefix (mid_17_prefix le_rfl)) point1364 point1365 153 734 0 (by decide)
      (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) ?sub_left
      ?sub_right
  all_goals
    rw [ShortRow.arcTotal, ShortRow.arcCredit, left1364, right1364]
    decide +kernel

/-- The two endpoint tests on each cell of row 17 give the continuous
comparison from 1711.9858 through 1798.4354. The exponential bounds
at the internal knots are shared by both adjacent cells. -/
theorem arc_1355_through_1365 (hrh : RiemannHypothesis) :
    MassSpan SignedMassAbove 1711.9858 1798.4354 := by
  have h := cell1355 hrh
  have h := h.join (cell1356 hrh)
  have h := h.join (cell1357 hrh)
  have h := h.join (cell1358 hrh)
  have h := h.join (cell1359 hrh)
  have h := h.join (cell1360 hrh)
  have h := h.join (cell1361 hrh)
  have h := h.join (cell1362 hrh)
  have h := h.join (cell1363 hrh)
  have h := h.join (cell1364 hrh)
  norm_num only at h ⊢
  exact h

end PseudoPrime.PrimeTestBounds.MillerRabin
