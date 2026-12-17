/-
Copyright (c) 2026 Mizar. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mizar
-/

module

public import PseudoPrime.PrimeTestBounds.MillerRabin.FixedShortMidStep
public import PseudoPrime.PrimeTestBounds.MillerRabin.FixedShortMidPrefix03
import all PseudoPrime.PrimeTestBounds.MillerRabin.FixedShortMidRow03

/-! # Moving comparisons on row 4 from knot 1227 through 1235 -/

@[expose] public section

namespace PseudoPrime.PrimeTestBounds.MillerRabin

private theorem point1227 : ArcPoint 1227 (4570417 / 5000) (23086954701 / 50000000) := by
  exact
    arc_point _ _ _ 7 (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel)

private theorem point1228 : ArcPoint 1228 (1837103 / 2000) (23202678543 / 50000000) := by
  exact
    arc_point _ _ _ 7 (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel)

private theorem point1229 : ArcPoint 1229 (4615209 / 5000) (46637964907 / 100000000) := by
  exact
    arc_point _ _ _ 7 (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel)

private theorem point1230 : ArcPoint 1230 (1855109 / 2000) (46871738679 / 100000000) := by
  exact
    arc_point _ _ _ 7 (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel)

private theorem point1231 : ArcPoint 1231 (9320897 / 10000) (47106684247 / 100000000) := by
  exact
    arc_point _ _ _ 7 (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel)

private theorem point1232 : ArcPoint 1232 (374659 / 400) (11835701871 / 25000000) := by
  exact
    arc_point _ _ _ 7 (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel)

private theorem point1233 : ArcPoint 1233 (9412281 / 10000) (23790057147 / 50000000) := by
  exact
    arc_point _ _ _ 7 (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel)

private theorem point1234 : ArcPoint 1234 (1891663 / 2000) (47818610609 / 100000000) := by
  exact
    arc_point _ _ _ 8 (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel)

private theorem point1235 : ArcPoint 1235 (4752289 / 5000) (48058302393 / 100000000) := by
  exact
    arc_point _ _ _ 8 (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel)

private theorem left1227 :
    midRow4.midSum true 1210 17 = 4552022127355190760136720185875532990106023844 := by
  decide +kernel

private theorem right1227 :
    midRow4.midSum false 1228 871 = -7804966140924912748706654117289956104876100204 := by
  decide +kernel

private theorem cell1227 (hrh : RiemannHypothesis) :
    MassSpan SignedMassAbove ((4570417 / 5000 : ℚ) : ℝ) ((1837103 / 2000 : ℚ) : ℝ) := by
  refine
    mid_row_4_valid.arc_of_points (by decide +kernel) hrh
      (ShortRow.arc_prefix (mid_4_prefix le_rfl)) point1227 point1228 16 871 0 (by decide)
      (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) ?sub_left
      ?sub_right
  all_goals
    rw [ShortRow.arcTotal, ShortRow.arcCredit, left1227, right1227]
    decide +kernel

private theorem left1228 :
    midRow4.midSum true 1210 18 = 4798245084550215882824231455305958811165473296 := by
  exact ShortRow.mid_forward left1227 (k := 1227) (by decide) (by decide +kernel)

private theorem right1228 :
    midRow4.midSum false 1229 870 = -7722873219892918834747121915780086253626239552 := by
  exact ShortRow.mid_backward (k := 1228) (i := 870) right1227 (by decide +kernel)

private theorem cell1228 (hrh : RiemannHypothesis) :
    MassSpan SignedMassAbove ((1837103 / 2000 : ℚ) : ℝ) ((4615209 / 5000 : ℚ) : ℝ) := by
  refine
    mid_row_4_valid.arc_of_points (by decide +kernel) hrh
      (ShortRow.arc_prefix (mid_4_prefix le_rfl)) point1228 point1229 17 870 0 (by decide)
      (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) ?sub_left
      ?sub_right
  all_goals
    rw [ShortRow.arcTotal, ShortRow.arcCredit, left1228, right1228]
    decide +kernel

private theorem left1229 :
    midRow4.midSum true 1210 19 = 5043661259404782478017402975667945467169557184 := by
  exact ShortRow.mid_forward left1228 (k := 1228) (by decide) (by decide +kernel)

private theorem right1229 :
    midRow4.midSum false 1230 869 = -7641046187914490655519331136809859667203170540 := by
  exact ShortRow.mid_backward (k := 1229) (i := 869) right1228 (by decide +kernel)

private theorem cell1229 (hrh : RiemannHypothesis) :
    MassSpan SignedMassAbove ((4615209 / 5000 : ℚ) : ℝ) ((1855109 / 2000 : ℚ) : ℝ) := by
  refine
    mid_row_4_valid.arc_of_points (by decide +kernel) hrh
      (ShortRow.arc_prefix (mid_4_prefix le_rfl)) point1229 point1230 18 869 0 (by decide)
      (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) ?sub_left
      ?sub_right
  all_goals
    rw [ShortRow.arcTotal, ShortRow.arcCredit, left1229, right1229]
    decide +kernel

private theorem left1230 :
    midRow4.midSum true 1210 20 = 5288242636329219346113224650284944409339503072 := by
  exact ShortRow.mid_forward left1229 (k := 1229) (by decide) (by decide +kernel)

private theorem right1230 :
    midRow4.midSum false 1231 868 = -7559497396085077370831399301151069472232576524 := by
  exact ShortRow.mid_backward (k := 1230) (i := 868) right1229 (by decide +kernel)

private theorem cell1230 (hrh : RiemannHypothesis) :
    MassSpan SignedMassAbove ((1855109 / 2000 : ℚ) : ℝ) ((9320897 / 10000 : ℚ) : ℝ) := by
  refine
    mid_row_4_valid.arc_of_points (by decide +kernel) hrh
      (ShortRow.arc_prefix (mid_4_prefix le_rfl)) point1230 point1231 19 868 0 (by decide)
      (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) ?sub_left
      ?sub_right
  all_goals
    rw [ShortRow.arcTotal, ShortRow.arcCredit, left1230, right1230]
    decide +kernel

private theorem left1231 :
    midRow4.midSum true 1210 21 = 5531988868840684508974879040950987250310629724 := by
  exact ShortRow.mid_forward left1230 (k := 1230) (by decide) (by decide +kernel)

private theorem right1231 :
    midRow4.midSum false 1232 867 = -7478230095580080720356782894954379765338201468 := by
  exact ShortRow.mid_backward (k := 1231) (i := 867) right1230 (by decide +kernel)

private theorem cell1231 (hrh : RiemannHypothesis) :
    MassSpan SignedMassAbove ((9320897 / 10000 : ℚ) : ℝ) ((374659 / 400 : ℚ) : ℝ) := by
  refine
    mid_row_4_valid.arc_of_points (by decide +kernel) hrh
      (ShortRow.arc_prefix (mid_4_prefix le_rfl)) point1231 point1232 20 867 0 (by decide)
      (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) ?sub_left
      ?sub_right
  all_goals
    rw [ShortRow.arcTotal, ShortRow.arcCredit, left1231, right1231]
    decide +kernel

private theorem left1232 :
    midRow4.midSum true 1210 22 = 5774876123322480620494365083086522050977776088 := by
  exact ShortRow.mid_forward left1231 (k := 1231) (by decide) (by decide +kernel)

private theorem right1232 :
    midRow4.midSum false 1233 866 = -7397249156891911054815728571431340759204814848 := by
  exact ShortRow.mid_backward (k := 1232) (i := 866) right1231 (by decide +kernel)

private theorem cell1232 (hrh : RiemannHypothesis) :
    MassSpan SignedMassAbove ((374659 / 400 : ℚ) : ℝ) ((9412281 / 10000 : ℚ) : ℝ) := by
  refine
    mid_row_4_valid.arc_of_points (by decide +kernel) hrh
      (ShortRow.arc_prefix (mid_4_prefix le_rfl)) point1232 point1233 21 866 0 (by decide)
      (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) ?sub_left
      ?sub_right
  all_goals
    rw [ShortRow.arcTotal, ShortRow.arcCredit, left1232, right1232]
    decide +kernel

private theorem left1233 :
    midRow4.midSum true 1210 23 = 6016889663033075150614834722036931460830551212 := by
  exact ShortRow.mid_forward left1232 (k := 1232) (by decide) (by decide +kernel)

private theorem right1233 :
    midRow4.midSum false 1234 865 = -7316559492267745881122062090756404385591747472 := by
  exact ShortRow.mid_backward (k := 1233) (i := 865) right1232 (by decide +kernel)

private theorem cell1233 (hrh : RiemannHypothesis) :
    MassSpan SignedMassAbove ((9412281 / 10000 : ℚ) : ℝ) ((1891663 / 2000 : ℚ) : ℝ) := by
  refine
    mid_row_4_valid.arc_of_points (by decide +kernel) hrh
      (ShortRow.arc_prefix (mid_4_prefix le_rfl)) point1233 point1234 22 865 0 (by decide)
      (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) ?sub_left
      ?sub_right
  all_goals
    rw [ShortRow.arcTotal, ShortRow.arcCredit, left1233, right1233]
    decide +kernel

private theorem left1234 :
    midRow4.midSum true 1210 24 = 6258014625077973306146963175466805747963775824 := by
  exact ShortRow.mid_forward left1233 (k := 1233) (by decide) (by decide +kernel)

private theorem right1234 :
    midRow4.midSum false 1235 864 = -7236166056005750127229429643571775388108581364 := by
  exact ShortRow.mid_backward (k := 1234) (i := 864) right1233 (by decide +kernel)

private theorem cell1234 (hrh : RiemannHypothesis) :
    MassSpan SignedMassAbove ((1891663 / 2000 : ℚ) : ℝ) ((4752289 / 5000 : ℚ) : ℝ) := by
  refine
    mid_row_4_valid.arc_of_points (by decide +kernel) hrh
      (ShortRow.arc_prefix (mid_4_prefix le_rfl)) point1234 point1235 23 864 0 (by decide)
      (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) ?sub_left
      ?sub_right
  all_goals
    rw [ShortRow.arcTotal, ShortRow.arcCredit, left1234, right1234]
    decide +kernel

/-- The two endpoint tests on each cell of row 4 give the continuous
comparison from 914.0834 through 950.4578. The exponential bounds
at the internal knots are shared by both adjacent cells. -/
theorem arc_1227_through_1235 (hrh : RiemannHypothesis) :
    MassSpan SignedMassAbove 914.0834 950.4578 := by
  have h := cell1227 hrh
  have h := h.join (cell1228 hrh)
  have h := h.join (cell1229 hrh)
  have h := h.join (cell1230 hrh)
  have h := h.join (cell1231 hrh)
  have h := h.join (cell1232 hrh)
  have h := h.join (cell1233 hrh)
  have h := h.join (cell1234 hrh)
  norm_num only at h ⊢
  exact h

end PseudoPrime.PrimeTestBounds.MillerRabin
