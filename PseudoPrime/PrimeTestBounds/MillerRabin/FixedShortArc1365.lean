/-
Copyright (c) 2026 Mizar. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mizar
-/

module

public import PseudoPrime.PrimeTestBounds.MillerRabin.FixedShortMidStep
public import PseudoPrime.PrimeTestBounds.MillerRabin.FixedShortMidPrefix12
import all PseudoPrime.PrimeTestBounds.MillerRabin.FixedShortMidRow12

/-! # Moving comparisons on row 18 from knot 1365 through 1375 -/

@[expose] public section

namespace PseudoPrime.PrimeTestBounds.MillerRabin

private theorem point1365 : ArcPoint 1365 (8992177 / 5000) (46028820203 / 50000000) := by
  exact
    arc_point _ _ _ 8 (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel)

private theorem point1366 : ArcPoint 1366 (9036599 / 5000) (2891221289 / 3125000) := by
  exact
    arc_point _ _ _ 8 (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel)

private theorem point1367 : ArcPoint 1367 (9081243 / 5000) (92982835073 / 100000000) := by
  exact
    arc_point _ _ _ 8 (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel)

private theorem point1368 : ArcPoint 1368 (912611 / 500) (93448913473 / 100000000) := by
  exact
    arc_point _ _ _ 8 (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel)

private theorem point1369 : ArcPoint 1369 (18342403 / 10000) (93917328101 / 100000000) := by
  exact
    arc_point _ _ _ 8 (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel)

private theorem point1370 : ArcPoint 1370 (18433037 / 10000) (23597022667 / 25000000) := by
  exact
    arc_point _ _ _ 8 (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel)

private theorem point1371 : ArcPoint 1371 (4631031 / 2500) (94861212941 / 100000000) := by
  exact
    arc_point _ _ _ 8 (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel)

private theorem point1372 : ArcPoint 1372 (9307833 / 5000) (381346827 / 400000) := by
  exact
    arc_point _ _ _ 8 (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel)

private theorem point1373 : ArcPoint 1373 (9353833 / 5000) (95814583981 / 100000000) := by
  exact
    arc_point _ _ _ 8 (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel)

private theorem point1374 : ArcPoint 1374 (9400063 / 5000) (48147428291 / 50000000) := by
  exact
    arc_point _ _ _ 8 (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel)

private theorem point1375 : ArcPoint 1375 (2361631 / 1250) (96777536559 / 100000000) := by
  exact
    arc_point _ _ _ 8 (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel)

private theorem left1365 :
    midRow18.midSum true 1210 155 = 217073266334905555790681294522867878428101564684 := by
  decide +kernel

private theorem right1365 :
    midRow18.midSum false 1366 733 = -43221337370202813336635505037105824441660481952 := by
  decide +kernel

private theorem cell1365 (hrh : RiemannHypothesis) :
    MassSpan SignedMassAbove ((8992177 / 5000 : ℚ) : ℝ) ((9036599 / 5000 : ℚ) : ℝ) := by
  refine
    mid_row_18_valid.arc_of_points (by decide +kernel) hrh
      (ShortRow.arc_prefix (mid_18_prefix le_rfl)) point1365 point1366 154 733 0 (by decide)
      (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) ?sub_left
      ?sub_right
  all_goals
    rw [ShortRow.arcTotal, ShortRow.arcCredit, left1365, right1365]
    decide +kernel

private theorem left1366 :
    midRow18.midSum true 1210 156 = 218455204622720341499049852629482869585214604532 := by
  exact ShortRow.mid_forward left1365 (k := 1365) (by decide) (by decide +kernel)

private theorem right1366 :
    midRow18.midSum false 1367 732 = -42760638712074337942592860676528286753814193420 := by
  exact ShortRow.mid_backward (k := 1366) (i := 732) right1365 (by decide +kernel)

private theorem cell1366 (hrh : RiemannHypothesis) :
    MassSpan SignedMassAbove ((9036599 / 5000 : ℚ) : ℝ) ((9081243 / 5000 : ℚ) : ℝ) := by
  refine
    mid_row_18_valid.arc_of_points (by decide +kernel) hrh
      (ShortRow.arc_prefix (mid_18_prefix le_rfl)) point1366 point1367 155 732 0 (by decide)
      (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) ?sub_left
      ?sub_right
  all_goals
    rw [ShortRow.arcTotal, ShortRow.arcCredit, left1366, right1366]
    decide +kernel

private theorem left1367 :
    midRow18.midSum true 1210 157 = 219832558377493383567866513248061909044167796412 := by
  exact ShortRow.mid_forward left1366 (k := 1366) (by decide) (by decide +kernel)

private theorem right1367 :
    midRow18.midSum false 1368 731 = -42301468332484223523064043716016800305813550892 := by
  exact ShortRow.mid_backward (k := 1367) (i := 731) right1366 (by decide +kernel)

private theorem cell1367 (hrh : RiemannHypothesis) :
    MassSpan SignedMassAbove ((9081243 / 5000 : ℚ) : ℝ) ((912611 / 500 : ℚ) : ℝ) := by
  refine
    mid_row_18_valid.arc_of_points (by decide +kernel) hrh
      (ShortRow.arc_prefix (mid_18_prefix le_rfl)) point1367 point1368 156 731 0 (by decide)
      (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) ?sub_left
      ?sub_right
  all_goals
    rw [ShortRow.arcTotal, ShortRow.arcCredit, left1367, right1367]
    decide +kernel

private theorem left1368 :
    midRow18.midSum true 1210 158 = 221205246913887660450568833869880077032117365732 := by
  exact ShortRow.mid_forward left1367 (k := 1367) (by decide) (by decide +kernel)

private theorem right1368 :
    midRow18.midSum false 1369 730 = -41843853126544810558988361012372597964037963936 := by
  exact ShortRow.mid_backward (k := 1368) (i := 730) right1367 (by decide +kernel)

private theorem cell1368 (hrh : RiemannHypothesis) :
    MassSpan SignedMassAbove ((912611 / 500 : ℚ) : ℝ) ((18342403 / 10000 : ℚ) : ℝ) := by
  refine
    mid_row_18_valid.arc_of_points (by decide +kernel) hrh
      (ShortRow.arc_prefix (mid_18_prefix le_rfl)) point1368 point1369 157 730 0 (by decide)
      (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) ?sub_left
      ?sub_right
  all_goals
    rw [ShortRow.arcTotal, ShortRow.arcCredit, left1368, right1368]
    decide +kernel

private theorem left1369 :
    midRow18.midSum true 1210 159 = 222573188852884150742368683835572564891711354632 := by
  exact ShortRow.mid_forward left1368 (k := 1368) (by decide) (by decide +kernel)

private theorem right1369 :
    midRow18.midSum false 1370 729 = -41387806683973388129914984368871620478720409008 := by
  exact ShortRow.mid_backward (k := 1369) (i := 729) right1368 (by decide +kernel)

private theorem cell1369 (hrh : RiemannHypothesis) :
    MassSpan SignedMassAbove ((18342403 / 10000 : ℚ) : ℝ) ((18433037 / 10000 : ℚ) : ℝ) := by
  refine
    mid_row_18_valid.arc_of_points (by decide +kernel) hrh
      (ShortRow.arc_prefix (mid_18_prefix le_rfl)) point1369 point1370 158 729 0 (by decide)
      (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) ?sub_left
      ?sub_right
  all_goals
    rw [ShortRow.arcTotal, ShortRow.arcCredit, left1369, right1369]
    decide +kernel

private theorem left1370 :
    midRow18.midSum true 1210 160 = 223936221857126088232265395947409233143067367100 := by
  exact ShortRow.mid_forward left1369 (k := 1369) (by decide) (by decide +kernel)

private theorem right1370 :
    midRow18.midSum false 1371 728 = -40933396383112144611223828510081919028753162932 := by
  exact ShortRow.mid_backward (k := 1370) (i := 728) right1369 (by decide +kernel)

private theorem cell1370 (hrh : RiemannHypothesis) :
    MassSpan SignedMassAbove ((18433037 / 10000 : ℚ) : ℝ) ((4631031 / 2500 : ℚ) : ℝ) := by
  refine
    mid_row_18_valid.arc_of_points (by decide +kernel) hrh
      (ShortRow.arc_prefix (mid_18_prefix le_rfl)) point1370 point1371 159 728 0 (by decide)
      (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) ?sub_left
      ?sub_right
  all_goals
    rw [ShortRow.arcTotal, ShortRow.arcCredit, left1370, right1370]
    decide +kernel

private theorem left1371 :
    midRow18.midSum true 1210 161 = 225294305004051739284380560631960671266682243880 := by
  exact ShortRow.mid_forward left1370 (k := 1370) (by decide) (by decide +kernel)

private theorem right1371 :
    midRow18.midSum false 1372 727 = -40480649672846658647898423827041911668344120744 := by
  exact ShortRow.mid_backward (k := 1371) (i := 727) right1370 (by decide +kernel)

private theorem cell1371 (hrh : RiemannHypothesis) :
    MassSpan SignedMassAbove ((4631031 / 2500 : ℚ) : ℝ) ((9307833 / 5000 : ℚ) : ℝ) := by
  refine
    mid_row_18_valid.arc_of_points (by decide +kernel) hrh
      (ShortRow.arc_prefix (mid_18_prefix le_rfl)) point1371 point1372 160 727 0 (by decide)
      (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) ?sub_left
      ?sub_right
  all_goals
    rw [ShortRow.arcTotal, ShortRow.arcCredit, left1371, right1371]
    decide +kernel

private theorem left1372 :
    midRow18.midSum true 1210 162 = 226647313402926870169527758428985537336223639616 := by
  exact ShortRow.mid_forward left1371 (k := 1371) (by decide) (by decide +kernel)

private theorem right1372 :
    midRow18.midSum false 1373 726 = -40029594646799290094138022993692891815829581488 := by
  exact ShortRow.mid_backward (k := 1372) (i := 726) right1371 (by decide +kernel)

private theorem cell1372 (hrh : RiemannHypothesis) :
    MassSpan SignedMassAbove ((9307833 / 5000 : ℚ) : ℝ) ((9353833 / 5000 : ℚ) : ℝ) := by
  refine
    mid_row_18_valid.arc_of_points (by decide +kernel) hrh
      (ShortRow.arc_prefix (mid_18_prefix le_rfl)) point1372 point1373 161 726 0 (by decide)
      (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) ?sub_left
      ?sub_right
  all_goals
    rw [ShortRow.arcTotal, ShortRow.arcCredit, left1372, right1372]
    decide +kernel

private theorem left1373 :
    midRow18.midSum true 1210 163 = 227995162053356323090954714287987546777275230488 := by
  exact ShortRow.mid_forward left1372 (k := 1372) (by decide) (by decide +kernel)

private theorem right1373 :
    midRow18.midSum false 1374 725 = -39580259638435091514029855004867585526178153772 := by
  exact ShortRow.mid_backward (k := 1373) (i := 725) right1372 (by decide +kernel)

private theorem cell1373 (hrh : RiemannHypothesis) :
    MassSpan SignedMassAbove ((9353833 / 5000 : ℚ) : ℝ) ((9400063 / 5000 : ℚ) : ℝ) := by
  refine
    mid_row_18_valid.arc_of_points (by decide +kernel) hrh
      (ShortRow.arc_prefix (mid_18_prefix le_rfl)) point1373 point1374 162 725 0 (by decide)
      (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) ?sub_left
      ?sub_right
  all_goals
    rw [ShortRow.arcTotal, ShortRow.arcCredit, left1373, right1373]
    decide +kernel

private theorem left1374 :
    midRow18.midSum true 1210 164 = 229337765230321158737784889558685737855444189976 := by
  exact ShortRow.mid_forward left1373 (k := 1373) (by decide) (by decide +kernel)

private theorem right1374 :
    midRow18.midSum false 1375 724 = -39132673222760375976328148081598357424518579776 := by
  exact ShortRow.mid_backward (k := 1374) (i := 724) right1373 (by decide +kernel)

private theorem cell1374 (hrh : RiemannHypothesis) :
    MassSpan SignedMassAbove ((9400063 / 5000 : ℚ) : ℝ) ((2361631 / 1250 : ℚ) : ℝ) := by
  refine
    mid_row_18_valid.arc_of_points (by decide +kernel) hrh
      (ShortRow.arc_prefix (mid_18_prefix le_rfl)) point1374 point1375 163 724 0 (by decide)
      (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) ?sub_left
      ?sub_right
  all_goals
    rw [ShortRow.arcTotal, ShortRow.arcCredit, left1374, right1374]
    decide +kernel

/-- The two endpoint tests on each cell of row 18 give the continuous
comparison from 1798.4354 through 1889.3048. The exponential bounds
at the internal knots are shared by both adjacent cells. -/
theorem arc_1365_through_1375 (hrh : RiemannHypothesis) :
    MassSpan SignedMassAbove 1798.4354 1889.3048 := by
  have h := cell1365 hrh
  have h := h.join (cell1366 hrh)
  have h := h.join (cell1367 hrh)
  have h := h.join (cell1368 hrh)
  have h := h.join (cell1369 hrh)
  have h := h.join (cell1370 hrh)
  have h := h.join (cell1371 hrh)
  have h := h.join (cell1372 hrh)
  have h := h.join (cell1373 hrh)
  have h := h.join (cell1374 hrh)
  norm_num only at h ⊢
  exact h

end PseudoPrime.PrimeTestBounds.MillerRabin
