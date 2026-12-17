/-
Copyright (c) 2026 Mizar. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mizar
-/

module

public import PseudoPrime.PrimeTestBounds.MillerRabin.FixedShortMidStep
public import PseudoPrime.PrimeTestBounds.MillerRabin.FixedShortMidPrefix70
import all PseudoPrime.PrimeTestBounds.MillerRabin.FixedShortMidRow70

/-! # Moving comparisons on row 77 from knot 1223 through 1227 -/

@[expose] public section

namespace PseudoPrime.PrimeTestBounds.MillerRabin

private theorem point1223 : ArcPoint 1223 (8964319 / 10000) (22629802369 / 50000000) := by
  exact
    arc_point _ _ _ 7 (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel)

private theorem point1224 : ArcPoint 1224 (9008119 / 10000) (909729389 / 2000000) := by
  exact
    arc_point _ _ _ 7 (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel)

private theorem point1225 : ArcPoint 1225 (4526069 / 5000) (45714471327 / 100000000) := by
  exact
    arc_point _ _ _ 7 (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel)

private theorem point1226 : ArcPoint 1226 (1137047 / 1250) (11485904017 / 25000000) := by
  exact
    arc_point _ _ _ 7 (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel)

private theorem point1227 : ArcPoint 1227 (4570417 / 5000) (23086954701 / 50000000) := by
  exact
    arc_point _ _ _ 7 (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel)

private theorem left1223 :
    midRow77.midSum true 1210 13 = 951942984067761312345215770211357724469183580472 := by
  decide +kernel

private theorem right1223 :
    midRow77.midSum false 1224 875 = -2100277315644473087808546215263393306583057837904 := by
  decide +kernel

private theorem cell1223 (hrh : RiemannHypothesis) :
    MassSpan SignedMassAbove ((8964319 / 10000 : ℚ) : ℝ) ((9008119 / 10000 : ℚ) : ℝ) := by
  refine
    mid_row_77_valid.arc_of_points (by decide +kernel) hrh
      (ShortRow.arc_prefix (mid_77_prefix le_rfl)) point1223 point1224 12 875 0 (by decide)
      (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) ?sub_left
      ?sub_right
  all_goals
    rw [ShortRow.arcTotal, ShortRow.arcCredit, left1223, right1223]
    decide +kernel

private theorem left1224 :
    midRow77.midSum true 1210 14 = 1018443194259790998563625380443353768147313652856 := by
  exact ShortRow.mid_forward left1223 (k := 1223) (by decide) (by decide +kernel)

private theorem right1224 :
    midRow77.midSum false 1225 874 = -2078105418932995010933701317512447791190369983860 := by
  exact ShortRow.mid_backward (k := 1224) (i := 874) right1223 (by decide +kernel)

private theorem cell1224 (hrh : RiemannHypothesis) :
    MassSpan SignedMassAbove ((9008119 / 10000 : ℚ) : ℝ) ((4526069 / 5000 : ℚ) : ℝ) := by
  refine
    mid_row_77_valid.arc_of_points (by decide +kernel) hrh
      (ShortRow.arc_prefix (mid_77_prefix le_rfl)) point1224 point1225 13 874 0 (by decide)
      (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) ?sub_left
      ?sub_right
  all_goals
    rw [ShortRow.arcTotal, ShortRow.arcCredit, left1224, right1224]
    decide +kernel

private theorem left1225 :
    midRow77.midSum true 1210 15 = 1084720683197190733411449045849270683665678927160 := by
  exact ShortRow.mid_forward left1224 (k := 1224) (by decide) (by decide +kernel)

private theorem right1225 :
    midRow77.midSum false 1226 873 = -2056007772549519156164787272060675401200200515060 := by
  exact ShortRow.mid_backward (k := 1225) (i := 873) right1224 (by decide +kernel)

private theorem cell1225 (hrh : RiemannHypothesis) :
    MassSpan SignedMassAbove ((4526069 / 5000 : ℚ) : ℝ) ((1137047 / 1250 : ℚ) : ℝ) := by
  refine
    mid_row_77_valid.arc_of_points (by decide +kernel) hrh
      (ShortRow.arc_prefix (mid_77_prefix le_rfl)) point1225 point1226 14 873 0 (by decide)
      (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) ?sub_left
      ?sub_right
  all_goals
    rw [ShortRow.arcTotal, ShortRow.arcCredit, left1225, right1225]
    decide +kernel

private theorem left1226 :
    midRow77.midSum true 1210 16 = 1150771546904524608742312492376570902665428888880 := by
  exact ShortRow.mid_forward left1225 (k := 1225) (by decide) (by decide +kernel)

private theorem right1226 :
    midRow77.midSum false 1227 872 = -2033985677819190825399096714785244713146791537968 := by
  exact ShortRow.mid_backward (k := 1226) (i := 872) right1225 (by decide +kernel)

private theorem cell1226 (hrh : RiemannHypothesis) :
    MassSpan SignedMassAbove ((1137047 / 1250 : ℚ) : ℝ) ((4570417 / 5000 : ℚ) : ℝ) := by
  refine
    mid_row_77_valid.arc_of_points (by decide +kernel) hrh
      (ShortRow.arc_prefix (mid_77_prefix le_rfl)) point1226 point1227 15 872 0 (by decide)
      (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) ?sub_left
      ?sub_right
  all_goals
    rw [ShortRow.arcTotal, ShortRow.arcCredit, left1226, right1226]
    decide +kernel

/-- The two endpoint tests on each cell of row 77 give the continuous
comparison from 896.4319 through 914.0834. The exponential bounds
at the internal knots are shared by both adjacent cells. -/
theorem arc_1223_through_1227 (hrh : RiemannHypothesis) :
    MassSpan SignedMassAbove 896.4319 914.0834 := by
  have h := cell1223 hrh
  have h := h.join (cell1224 hrh)
  have h := h.join (cell1225 hrh)
  have h := h.join (cell1226 hrh)
  norm_num only at h ⊢
  exact h

end PseudoPrime.PrimeTestBounds.MillerRabin
