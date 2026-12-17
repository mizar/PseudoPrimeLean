/-
Copyright (c) 2026 Mizar. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mizar
-/

module

public import PseudoPrime.PrimeTestBounds.MillerRabin.FixedShortMidStep
public import PseudoPrime.PrimeTestBounds.MillerRabin.FixedShortMidPrefix12
import all PseudoPrime.PrimeTestBounds.MillerRabin.FixedShortMidRow12

/-! # Moving comparisons on row 12 from knot 1305 through 1315 -/

@[expose] public section

namespace PseudoPrime.PrimeTestBounds.MillerRabin

private theorem point1305 : ArcPoint 1305 (6694251 / 5000) (34098988683 / 50000000) := by
  exact
    arc_point _ _ _ 8 (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel)

private theorem point1306 : ArcPoint 1306 (6727191 / 5000) (1370796423 / 2000000) := by
  exact
    arc_point _ _ _ 8 (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel)

private theorem point1307 : ArcPoint 1307 (1352059 / 1000) (68883378433 / 100000000) := by
  exact
    arc_point _ _ _ 8 (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel)

private theorem point1308 : ArcPoint 1308 (1358713 / 1000) (17307164451 / 25000000) := by
  exact
    arc_point _ _ _ 8 (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel)

private theorem point1309 : ArcPoint 1309 (6827001 / 5000) (13915133579 / 20000000) := by
  exact
    arc_point _ _ _ 8 (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel)

private theorem point1310 : ArcPoint 1310 (13721207 / 10000) (34962208691 / 50000000) := by
  exact
    arc_point _ _ _ 8 (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel)

private theorem point1311 : ArcPoint 1311 (13788749 / 10000) (70274914983 / 100000000) := by
  exact
    arc_point _ _ _ 8 (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel)

private theorem point1312 : ArcPoint 1312 (3464157 / 2500) (3531358473 / 5000000) := by
  exact
    arc_point _ _ _ 8 (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel)

private theorem point1313 : ArcPoint 1313 (6962423 / 5000) (3549059481 / 5000000) := by
  exact
    arc_point _ _ _ 8 (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel)

private theorem point1314 : ArcPoint 1314 (3498351 / 2500) (35668492157 / 50000000) := by
  exact
    arc_point _ _ _ 8 (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel)

private theorem point1315 : ArcPoint 1315 (2812461 / 2000) (17923640609 / 25000000) := by
  exact
    arc_point _ _ _ 8 (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel)

private theorem left1305 :
    midRow12.midSum true 1210 95 = 37328609755546277663474997672865275286394192604 := by
  decide +kernel

private theorem right1305 :
    midRow12.midSum false 1306 793 = -11653863557807421565387111215585957719935677080 := by
  decide +kernel

private theorem cell1305 (hrh : RiemannHypothesis) :
    MassSpan SignedMassAbove ((6694251 / 5000 : ℚ) : ℝ) ((6727191 / 5000 : ℚ) : ℝ) := by
  refine
    mid_row_12_valid.arc_of_points (by decide +kernel) hrh
      (ShortRow.arc_prefix (mid_12_prefix le_rfl)) point1305 point1306 94 793 0 (by decide)
      (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) ?sub_left
      ?sub_right
  all_goals
    rw [ShortRow.arcTotal, ShortRow.arcCredit, left1305, right1305]
    decide +kernel

private theorem left1306 :
    midRow12.midSum true 1210 96 = 37697549086704512865668258773257744406806051028 := by
  exact ShortRow.mid_forward left1305 (k := 1305) (by decide) (by decide +kernel)

private theorem right1306 :
    midRow12.midSum false 1307 792 = -11530864961639214280558452543146732727351870544 := by
  exact ShortRow.mid_backward (k := 1306) (i := 792) right1305 (by decide +kernel)

private theorem cell1306 (hrh : RiemannHypothesis) :
    MassSpan SignedMassAbove ((6727191 / 5000 : ℚ) : ℝ) ((1352059 / 1000 : ℚ) : ℝ) := by
  refine
    mid_row_12_valid.arc_of_points (by decide +kernel) hrh
      (ShortRow.arc_prefix (mid_12_prefix le_rfl)) point1306 point1307 95 792 0 (by decide)
      (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) ?sub_left
      ?sub_right
  all_goals
    rw [ShortRow.arcTotal, ShortRow.arcCredit, left1306, right1306]
    decide +kernel

private theorem left1307 :
    midRow12.midSum true 1210 97 = 38065290507593663287479751341528049318531946032 := by
  exact ShortRow.mid_forward left1306 (k := 1306) (by decide) (by decide +kernel)

private theorem right1307 :
    midRow12.midSum false 1308 791 = -11408261787147182953919050885059677700717645672 := by
  exact ShortRow.mid_backward (k := 1307) (i := 791) right1306 (by decide +kernel)

private theorem cell1307 (hrh : RiemannHypothesis) :
    MassSpan SignedMassAbove ((1352059 / 1000 : ℚ) : ℝ) ((1358713 / 1000 : ℚ) : ℝ) := by
  refine
    mid_row_12_valid.arc_of_points (by decide +kernel) hrh
      (ShortRow.arc_prefix (mid_12_prefix le_rfl)) point1307 point1308 96 791 0 (by decide)
      (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) ?sub_left
      ?sub_right
  all_goals
    rw [ShortRow.arcTotal, ShortRow.arcCredit, left1307, right1307]
    decide +kernel

private theorem left1308 :
    midRow12.midSum true 1210 98 = 38431792536759349223171657357135616919327268136 := by
  exact ShortRow.mid_forward left1307 (k := 1307) (by decide) (by decide +kernel)

private theorem right1308 :
    midRow12.midSum false 1309 790 = -11286071700913250810718387100285356196213049064 := by
  exact ShortRow.mid_backward (k := 1308) (i := 790) right1307 (by decide +kernel)

private theorem cell1308 (hrh : RiemannHypothesis) :
    MassSpan SignedMassAbove ((1358713 / 1000 : ℚ) : ℝ) ((6827001 / 5000 : ℚ) : ℝ) := by
  refine
    mid_row_12_valid.arc_of_points (by decide +kernel) hrh
      (ShortRow.arc_prefix (mid_12_prefix le_rfl)) point1308 point1309 97 790 0 (by decide)
      (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) ?sub_left
      ?sub_right
  all_goals
    rw [ShortRow.arcTotal, ShortRow.arcCredit, left1308, right1308]
    decide +kernel

private theorem left1309 :
    midRow12.midSum true 1210 99 = 38797048893621475533966326147135337872470756640 := by
  exact ShortRow.mid_forward left1308 (k := 1308) (by decide) (by decide +kernel)

private theorem right1309 :
    midRow12.midSum false 1310 789 = -11164300792801917609939047225826812833954195364 := by
  exact ShortRow.mid_backward (k := 1309) (i := 789) right1308 (by decide +kernel)

private theorem cell1309 (hrh : RiemannHypothesis) :
    MassSpan SignedMassAbove ((6827001 / 5000 : ℚ) : ℝ) ((13721207 / 10000 : ℚ) : ℝ) := by
  refine
    mid_row_12_valid.arc_of_points (by decide +kernel) hrh
      (ShortRow.arc_prefix (mid_12_prefix le_rfl)) point1309 point1310 98 789 0 (by decide)
      (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) ?sub_left
      ?sub_right
  all_goals
    rw [ShortRow.arcTotal, ShortRow.arcCredit, left1309, right1309]
    decide +kernel

private theorem left1310 :
    midRow12.midSum true 1210 100 = 39161026009029679294315003459742861189464451652 := by
  exact ShortRow.mid_forward left1309 (k := 1309) (by decide) (by decide +kernel)

private theorem right1310 :
    midRow12.midSum false 1311 788 = -11042956334743783281503832388362839970000465404 := by
  exact ShortRow.mid_backward (k := 1310) (i := 788) right1309 (by decide +kernel)

private theorem cell1310 (hrh : RiemannHypothesis) :
    MassSpan SignedMassAbove ((13721207 / 10000 : ℚ) : ℝ) ((13788749 / 10000 : ℚ) : ℝ) := by
  refine
    mid_row_12_valid.arc_of_points (by decide +kernel) hrh
      (ShortRow.arc_prefix (mid_12_prefix le_rfl)) point1310 point1311 99 788 0 (by decide)
      (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) ?sub_left
      ?sub_right
  all_goals
    rw [ShortRow.arcTotal, ShortRow.arcCredit, left1310, right1310]
    decide +kernel

private theorem left1311 :
    midRow12.midSum true 1210 101 = 39523701880082580253548430835929299946168648508 := by
  exact ShortRow.mid_forward left1310 (k := 1310) (by decide) (by decide +kernel)

private theorem right1311 :
    midRow12.midSum false 1312 787 = -10922045661039307902096784382695289034646700208 := by
  exact ShortRow.mid_backward (k := 1311) (i := 787) right1310 (by decide +kernel)

private theorem cell1311 (hrh : RiemannHypothesis) :
    MassSpan SignedMassAbove ((13788749 / 10000 : ℚ) : ℝ) ((3464157 / 2500 : ℚ) : ℝ) := by
  refine
    mid_row_12_valid.arc_of_points (by decide +kernel) hrh
      (ShortRow.arc_prefix (mid_12_prefix le_rfl)) point1311 point1312 100 787 0 (by decide)
      (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) ?sub_left
      ?sub_right
  all_goals
    rw [ShortRow.arcTotal, ShortRow.arcCredit, left1311, right1311]
    decide +kernel

private theorem left1312 :
    midRow12.midSum true 1210 102 = 39885054315441570885782120220979827636776818192 := by
  exact ShortRow.mid_forward left1311 (k := 1311) (by decide) (by decide +kernel)

private theorem right1312 :
    midRow12.midSum false 1313 786 = -10801576168801360640130600354207285532672842200 := by
  exact ShortRow.mid_backward (k := 1312) (i := 786) right1311 (by decide +kernel)

private theorem cell1312 (hrh : RiemannHypothesis) :
    MassSpan SignedMassAbove ((3464157 / 2500 : ℚ) : ℝ) ((6962423 / 5000 : ℚ) : ℝ) := by
  refine
    mid_row_12_valid.arc_of_points (by decide +kernel) hrh
      (ShortRow.arc_prefix (mid_12_prefix le_rfl)) point1312 point1313 101 786 0 (by decide)
      (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) ?sub_left
      ?sub_right
  all_goals
    rw [ShortRow.arcTotal, ShortRow.arcCredit, left1312, right1312]
    decide +kernel

private theorem left1313 :
    midRow12.midSum true 1210 103 = 40245060933994553291865327676709299009529253120 := by
  exact ShortRow.mid_forward left1312 (k := 1312) (by decide) (by decide +kernel)

private theorem right1313 :
    midRow12.midSum false 1314 785 = -10681554325858473809535573469526930369133038028 := by
  exact ShortRow.mid_backward (k := 1313) (i := 785) right1312 (by decide +kernel)

private theorem cell1313 (hrh : RiemannHypothesis) :
    MassSpan SignedMassAbove ((6962423 / 5000 : ℚ) : ℝ) ((3498351 / 2500 : ℚ) : ℝ) := by
  refine
    mid_row_12_valid.arc_of_points (by decide +kernel) hrh
      (ShortRow.arc_prefix (mid_12_prefix le_rfl)) point1313 point1314 102 785 0 (by decide)
      (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) ?sub_left
      ?sub_right
  all_goals
    rw [ShortRow.arcTotal, ShortRow.arcCredit, left1313, right1313]
    decide +kernel

private theorem left1314 :
    midRow12.midSum true 1210 104 = 40603693981370761772931226944568051904546475392 := by
  exact ShortRow.mid_forward left1313 (k := 1313) (by decide) (by decide +kernel)

private theorem right1314 :
    midRow12.midSum false 1315 784 = -10561990356358892775354391014390512358658104984 := by
  exact ShortRow.mid_backward (k := 1314) (i := 784) right1313 (by decide +kernel)

private theorem cell1314 (hrh : RiemannHypothesis) :
    MassSpan SignedMassAbove ((3498351 / 2500 : ℚ) : ℝ) ((2812461 / 2000 : ℚ) : ℝ) := by
  refine
    mid_row_12_valid.arc_of_points (by decide +kernel) hrh
      (ShortRow.arc_prefix (mid_12_prefix le_rfl)) point1314 point1315 103 784 0 (by decide)
      (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) ?sub_left
      ?sub_right
  all_goals
    rw [ShortRow.arcTotal, ShortRow.arcCredit, left1314, right1314]
    decide +kernel

/-- The two endpoint tests on each cell of row 12 give the continuous
comparison from 1338.8502 through 1406.2305. The exponential bounds
at the internal knots are shared by both adjacent cells. -/
theorem arc_1305_through_1315 (hrh : RiemannHypothesis) :
    MassSpan SignedMassAbove 1338.8502 1406.2305 := by
  have h := cell1305 hrh
  have h := h.join (cell1306 hrh)
  have h := h.join (cell1307 hrh)
  have h := h.join (cell1308 hrh)
  have h := h.join (cell1309 hrh)
  have h := h.join (cell1310 hrh)
  have h := h.join (cell1311 hrh)
  have h := h.join (cell1312 hrh)
  have h := h.join (cell1313 hrh)
  have h := h.join (cell1314 hrh)
  norm_num only at h ⊢
  exact h

end PseudoPrime.PrimeTestBounds.MillerRabin
