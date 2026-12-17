/-
Copyright (c) 2026 Mizar. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mizar
-/

module

public import PseudoPrime.PrimeTestBounds.MillerRabin.FixedShortMidStep
public import PseudoPrime.PrimeTestBounds.MillerRabin.FixedShortMidPrefix06
import all PseudoPrime.PrimeTestBounds.MillerRabin.FixedShortMidRow06

/-! # Moving comparisons on row 11 from knot 1295 through 1305 -/

@[expose] public section

namespace PseudoPrime.PrimeTestBounds.MillerRabin

private theorem point1295 : ArcPoint 1295 (12747443 / 10000) (32435961381 / 50000000) := by
  exact
    arc_point _ _ _ 8 (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel)

private theorem point1296 : ArcPoint 1296 (6405061 / 5000) (16299273657 / 25000000) := by
  exact
    arc_point _ _ _ 8 (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel)

private theorem point1297 : ArcPoint 1297 (12873113 / 10000) (8190487053 / 12500000) := by
  exact
    arc_point _ _ _ 8 (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel)

private theorem point1298 : ArcPoint 1298 (12936419 / 10000) (32926168161 / 50000000) := by
  exact
    arc_point _ _ _ 8 (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel)

private theorem point1299 : ArcPoint 1299 (13000041 / 10000) (66182422531 / 100000000) := by
  exact
    arc_point _ _ _ 8 (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel)

private theorem point1300 : ArcPoint 1300 (13063981 / 10000) (13302832661 / 20000000) := by
  exact
    arc_point _ _ _ 8 (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel)

private theorem point1301 : ArcPoint 1301 (164103 / 125) (8355945867 / 12500000) := by
  exact
    arc_point _ _ _ 8 (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel)

private theorem point1302 : ArcPoint 1302 (659641 / 500) (419891511 / 625000) := by
  exact
    arc_point _ _ _ 8 (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel)

private theorem point1303 : ArcPoint 1303 (13257723 / 10000) (67519396153 / 100000000) := by
  exact
    arc_point _ _ _ 8 (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel)

private theorem point1304 : ArcPoint 1304 (13322949 / 10000) (33928919267 / 50000000) := by
  exact
    arc_point _ _ _ 8 (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel)

private theorem point1305 : ArcPoint 1305 (6694251 / 5000) (34098988683 / 50000000) := by
  exact
    arc_point _ _ _ 8 (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel)

private theorem left1295 :
    midRow11.midSum true 1210 85 = 31895824239374287612429828139607740136721638344 := by
  decide +kernel

private theorem right1295 :
    midRow11.midSum false 1296 803 = -11117035695134117337530974437031770918158065056 := by
  decide +kernel

private theorem cell1295 (hrh : RiemannHypothesis) :
    MassSpan SignedMassAbove ((12747443 / 10000 : ℚ) : ℝ) ((6405061 / 5000 : ℚ) : ℝ) := by
  refine
    mid_row_11_valid.arc_of_points (by decide +kernel) hrh
      (ShortRow.arc_prefix (mid_11_prefix le_rfl)) point1295 point1296 84 803 0 (by decide)
      (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) ?sub_left
      ?sub_right
  all_goals
    rw [ShortRow.arcTotal, ShortRow.arcCredit, left1295, right1295]
    decide +kernel

private theorem left1296 :
    midRow11.midSum true 1210 86 = 32246790004936176583584947869499319773850865844 := by
  exact ShortRow.mid_forward left1295 (k := 1295) (by decide) (by decide +kernel)

private theorem right1296 :
    midRow11.midSum false 1297 802 = -11000023399664792435611725614526751637564653768 := by
  exact ShortRow.mid_backward (k := 1296) (i := 802) right1295 (by decide +kernel)

private theorem cell1296 (hrh : RiemannHypothesis) :
    MassSpan SignedMassAbove ((6405061 / 5000 : ℚ) : ℝ) ((12873113 / 10000 : ℚ) : ℝ) := by
  refine
    mid_row_11_valid.arc_of_points (by decide +kernel) hrh
      (ShortRow.arc_prefix (mid_11_prefix le_rfl)) point1296 point1297 85 802 0 (by decide)
      (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) ?sub_left
      ?sub_right
  all_goals
    rw [ShortRow.arcTotal, ShortRow.arcCredit, left1296, right1296]
    decide +kernel

private theorem left1297 :
    midRow11.midSum true 1210 87 = 32596625016311188714148522785941179741522581704 := by
  exact ShortRow.mid_forward left1296 (k := 1296) (by decide) (by decide +kernel)

private theorem right1297 :
    midRow11.midSum false 1298 801 = -10883392915776983298919575749218605427549448264 := by
  exact ShortRow.mid_backward (k := 1297) (i := 801) right1296 (by decide +kernel)

private theorem cell1297 (hrh : RiemannHypothesis) :
    MassSpan SignedMassAbove ((12873113 / 10000 : ℚ) : ℝ) ((12936419 / 10000 : ℚ) : ℝ) := by
  refine
    mid_row_11_valid.arc_of_points (by decide +kernel) hrh
      (ShortRow.arc_prefix (mid_11_prefix le_rfl)) point1297 point1298 86 801 0 (by decide)
      (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) ?sub_left
      ?sub_right
  all_goals
    rw [ShortRow.arcTotal, ShortRow.arcCredit, left1297, right1297]
    decide +kernel

private theorem left1298 :
    midRow11.midSum true 1210 88 = 32945294399576578528890950479949671724085882548 := by
  exact ShortRow.mid_forward left1297 (k := 1297) (by decide) (by decide +kernel)

private theorem right1298 :
    midRow11.midSum false 1299 800 = -10767151010706575337519040127244399583472002472 := by
  exact ShortRow.mid_backward (k := 1298) (i := 800) right1297 (by decide +kernel)

private theorem cell1298 (hrh : RiemannHypothesis) :
    MassSpan SignedMassAbove ((12936419 / 10000 : ℚ) : ℝ) ((13000041 / 10000 : ℚ) : ℝ) := by
  refine
    mid_row_11_valid.arc_of_points (by decide +kernel) hrh
      (ShortRow.arc_prefix (mid_11_prefix le_rfl)) point1298 point1299 87 800 0 (by decide)
      (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) ?sub_left
      ?sub_right
  all_goals
    rw [ShortRow.arcTotal, ShortRow.arcCredit, left1298, right1298]
    decide +kernel

private theorem left1299 :
    midRow11.midSum true 1210 89 = 33292777678277329520880921278949170188380727784 := by
  exact ShortRow.mid_forward left1298 (k := 1298) (by decide) (by decide +kernel)

private theorem right1299 :
    midRow11.midSum false 1300 799 = -10651304509938574047520566790773925601718449536 := by
  exact ShortRow.mid_backward (k := 1299) (i := 799) right1298 (by decide +kernel)

private theorem cell1299 (hrh : RiemannHypothesis) :
    MassSpan SignedMassAbove ((13000041 / 10000 : ℚ) : ℝ) ((13063981 / 10000 : ℚ) : ℝ) := by
  refine
    mid_row_11_valid.arc_of_points (by decide +kernel) hrh
      (ShortRow.arc_prefix (mid_11_prefix le_rfl)) point1299 point1300 88 799 0 (by decide)
      (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) ?sub_left
      ?sub_right
  all_goals
    rw [ShortRow.arcTotal, ShortRow.arcCredit, left1299, right1299]
    decide +kernel

private theorem left1300 :
    midRow11.midSum true 1210 90 = 33639054199969301749345519957646906194714617352 := by
  exact ShortRow.mid_forward left1299 (k := 1299) (by decide) (by decide +kernel)

private theorem right1300 :
    midRow11.midSum false 1301 798 = -10535860297621026069638592489241917264582555380 := by
  exact ShortRow.mid_backward (k := 1300) (i := 798) right1299 (by decide +kernel)

private theorem cell1300 (hrh : RiemannHypothesis) :
    MassSpan SignedMassAbove ((13063981 / 10000 : ℚ) : ℝ) ((164103 / 125 : ℚ) : ℝ) := by
  refine
    mid_row_11_valid.arc_of_points (by decide +kernel) hrh
      (ShortRow.arc_prefix (mid_11_prefix le_rfl)) point1300 point1301 89 798 0 (by decide)
      (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) ?sub_left
      ?sub_right
  all_goals
    rw [ShortRow.arcTotal, ShortRow.arcCredit, left1300, right1300]
    decide +kernel

private theorem left1301 :
    midRow11.midSum true 1210 91 = 33984103134969414157606927790938659055432653308 := by
  exact ShortRow.mid_forward left1300 (k := 1300) (by decide) (by decide +kernel)

private theorem right1301 :
    midRow11.midSum false 1302 797 = -10420823359034639461514824482719171366820583268 := by
  exact ShortRow.mid_backward (k := 1301) (i := 797) right1300 (by decide +kernel)

private theorem cell1301 (hrh : RiemannHypothesis) :
    MassSpan SignedMassAbove ((164103 / 125 : ℚ) : ℝ) ((659641 / 500 : ℚ) : ℝ) := by
  refine
    mid_row_11_valid.arc_of_points (by decide +kernel) hrh
      (ShortRow.arc_prefix (mid_11_prefix le_rfl)) point1301 point1302 90 797 0 (by decide)
      (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) ?sub_left
      ?sub_right
  all_goals
    rw [ShortRow.arcTotal, ShortRow.arcCredit, left1301, right1301]
    decide +kernel

private theorem left1302 :
    midRow11.midSum true 1210 92 = 34327893502334438760669959012755905048190779888 := by
  exact ShortRow.mid_forward left1301 (k := 1301) (by decide) (by decide +kernel)

private theorem right1302 :
    midRow11.midSum false 1303 796 = -10306205939948535829007479584610108311582508304 := by
  exact ShortRow.mid_backward (k := 1302) (i := 796) right1301 (by decide +kernel)

private theorem cell1302 (hrh : RiemannHypothesis) :
    MassSpan SignedMassAbove ((659641 / 500 : ℚ) : ℝ) ((13257723 / 10000 : ℚ) : ℝ) := by
  refine
    mid_row_11_valid.arc_of_points (by decide +kernel) hrh
      (ShortRow.arc_prefix (mid_11_prefix le_rfl)) point1302 point1303 91 796 0 (by decide)
      (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) ?sub_left
      ?sub_right
  all_goals
    rw [ShortRow.arcTotal, ShortRow.arcCredit, left1302, right1302]
    decide +kernel

private theorem left1303 :
    midRow11.midSum true 1210 93 = 34670411826511967022176089423560505082724989252 := by
  exact ShortRow.mid_forward left1302 (k := 1302) (by decide) (by decide +kernel)

private theorem right1303 :
    midRow11.midSum false 1304 795 = -10192014529417340985464774656721797941317637344 := by
  exact ShortRow.mid_backward (k := 1303) (i := 795) right1302 (by decide +kernel)

private theorem cell1303 (hrh : RiemannHypothesis) :
    MassSpan SignedMassAbove ((13257723 / 10000 : ℚ) : ℝ) ((13322949 / 10000 : ℚ) : ℝ) := by
  refine
    mid_row_11_valid.arc_of_points (by decide +kernel) hrh
      (ShortRow.arc_prefix (mid_11_prefix le_rfl)) point1303 point1304 92 795 0 (by decide)
      (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) ?sub_left
      ?sub_right
  all_goals
    rw [ShortRow.arcTotal, ShortRow.arcCredit, left1303, right1303]
    decide +kernel

private theorem left1304 :
    midRow11.midSum true 1210 94 = 35011630783235094159824136865338153388516810428 := by
  exact ShortRow.mid_forward left1303 (k := 1303) (by decide) (by decide +kernel)

private theorem right1304 :
    midRow11.midSum false 1305 794 = -10078256277583037563710733366416525945773012608 := by
  exact ShortRow.mid_backward (k := 1304) (i := 794) right1303 (by decide +kernel)

private theorem cell1304 (hrh : RiemannHypothesis) :
    MassSpan SignedMassAbove ((13322949 / 10000 : ℚ) : ℝ) ((6694251 / 5000 : ℚ) : ℝ) := by
  refine
    mid_row_11_valid.arc_of_points (by decide +kernel) hrh
      (ShortRow.arc_prefix (mid_11_prefix le_rfl)) point1304 point1305 93 794 0 (by decide)
      (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) ?sub_left
      ?sub_right
  all_goals
    rw [ShortRow.arcTotal, ShortRow.arcCredit, left1304, right1304]
    decide +kernel

/-- The two endpoint tests on each cell of row 11 give the continuous
comparison from 1274.7443 through 1338.8502. The exponential bounds
at the internal knots are shared by both adjacent cells. -/
theorem arc_1295_through_1305 (hrh : RiemannHypothesis) :
    MassSpan SignedMassAbove 1274.7443 1338.8502 := by
  have h := cell1295 hrh
  have h := h.join (cell1296 hrh)
  have h := h.join (cell1297 hrh)
  have h := h.join (cell1298 hrh)
  have h := h.join (cell1299 hrh)
  have h := h.join (cell1300 hrh)
  have h := h.join (cell1301 hrh)
  have h := h.join (cell1302 hrh)
  have h := h.join (cell1303 hrh)
  have h := h.join (cell1304 hrh)
  norm_num only at h ⊢
  exact h

end PseudoPrime.PrimeTestBounds.MillerRabin
