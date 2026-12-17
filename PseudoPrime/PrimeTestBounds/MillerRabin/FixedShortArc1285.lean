/-
Copyright (c) 2026 Mizar. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mizar
-/

module

public import PseudoPrime.PrimeTestBounds.MillerRabin.FixedShortMidStep
public import PseudoPrime.PrimeTestBounds.MillerRabin.FixedShortMidPrefix06
import all PseudoPrime.PrimeTestBounds.MillerRabin.FixedShortMidRow06

/-! # Moving comparisons on row 10 from knot 1285 through 1295 -/

@[expose] public section

namespace PseudoPrime.PrimeTestBounds.MillerRabin

private theorem point1285 : ArcPoint 1285 (6068767 / 5000) (12341616351 / 20000000) := by
  exact
    arc_point _ _ _ 8 (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel)

private theorem point1286 : ArcPoint 1286 (12197167 / 10000) (31008697401 / 50000000) := by
  exact
    arc_point _ _ _ 8 (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel)

private theorem point1287 : ArcPoint 1287 (6128549 / 5000) (62328258287 / 100000000) := by
  exact
    arc_point _ _ _ 8 (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel)

private theorem point1288 : ArcPoint 1288 (769833 / 625) (31320339991 / 50000000) := by
  exact
    arc_point _ _ _ 8 (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel)

private theorem point1289 : ArcPoint 1289 (12377859 / 10000) (62954667697 / 100000000) := by
  exact
    arc_point _ _ _ 8 (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel)

private theorem point1290 : ArcPoint 1290 (3109673 / 2500) (31635114641 / 50000000) := by
  exact
    arc_point _ _ _ 8 (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel)

private theorem point1291 : ArcPoint 1291 (12499829 / 10000) (31793686313 / 50000000) := by
  exact
    arc_point _ _ _ 8 (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel)

private theorem point1292 : ArcPoint 1292 (12561271 / 10000) (63906105657 / 100000000) := by
  exact
    arc_point _ _ _ 8 (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel)

private theorem point1293 : ArcPoint 1293 (12623019 / 10000) (12845287269 / 20000000) := by
  exact
    arc_point _ _ _ 8 (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel)

private theorem point1294 : ArcPoint 1294 (3171269 / 2500) (64548372697 / 100000000) := by
  exact
    arc_point _ _ _ 8 (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel)

private theorem point1295 : ArcPoint 1295 (12747443 / 10000) (32435961381 / 50000000) := by
  exact
    arc_point _ _ _ 8 (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel)

private theorem left1285 :
    midRow10.midSum true 1210 75 = 26850704314494527798749393309804488257038679972 := by
  decide +kernel

private theorem right1285 :
    midRow10.midSum false 1286 813 = -10612549490298311786214554724692291465745720608 := by
  decide +kernel

private theorem cell1285 (hrh : RiemannHypothesis) :
    MassSpan SignedMassAbove ((6068767 / 5000 : ℚ) : ℝ) ((12197167 / 10000 : ℚ) : ℝ) := by
  refine
    mid_row_10_valid.arc_of_points (by decide +kernel) hrh
      (ShortRow.arc_prefix (mid_10_prefix le_rfl)) point1285 point1286 74 813 0 (by decide)
      (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) ?sub_left
      ?sub_right
  all_goals
    rw [ShortRow.arcTotal, ShortRow.arcCredit, left1285, right1285]
    decide +kernel

private theorem left1286 :
    midRow10.midSum true 1210 76 = 27184739373147864962935461984635949857752748288 := by
  exact ShortRow.mid_forward left1285 (k := 1285) (by decide) (by decide +kernel)

private theorem right1286 :
    midRow10.midSum false 1287 812 = -10501185672849740799483575117138332522839643508 := by
  exact ShortRow.mid_backward (k := 1286) (i := 812) right1285 (by decide +kernel)

private theorem cell1286 (hrh : RiemannHypothesis) :
    MassSpan SignedMassAbove ((12197167 / 10000 : ℚ) : ℝ) ((6128549 / 5000 : ℚ) : ℝ) := by
  refine
    mid_row_10_valid.arc_of_points (by decide +kernel) hrh
      (ShortRow.arc_prefix (mid_10_prefix le_rfl)) point1286 point1287 75 812 0 (by decide)
      (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) ?sub_left
      ?sub_right
  all_goals
    rw [ShortRow.arcTotal, ShortRow.arcCredit, left1286, right1286]
    decide +kernel

private theorem left1287 :
    midRow10.midSum true 1210 77 = 27517696137852486205116124131659954503304321532 := by
  exact ShortRow.mid_forward left1286 (k := 1286) (by decide) (by decide +kernel)

private theorem right1287 :
    midRow10.midSum false 1288 811 = -10390181322696956608146074495816535549786211156 := by
  exact ShortRow.mid_backward (k := 1287) (i := 811) right1286 (by decide +kernel)

private theorem cell1287 (hrh : RiemannHypothesis) :
    MassSpan SignedMassAbove ((6128549 / 5000 : ℚ) : ℝ) ((769833 / 625 : ℚ) : ℝ) := by
  refine
    mid_row_10_valid.arc_of_points (by decide +kernel) hrh
      (ShortRow.arc_prefix (mid_10_prefix le_rfl)) point1287 point1288 76 811 0 (by decide)
      (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) ?sub_left
      ?sub_right
  all_goals
    rw [ShortRow.arcTotal, ShortRow.arcCredit, left1287, right1287]
    decide +kernel

private theorem left1288 :
    midRow10.midSum true 1210 78 = 27849555404664177296430193229065970630016207108 := by
  exact ShortRow.mid_forward left1287 (k := 1287) (by decide) (by decide +kernel)

private theorem right1288 :
    midRow10.midSum false 1289 810 = -10279542841154697282885342293649609318585798048 := by
  exact ShortRow.mid_backward (k := 1288) (i := 810) right1287 (by decide +kernel)

private theorem cell1288 (hrh : RiemannHypothesis) :
    MassSpan SignedMassAbove ((769833 / 625 : ℚ) : ℝ) ((12377859 / 10000 : ℚ) : ℝ) := by
  refine
    mid_row_10_valid.arc_of_points (by decide +kernel) hrh
      (ShortRow.arc_prefix (mid_10_prefix le_rfl)) point1288 point1289 77 810 0 (by decide)
      (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) ?sub_left
      ?sub_right
  all_goals
    rw [ShortRow.arcTotal, ShortRow.arcCredit, left1288, right1288]
    decide +kernel

private theorem left1289 :
    midRow10.midSum true 1210 79 = 28180297804212265605871200120262170443404773276 := by
  exact ShortRow.mid_forward left1288 (k := 1288) (by decide) (by decide +kernel)

private theorem right1289 :
    midRow10.midSum false 1290 809 = -10169273743444096220946438722899192469079261696 := by
  exact ShortRow.mid_backward (k := 1289) (i := 809) right1288 (by decide +kernel)

private theorem cell1289 (hrh : RiemannHypothesis) :
    MassSpan SignedMassAbove ((12377859 / 10000 : ℚ) : ℝ) ((3109673 / 2500 : ℚ) : ℝ) := by
  refine
    mid_row_10_valid.arc_of_points (by decide +kernel) hrh
      (ShortRow.arc_prefix (mid_10_prefix le_rfl)) point1289 point1290 78 809 0 (by decide)
      (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) ?sub_left
      ?sub_right
  all_goals
    rw [ShortRow.arcTotal, ShortRow.arcCredit, left1289, right1289]
    decide +kernel

private theorem left1290 :
    midRow10.midSum true 1210 80 = 28509889172840572047197601352777444711186266324 := by
  exact ShortRow.mid_forward left1289 (k := 1289) (by decide) (by decide +kernel)

private theorem right1290 :
    midRow10.midSum false 1291 808 = -10059388299861588380838425626628816839642862764 := by
  exact ShortRow.mid_backward (k := 1290) (i := 808) right1289 (by decide +kernel)

private theorem cell1290 (hrh : RiemannHypothesis) :
    MassSpan SignedMassAbove ((3109673 / 2500 : ℚ) : ℝ) ((12499829 / 10000 : ℚ) : ℝ) := by
  refine
    mid_row_10_valid.arc_of_points (by decide +kernel) hrh
      (ShortRow.arc_prefix (mid_10_prefix le_rfl)) point1290 point1291 79 808 0 (by decide)
      (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) ?sub_left
      ?sub_right
  all_goals
    rw [ShortRow.arcTotal, ShortRow.arcCredit, left1290, right1290]
    decide +kernel

private theorem left1291 :
    midRow10.midSum true 1210 81 = 28838321750538810987298036537884392702777263212 := by
  exact ShortRow.mid_forward left1290 (k := 1290) (by decide) (by decide +kernel)

private theorem right1291 :
    midRow10.midSum false 1292 807 = -9949892097284803766802788543635020026032740876 := by
  exact ShortRow.mid_backward (k := 1291) (i := 807) right1290 (by decide +kernel)

private theorem cell1291 (hrh : RiemannHypothesis) :
    MassSpan SignedMassAbove ((12499829 / 10000 : ℚ) : ℝ) ((12561271 / 10000 : ℚ) : ℝ) := by
  refine
    mid_row_10_valid.arc_of_points (by decide +kernel) hrh
      (ShortRow.arc_prefix (mid_10_prefix le_rfl)) point1291 point1292 80 807 0 (by decide)
      (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) ?sub_left
      ?sub_right
  all_goals
    rw [ShortRow.arcTotal, ShortRow.arcCredit, left1291, right1291]
    decide +kernel

private theorem left1292 :
    midRow10.midSum true 1210 82 = 29165566725640496172137874714066047699298705864 := by
  exact ShortRow.mid_forward left1291 (k := 1291) (by decide) (by decide +kernel)

private theorem right1292 :
    midRow10.midSum false 1293 806 = -9840791798366813650401313088512090736597889252 := by
  exact ShortRow.mid_backward (k := 1292) (i := 806) right1291 (by decide +kernel)

private theorem cell1292 (hrh : RiemannHypothesis) :
    MassSpan SignedMassAbove ((12561271 / 10000 : ℚ) : ℝ) ((12623019 / 10000 : ℚ) : ℝ) := by
  refine
    mid_row_10_valid.arc_of_points (by decide +kernel) hrh
      (ShortRow.arc_prefix (mid_10_prefix le_rfl)) point1292 point1293 81 806 0 (by decide)
      (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) ?sub_left
      ?sub_right
  all_goals
    rw [ShortRow.arcTotal, ShortRow.arcCredit, left1292, right1292]
    decide +kernel

private theorem left1293 :
    midRow10.midSum true 1210 83 = 29491603939144395139233850690375710720943834924 := by
  exact ShortRow.mid_forward left1292 (k := 1292) (by decide) (by decide +kernel)

private theorem right1293 :
    midRow10.midSum false 1294 805 = -9732094122774695513481356079133869201645246068 := by
  exact ShortRow.mid_backward (k := 1293) (i := 805) right1292 (by decide +kernel)

private theorem cell1293 (hrh : RiemannHypothesis) :
    MassSpan SignedMassAbove ((12623019 / 10000 : ℚ) : ℝ) ((3171269 / 2500 : ℚ) : ℝ) := by
  refine
    mid_row_10_valid.arc_of_points (by decide +kernel) hrh
      (ShortRow.arc_prefix (mid_10_prefix le_rfl)) point1293 point1294 82 805 0 (by decide)
      (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) ?sub_left
      ?sub_right
  all_goals
    rw [ShortRow.arcTotal, ShortRow.arcCredit, left1293, right1293]
    decide +kernel

private theorem left1294 :
    midRow10.midSum true 1210 84 = 29816413059794757943755011959116828931204845956 := by
  exact ShortRow.mid_forward left1293 (k := 1293) (by decide) (by decide +kernel)

private theorem right1294 :
    midRow10.midSum false 1295 804 = -9623805847593699331998810895870223608147638492 := by
  exact ShortRow.mid_backward (k := 1294) (i := 804) right1293 (by decide +kernel)

private theorem cell1294 (hrh : RiemannHypothesis) :
    MassSpan SignedMassAbove ((3171269 / 2500 : ℚ) : ℝ) ((12747443 / 10000 : ℚ) : ℝ) := by
  refine
    mid_row_10_valid.arc_of_points (by decide +kernel) hrh
      (ShortRow.arc_prefix (mid_10_prefix le_rfl)) point1294 point1295 83 804 0 (by decide)
      (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) ?sub_left
      ?sub_right
  all_goals
    rw [ShortRow.arcTotal, ShortRow.arcCredit, left1294, right1294]
    decide +kernel

/-- The two endpoint tests on each cell of row 10 give the continuous
comparison from 1213.7534 through 1274.7443. The exponential bounds
at the internal knots are shared by both adjacent cells. -/
theorem arc_1285_through_1295 (hrh : RiemannHypothesis) :
    MassSpan SignedMassAbove 1213.7534 1274.7443 := by
  have h := cell1285 hrh
  have h := h.join (cell1286 hrh)
  have h := h.join (cell1287 hrh)
  have h := h.join (cell1288 hrh)
  have h := h.join (cell1289 hrh)
  have h := h.join (cell1290 hrh)
  have h := h.join (cell1291 hrh)
  have h := h.join (cell1292 hrh)
  have h := h.join (cell1293 hrh)
  have h := h.join (cell1294 hrh)
  norm_num only at h ⊢
  exact h

end PseudoPrime.PrimeTestBounds.MillerRabin
