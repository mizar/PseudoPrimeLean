/-
Copyright (c) 2026 Mizar. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mizar
-/

module

public import PseudoPrime.PrimeTestBounds.MillerRabin.FixedShortMidStep
public import PseudoPrime.PrimeTestBounds.MillerRabin.FixedShortMidPrefix06
import all PseudoPrime.PrimeTestBounds.MillerRabin.FixedShortMidRow06

/-! # Moving comparisons on row 7 from knot 1255 through 1265 -/

@[expose] public section

namespace PseudoPrime.PrimeTestBounds.MillerRabin

private theorem point1255 : ArcPoint 1255 (2619969 / 2500) (1659769943 / 3125000) := by
  exact
    arc_point _ _ _ 8 (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel)

private theorem point1256 : ArcPoint 1256 (2632809 / 2500) (53378866383 / 100000000) := by
  exact
    arc_point _ _ _ 8 (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel)

private theorem point1257 : ArcPoint 1257 (2645713 / 2500) (6705803633 / 12500000) := by
  exact
    arc_point _ _ _ 8 (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel)

private theorem point1258 : ArcPoint 1258 (425389 / 400) (53915332909 / 100000000) := by
  exact
    arc_point _ _ _ 8 (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel)

private theorem point1259 : ArcPoint 1259 (10686857 / 10000) (42332488 / 78125) := by
  exact
    arc_point _ _ _ 8 (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel)

private theorem point1260 : ArcPoint 1260 (42957 / 40) (54457191013 / 100000000) := by
  exact
    arc_point _ _ _ 8 (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel)

private theorem point1261 : ArcPoint 1261 (674494 / 625) (54730158819 / 100000000) := by
  exact
    arc_point _ _ _ 8 (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel)

private theorem point1262 : ArcPoint 1262 (542241 / 500) (27502247441 / 50000000) := by
  exact
    arc_point _ _ _ 8 (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel)

private theorem point1263 : ArcPoint 1263 (10898001 / 10000) (2764010303 / 5000000) := by
  exact
    arc_point _ _ _ 8 (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel)

private theorem point1264 : ArcPoint 1264 (10951447 / 10000) (27778649623 / 50000000) := by
  exact
    arc_point _ _ _ 8 (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel)

private theorem point1265 : ArcPoint 1265 (275129 / 250) (55835781367 / 100000000) := by
  exact
    arc_point _ _ _ 8 (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel)

private theorem left1255 :
    midRow7.midSum true 1210 45 = 9640996978100034468630346603872987137353462968 := by
  decide +kernel

private theorem right1255 :
    midRow7.midSum false 1256 843 = -6369617250356553939192712515351487520199791920 := by
  decide +kernel

private theorem cell1255 (hrh : RiemannHypothesis) :
    MassSpan SignedMassAbove ((2619969 / 2500 : ℚ) : ℝ) ((2632809 / 2500 : ℚ) : ℝ) := by
  refine
    mid_row_7_valid.arc_of_points (by decide +kernel) hrh
      (ShortRow.arc_prefix (mid_7_prefix le_rfl)) point1255 point1256 44 843 0 (by decide)
      (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) ?sub_left
      ?sub_right
  all_goals
    rw [ShortRow.arcTotal, ShortRow.arcCredit, left1255, right1255]
    decide +kernel

private theorem left1256 :
    midRow7.midSum true 1210 46 = 9840605326823530875165476646895070483148950876 := by
  exact ShortRow.mid_forward left1255 (k := 1255) (by decide) (by decide +kernel)

private theorem right1256 :
    midRow7.midSum false 1257 842 = -6303068113869985887464099295915330914072586596 := by
  exact ShortRow.mid_backward (k := 1256) (i := 842) right1255 (by decide +kernel)

private theorem cell1256 (hrh : RiemannHypothesis) :
    MassSpan SignedMassAbove ((2632809 / 2500 : ℚ) : ℝ) ((2645713 / 2500 : ℚ) : ℝ) := by
  refine
    mid_row_7_valid.arc_of_points (by decide +kernel) hrh
      (ShortRow.arc_prefix (mid_7_prefix le_rfl)) point1256 point1257 45 842 0 (by decide)
      (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) ?sub_left
      ?sub_right
  all_goals
    rw [ShortRow.arcTotal, ShortRow.arcCredit, left1256, right1256]
    decide +kernel

private theorem left1257 :
    midRow7.midSum true 1210 47 = 10039574386589381360698458655713347916290229236 := by
  exact ShortRow.mid_forward left1256 (k := 1256) (by decide) (by decide +kernel)

private theorem right1257 :
    midRow7.midSum false 1258 841 = -6236732098605678004670485050678761361463640000 := by
  exact ShortRow.mid_backward (k := 1257) (i := 841) right1256 (by decide +kernel)

private theorem cell1257 (hrh : RiemannHypothesis) :
    MassSpan SignedMassAbove ((2645713 / 2500 : ℚ) : ℝ) ((425389 / 400 : ℚ) : ℝ) := by
  refine
    mid_row_7_valid.arc_of_points (by decide +kernel) hrh
      (ShortRow.arc_prefix (mid_7_prefix le_rfl)) point1257 point1258 46 841 0 (by decide)
      (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) ?sub_left
      ?sub_right
  all_goals
    rw [ShortRow.arcTotal, ShortRow.arcCredit, left1257, right1257]
    decide +kernel

private theorem left1258 :
    midRow7.midSum true 1210 48 = 10237892732401234640047784603523035309584830300 := by
  exact ShortRow.mid_forward left1257 (k := 1257) (by decide) (by decide +kernel)

private theorem right1258 :
    midRow7.midSum false 1259 840 = -6170613012895747382990067505227499144897909312 := by
  exact ShortRow.mid_backward (k := 1258) (i := 840) right1257 (by decide +kernel)

private theorem cell1258 (hrh : RiemannHypothesis) :
    MassSpan SignedMassAbove ((425389 / 400 : ℚ) : ℝ) ((10686857 / 10000 : ℚ) : ℝ) := by
  refine
    mid_row_7_valid.arc_of_points (by decide +kernel) hrh
      (ShortRow.arc_prefix (mid_7_prefix le_rfl)) point1258 point1259 47 840 0 (by decide)
      (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) ?sub_left
      ?sub_right
  all_goals
    rw [ShortRow.arcTotal, ShortRow.arcCredit, left1258, right1258]
    decide +kernel

private theorem left1259 :
    midRow7.midSum true 1210 49 = 10435548840789981372568150254576262069581400788 := by
  exact ShortRow.mid_forward left1258 (k := 1258) (by decide) (by decide +kernel)

private theorem right1259 :
    midRow7.midSum false 1260 839 = -6104712993291951526378562985320578873933026308 := by
  exact ShortRow.mid_backward (k := 1259) (i := 839) right1258 (by decide +kernel)

private theorem cell1259 (hrh : RiemannHypothesis) :
    MassSpan SignedMassAbove ((10686857 / 10000 : ℚ) : ℝ) ((42957 / 40 : ℚ) : ℝ) := by
  refine
    mid_row_7_valid.arc_of_points (by decide +kernel) hrh
      (ShortRow.arc_prefix (mid_7_prefix le_rfl)) point1259 point1260 48 839 0 (by decide)
      (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) ?sub_left
      ?sub_right
  all_goals
    rw [ShortRow.arcTotal, ShortRow.arcCredit, left1259, right1259]
    decide +kernel

private theorem left1260 :
    midRow7.midSum true 1210 50 = 10632523072998790850208395910845332676328884912 := by
  exact ShortRow.mid_forward left1259 (k := 1259) (by decide) (by decide +kernel)

private theorem right1260 :
    midRow7.midSum false 1261 838 = -6039040256559087195398693572281159996583433040 := by
  exact ShortRow.mid_backward (k := 1260) (i := 838) right1259 (by decide +kernel)

private theorem cell1260 (hrh : RiemannHypothesis) :
    MassSpan SignedMassAbove ((42957 / 40 : ℚ) : ℝ) ((674494 / 625 : ℚ) : ℝ) := by
  refine
    mid_row_7_valid.arc_of_points (by decide +kernel) hrh
      (ShortRow.arc_prefix (mid_7_prefix le_rfl)) point1260 point1261 49 838 0 (by decide)
      (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) ?sub_left
      ?sub_right
  all_goals
    rw [ShortRow.arcTotal, ShortRow.arcCredit, left1260, right1260]
    decide +kernel

private theorem left1261 :
    midRow7.midSum true 1210 51 = 10828811096136127905249843269862215919269716472 := by
  exact ShortRow.mid_forward left1260 (k := 1260) (by decide) (by decide +kernel)

private theorem right1261 :
    midRow7.midSum false 1262 837 = -5973597985776267692146661070344967334023060172 := by
  exact ShortRow.mid_backward (k := 1261) (i := 837) right1260 (by decide +kernel)

private theorem cell1261 (hrh : RiemannHypothesis) :
    MassSpan SignedMassAbove ((674494 / 625 : ℚ) : ℝ) ((542241 / 500 : ℚ) : ℝ) := by
  refine
    mid_row_7_valid.arc_of_points (by decide +kernel) hrh
      (ShortRow.arc_prefix (mid_7_prefix le_rfl)) point1261 point1262 50 837 0 (by decide)
      (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) ?sub_left
      ?sub_right
  all_goals
    rw [ShortRow.arcTotal, ShortRow.arcCredit, left1261, right1261]
    decide +kernel

private theorem left1262 :
    midRow7.midSum true 1210 52 = 11024395915805350620821859174422030606520919452 := by
  exact ShortRow.mid_forward left1261 (k := 1261) (by decide) (by decide +kernel)

private theorem right1262 :
    midRow7.midSum false 1263 836 = -5908390141137761379306328881003131883945326788 := by
  exact ShortRow.mid_backward (k := 1262) (i := 836) right1261 (by decide +kernel)

private theorem cell1262 (hrh : RiemannHypothesis) :
    MassSpan SignedMassAbove ((542241 / 500 : ℚ) : ℝ) ((10898001 / 10000 : ℚ) : ℝ) := by
  refine
    mid_row_7_valid.arc_of_points (by decide +kernel) hrh
      (ShortRow.arc_prefix (mid_7_prefix le_rfl)) point1262 point1263 51 836 0 (by decide)
      (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) ?sub_left
      ?sub_right
  all_goals
    rw [ShortRow.arcTotal, ShortRow.arcCredit, left1262, right1262]
    decide +kernel

private theorem left1263 :
    midRow7.midSum true 1210 53 = 11219265549690996237846075195670435900972061028 := by
  exact ShortRow.mid_forward left1262 (k := 1262) (by decide) (by decide +kernel)

private theorem right1263 :
    midRow7.midSum false 1264 835 = -5843420716748722506998816082776807765965806084 := by
  exact ShortRow.mid_backward (k := 1263) (i := 835) right1262 (by decide +kernel)

private theorem cell1263 (hrh : RiemannHypothesis) :
    MassSpan SignedMassAbove ((10898001 / 10000 : ℚ) : ℝ) ((10951447 / 10000 : ℚ) : ℝ) := by
  refine
    mid_row_7_valid.arc_of_points (by decide +kernel) hrh
      (ShortRow.arc_prefix (mid_7_prefix le_rfl)) point1263 point1264 52 835 0 (by decide)
      (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) ?sub_left
      ?sub_right
  all_goals
    rw [ShortRow.arcTotal, ShortRow.arcCredit, left1263, right1263]
    decide +kernel

private theorem left1264 :
    midRow7.midSum true 1210 54 = 11413407913023576080209724694764835186304952248 := by
  exact ShortRow.mid_forward left1263 (k := 1263) (by decide) (by decide +kernel)

private theorem right1264 :
    midRow7.midSum false 1265 834 = -5778693421171549872308736003451034300237948132 := by
  exact ShortRow.mid_backward (k := 1264) (i := 834) right1263 (by decide +kernel)

private theorem cell1264 (hrh : RiemannHypothesis) :
    MassSpan SignedMassAbove ((10951447 / 10000 : ℚ) : ℝ) ((275129 / 250 : ℚ) : ℝ) := by
  refine
    mid_row_7_valid.arc_of_points (by decide +kernel) hrh
      (ShortRow.arc_prefix (mid_7_prefix le_rfl)) point1264 point1265 53 834 0 (by decide)
      (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) ?sub_left
      ?sub_right
  all_goals
    rw [ShortRow.arcTotal, ShortRow.arcCredit, left1264, right1264]
    decide +kernel

/-- The two endpoint tests on each cell of row 7 give the continuous
comparison from 1047.9876 through 1100.516. The exponential bounds
at the internal knots are shared by both adjacent cells. -/
theorem arc_1255_through_1265 (hrh : RiemannHypothesis) :
    MassSpan SignedMassAbove 1047.9876 1100.516 := by
  have h := cell1255 hrh
  have h := h.join (cell1256 hrh)
  have h := h.join (cell1257 hrh)
  have h := h.join (cell1258 hrh)
  have h := h.join (cell1259 hrh)
  have h := h.join (cell1260 hrh)
  have h := h.join (cell1261 hrh)
  have h := h.join (cell1262 hrh)
  have h := h.join (cell1263 hrh)
  have h := h.join (cell1264 hrh)
  norm_num only at h ⊢
  exact h

end PseudoPrime.PrimeTestBounds.MillerRabin
