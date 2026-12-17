/-
Copyright (c) 2026 Mizar. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mizar
-/

module

public import PseudoPrime.PrimeTestBounds.MillerRabin.FixedShortMidStep
public import PseudoPrime.PrimeTestBounds.MillerRabin.FixedShortMidPrefix02
import all PseudoPrime.PrimeTestBounds.MillerRabin.FixedShortMidRow02

/-! # Moving comparisons on row 2 from knot 1211 through 1214 -/

@[expose] public section

namespace PseudoPrime.PrimeTestBounds.MillerRabin

private theorem point1211 : ArcPoint 1211 (105692 / 125) (21311945273 / 50000000) := by
  exact
    arc_point _ _ _ 7 (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel)

private theorem point1212 : ArcPoint 1212 (8496623 / 10000) (21418771843 / 50000000) := by
  exact
    arc_point _ _ _ 7 (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel)

private theorem point1213 : ArcPoint 1213 (8538091 / 10000) (5381533471 / 12500000) := by
  exact
    arc_point _ _ _ 7 (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel)

private theorem point1214 : ArcPoint 1214 (8579767 / 10000) (21634034079 / 50000000) := by
  exact
    arc_point _ _ _ 7 (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel)

private theorem left1211 :
    midRow2.midSum true 1210 1 = 12282728268230150795299007994097194446257276 := by decide +kernel

private theorem right1211 :
    midRow2.midSum false 1212 887 = -188632832781654967926086619763203684781799128 := by
  decide +kernel

private theorem cell1211 (hrh : RiemannHypothesis) :
    MassSpan SignedMassAbove ((105692 / 125 : ℚ) : ℝ) ((8496623 / 10000 : ℚ) : ℝ) := by
  refine
    mid_row_2_valid.arc_of_points (by decide +kernel) hrh
      (ShortRow.arc_prefix (mid_2_prefix le_rfl)) point1211 point1212 0 887 0 (by decide)
      (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) ?sub_left
      ?sub_right
  all_goals
    rw [ShortRow.arcTotal, ShortRow.arcCredit, left1211, right1211]
    decide +kernel

private theorem left1212 :
    midRow2.midSum true 1210 2 = 18392135288208747905302554295585381151783688 := by
  exact ShortRow.mid_forward left1211 (k := 1211) (by decide) (by decide +kernel)

private theorem right1212 :
    midRow2.midSum false 1213 886 = -186595831914321700515466447034633486435197848 := by
  exact ShortRow.mid_backward (k := 1212) (i := 886) right1211 (by decide +kernel)

private theorem cell1212 (hrh : RiemannHypothesis) :
    MassSpan SignedMassAbove ((8496623 / 10000 : ℚ) : ℝ) ((8538091 / 10000 : ℚ) : ℝ) := by
  refine
    mid_row_2_valid.arc_of_points (by decide +kernel) hrh
      (ShortRow.arc_prefix (mid_2_prefix le_rfl)) point1212 point1213 1 886 0 (by decide)
      (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) ?sub_left
      ?sub_right
  all_goals
    rw [ShortRow.arcTotal, ShortRow.arcCredit, left1212, right1212]
    decide +kernel

private theorem left1213 :
    midRow2.midSum true 1210 3 = 24479727496236919507366111304673100231963000 := by
  exact ShortRow.mid_forward left1212 (k := 1212) (by decide) (by decide +kernel)

private theorem right1213 :
    midRow2.midSum false 1214 885 = -184566107864429854740028624318771715351529788 := by
  exact ShortRow.mid_backward (k := 1213) (i := 885) right1212 (by decide +kernel)

private theorem cell1213 (hrh : RiemannHypothesis) :
    MassSpan SignedMassAbove ((8538091 / 10000 : ℚ) : ℝ) ((8579767 / 10000 : ℚ) : ℝ) := by
  refine
    mid_row_2_valid.arc_of_points (by decide +kernel) hrh
      (ShortRow.arc_prefix (mid_2_prefix le_rfl)) point1213 point1214 2 885 0 (by decide)
      (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) ?sub_left
      ?sub_right
  all_goals
    rw [ShortRow.arcTotal, ShortRow.arcCredit, left1213, right1213]
    decide +kernel

/-- The two endpoint tests on each cell of row 2 give the continuous
comparison from 845.536 through 857.9767. The exponential bounds
at the internal knots are shared by both adjacent cells. -/
theorem arc_1211_through_1214 (hrh : RiemannHypothesis) :
    MassSpan SignedMassAbove 845.536 857.9767 := by
  have h := cell1211 hrh
  have h := h.join (cell1212 hrh)
  have h := h.join (cell1213 hrh)
  norm_num only at h ⊢
  exact h

end PseudoPrime.PrimeTestBounds.MillerRabin
