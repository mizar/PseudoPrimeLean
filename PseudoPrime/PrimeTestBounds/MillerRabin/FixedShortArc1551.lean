/-
Copyright (c) 2026 Mizar. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mizar
-/

module

public import PseudoPrime.PrimeTestBounds.MillerRabin.FixedShortArcCert
public import PseudoPrime.PrimeTestBounds.MillerRabin.FixedShortMidPrefix65
import all PseudoPrime.PrimeTestBounds.MillerRabin.FixedShortMidRow65

/-! # Moving comparisons on row 66 from knot 1551 through 1554 -/

@[expose] public section

namespace PseudoPrime.PrimeTestBounds.MillerRabin

private theorem point1551 : ArcPoint 1551 (22576457 / 5000) (233320934477 / 100000000) := by
  exact
    arc_point _ _ _ 10 (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel)

private theorem point1552 : ArcPoint 1552 (11344427 / 2500) (14655653783 / 6250000) := by
  exact
    arc_point _ _ _ 10 (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel)

private theorem point1553 : ArcPoint 1553 (11400907 / 2500) (235665848853 / 100000000) := by
  exact
    arc_point _ _ _ 10 (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel)

private theorem point1554 : ArcPoint 1554 (1145767 / 250) (59211782209 / 25000000) := by
  exact
    arc_point _ _ _ 10 (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel)

private theorem cell1551 (hrh : RiemannHypothesis) :
    MassSpan SignedMassAbove ((22576457 / 5000 : ℚ) : ℝ) ((11344427 / 2500 : ℚ) : ℝ) := by
  exact
    mid_row_66_valid.arc_of_points (by decide +kernel) hrh
      (ShortRow.arc_prefix (mid_66_prefix le_rfl)) point1551 point1552 340 547 0 (by decide)
      (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel)

private theorem cell1552 (hrh : RiemannHypothesis) :
    MassSpan SignedMassAbove ((11344427 / 2500 : ℚ) : ℝ) ((11400907 / 2500 : ℚ) : ℝ) := by
  exact
    mid_row_66_valid.arc_of_points (by decide +kernel) hrh
      (ShortRow.arc_prefix (mid_66_prefix le_rfl)) point1552 point1553 341 546 0 (by decide)
      (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel)

private theorem cell1553 (hrh : RiemannHypothesis) :
    MassSpan SignedMassAbove ((11400907 / 2500 : ℚ) : ℝ) ((1145767 / 250 : ℚ) : ℝ) := by
  exact
    mid_row_66_valid.arc_of_points (by decide +kernel) hrh
      (ShortRow.arc_prefix (mid_66_prefix le_rfl)) point1553 point1554 342 545 0 (by decide)
      (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel)

/-- The two endpoint tests on each cell of row 66 give the continuous
comparison from 4515.2914 through 4583.068. The exponential bounds
at the internal knots are shared by both adjacent cells. -/
theorem arc_1551_through_1554 (hrh : RiemannHypothesis) :
    MassSpan SignedMassAbove 4515.2914 4583.068 := by
  have h := cell1551 hrh
  have h := h.join (cell1552 hrh)
  have h := h.join (cell1553 hrh)
  norm_num only at h ⊢
  exact h

end PseudoPrime.PrimeTestBounds.MillerRabin
