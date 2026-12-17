/-
Copyright (c) 2026 Mizar. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mizar
-/

module

public import PseudoPrime.PrimeTestBounds.MillerRabin.FixedShortArcCert
public import PseudoPrime.PrimeTestBounds.MillerRabin.FixedShortMidPrefix33
import all PseudoPrime.PrimeTestBounds.MillerRabin.FixedShortMidRow33

/-! # Moving comparisons on row 37 from knot 1559 through 1563 -/

@[expose] public section

namespace PseudoPrime.PrimeTestBounds.MillerRabin

private theorem point1559 : ArcPoint 1559 (23491551 / 5000) (15177683903 / 6250000) := by
  exact
    arc_point _ _ _ 10 (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel)

private theorem point1560 : ArcPoint 1560 (2360853 / 500) (244060197763 / 100000000) := by
  exact
    arc_point _ _ _ 10 (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel)

private theorem point1561 : ArcPoint 1561 (4745219 / 1000) (49056710919 / 20000000) := by
  exact
    arc_point _ _ _ 10 (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel)

private theorem point1562 : ArcPoint 1562 (47688497 / 10000) (246513043529 / 100000000) := by
  exact
    arc_point _ _ _ 10 (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel)

private theorem point1563 : ArcPoint 1563 (47925987 / 10000) (123874347651 / 50000000) := by
  exact
    arc_point _ _ _ 10 (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel)

private theorem cell1559 (hrh : RiemannHypothesis) :
    MassSpan SignedMassAbove ((23491551 / 5000 : ℚ) : ℝ) ((2360853 / 500 : ℚ) : ℝ) := by
  exact
    mid_row_37_valid.arc_of_points (by decide +kernel) hrh
      (ShortRow.arc_prefix (mid_37_prefix le_rfl)) point1559 point1560 348 539 0 (by decide)
      (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel)

private theorem cell1560 (hrh : RiemannHypothesis) :
    MassSpan SignedMassAbove ((2360853 / 500 : ℚ) : ℝ) ((4745219 / 1000 : ℚ) : ℝ) := by
  exact
    mid_row_37_valid.arc_of_points (by decide +kernel) hrh
      (ShortRow.arc_prefix (mid_37_prefix le_rfl)) point1560 point1561 349 538 0 (by decide)
      (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel)

private theorem cell1561 (hrh : RiemannHypothesis) :
    MassSpan SignedMassAbove ((4745219 / 1000 : ℚ) : ℝ) ((47688497 / 10000 : ℚ) : ℝ) := by
  exact
    mid_row_37_valid.arc_of_points (by decide +kernel) hrh
      (ShortRow.arc_prefix (mid_37_prefix le_rfl)) point1561 point1562 350 537 0 (by decide)
      (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel)

private theorem cell1562 (hrh : RiemannHypothesis) :
    MassSpan SignedMassAbove ((47688497 / 10000 : ℚ) : ℝ) ((47925987 / 10000 : ℚ) : ℝ) := by
  exact
    mid_row_37_valid.arc_of_points (by decide +kernel) hrh
      (ShortRow.arc_prefix (mid_37_prefix le_rfl)) point1562 point1563 351 536 0 (by decide)
      (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel)

/-- The two endpoint tests on each cell of row 37 give the continuous
comparison from 4698.3102 through 4792.5987. The exponential bounds
at the internal knots are shared by both adjacent cells. -/
theorem arc_1559_through_1563 (hrh : RiemannHypothesis) :
    MassSpan SignedMassAbove 4698.3102 4792.5987 := by
  have h := cell1559 hrh
  have h := h.join (cell1560 hrh)
  have h := h.join (cell1561 hrh)
  have h := h.join (cell1562 hrh)
  norm_num only at h ⊢
  exact h

end PseudoPrime.PrimeTestBounds.MillerRabin
