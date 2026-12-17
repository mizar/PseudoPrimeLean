/-
Copyright (c) 2026 Mizar. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mizar
-/

module

public import PseudoPrime.PrimeTestBounds.MillerRabin.FixedShortArcCert
public import PseudoPrime.PrimeTestBounds.MillerRabin.FixedShortMidPrefix70
import all PseudoPrime.PrimeTestBounds.MillerRabin.FixedShortMidRow70

/-! # Moving comparisons on row 70 from knot 1573 through 1578 -/

@[expose] public section

namespace PseudoPrime.PrimeTestBounds.MillerRabin

private theorem point1573 : ArcPoint 1573 (10073457 / 2000) (32556380317 / 12500000) := by
  exact
    arc_point _ _ _ 10 (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel)

private theorem point1574 : ArcPoint 1574 (50618189 / 10000) (261756558819 / 100000000) := by
  exact
    arc_point _ _ _ 10 (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel)

private theorem point1575 : ArcPoint 1575 (50870349 / 10000) (26306861903 / 10000000) := by
  exact
    arc_point _ _ _ 10 (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel)

private theorem point1576 : ArcPoint 1576 (51123771 / 10000) (264387255971 / 100000000) := by
  exact
    arc_point _ _ _ 10 (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel)

private theorem point1577 : ArcPoint 1577 (51378463 / 10000) (132856251303 / 50000000) := by
  exact
    arc_point _ _ _ 10 (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel)

private theorem point1578 : ArcPoint 1578 (5163443 / 1000) (66761098017 / 25000000) := by
  exact
    arc_point _ _ _ 10 (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel)

private theorem cell1573 (hrh : RiemannHypothesis) :
    MassSpan SignedMassAbove ((10073457 / 2000 : ℚ) : ℝ) ((50618189 / 10000 : ℚ) : ℝ) := by
  exact
    mid_row_70_valid.arc_of_points (by decide +kernel) hrh
      (ShortRow.arc_prefix (mid_70_prefix le_rfl)) point1573 point1574 362 525 0 (by decide)
      (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel)

private theorem cell1574 (hrh : RiemannHypothesis) :
    MassSpan SignedMassAbove ((50618189 / 10000 : ℚ) : ℝ) ((50870349 / 10000 : ℚ) : ℝ) := by
  exact
    mid_row_70_valid.arc_of_points (by decide +kernel) hrh
      (ShortRow.arc_prefix (mid_70_prefix le_rfl)) point1574 point1575 363 524 0 (by decide)
      (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel)

private theorem cell1575 (hrh : RiemannHypothesis) :
    MassSpan SignedMassAbove ((50870349 / 10000 : ℚ) : ℝ) ((51123771 / 10000 : ℚ) : ℝ) := by
  exact
    mid_row_70_valid.arc_of_points (by decide +kernel) hrh
      (ShortRow.arc_prefix (mid_70_prefix le_rfl)) point1575 point1576 364 523 0 (by decide)
      (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel)

private theorem cell1576 (hrh : RiemannHypothesis) :
    MassSpan SignedMassAbove ((51123771 / 10000 : ℚ) : ℝ) ((51378463 / 10000 : ℚ) : ℝ) := by
  exact
    mid_row_70_valid.arc_of_points (by decide +kernel) hrh
      (ShortRow.arc_prefix (mid_70_prefix le_rfl)) point1576 point1577 365 522 0 (by decide)
      (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel)

private theorem cell1577 (hrh : RiemannHypothesis) :
    MassSpan SignedMassAbove ((51378463 / 10000 : ℚ) : ℝ) ((5163443 / 1000 : ℚ) : ℝ) := by
  exact
    mid_row_70_valid.arc_of_points (by decide +kernel) hrh
      (ShortRow.arc_prefix (mid_70_prefix le_rfl)) point1577 point1578 366 521 0 (by decide)
      (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel)

/-- The two endpoint tests on each cell of row 70 give the continuous
comparison from 5036.7285 through 5163.443. The exponential bounds
at the internal knots are shared by both adjacent cells. -/
theorem arc_1573_through_1578 (hrh : RiemannHypothesis) :
    MassSpan SignedMassAbove 5036.7285 5163.443 := by
  have h := cell1573 hrh
  have h := h.join (cell1574 hrh)
  have h := h.join (cell1575 hrh)
  have h := h.join (cell1576 hrh)
  have h := h.join (cell1577 hrh)
  norm_num only at h ⊢
  exact h

end PseudoPrime.PrimeTestBounds.MillerRabin
