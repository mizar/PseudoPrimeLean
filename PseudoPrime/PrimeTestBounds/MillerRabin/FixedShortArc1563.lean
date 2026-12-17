/-
Copyright (c) 2026 Mizar. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mizar
-/

module

public import PseudoPrime.PrimeTestBounds.MillerRabin.FixedShortArcCert
public import PseudoPrime.PrimeTestBounds.MillerRabin.FixedShortMidPrefix65
import all PseudoPrime.PrimeTestBounds.MillerRabin.FixedShortMidRow65

/-! # Moving comparisons on row 69 from knot 1563 through 1568 -/

@[expose] public section

namespace PseudoPrime.PrimeTestBounds.MillerRabin

private theorem point1563 : ArcPoint 1563 (47925987 / 10000) (123874347651 / 50000000) := by
  exact
    arc_point _ _ _ 10 (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel)

private theorem point1564 : ArcPoint 1564 (24082333 / 5000) (49798108161 / 20000000) := by
  exact
    arc_point _ _ _ 10 (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel)

private theorem point1565 : ArcPoint 1565 (48404541 / 10000) (50047722217 / 20000000) := by
  exact
    arc_point _ _ _ 10 (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel)

private theorem point1566 : ArcPoint 1566 (3040351 / 625) (125746468671 / 50000000) := by
  exact
    arc_point _ _ _ 10 (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel)

private theorem point1567 : ArcPoint 1567 (48887899 / 10000) (252753550937 / 100000000) := by
  exact
    arc_point _ _ _ 10 (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel)

private theorem point1568 : ArcPoint 1568 (9826279 / 2000) (254020483383 / 100000000) := by
  exact
    arc_point _ _ _ 10 (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel)

private theorem cell1563 (hrh : RiemannHypothesis) :
    MassSpan SignedMassAbove ((47925987 / 10000 : ℚ) : ℝ) ((24082333 / 5000 : ℚ) : ℝ) := by
  exact
    mid_row_69_valid.arc_of_points (by decide +kernel) hrh
      (ShortRow.arc_prefix (mid_69_prefix le_rfl)) point1563 point1564 352 535 0 (by decide)
      (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel)

private theorem cell1564 (hrh : RiemannHypothesis) :
    MassSpan SignedMassAbove ((24082333 / 5000 : ℚ) : ℝ) ((48404541 / 10000 : ℚ) : ℝ) := by
  exact
    mid_row_69_valid.arc_of_points (by decide +kernel) hrh
      (ShortRow.arc_prefix (mid_69_prefix le_rfl)) point1564 point1565 353 534 0 (by decide)
      (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel)

private theorem cell1565 (hrh : RiemannHypothesis) :
    MassSpan SignedMassAbove ((48404541 / 10000 : ℚ) : ℝ) ((3040351 / 625 : ℚ) : ℝ) := by
  exact
    mid_row_69_valid.arc_of_points (by decide +kernel) hrh
      (ShortRow.arc_prefix (mid_69_prefix le_rfl)) point1565 point1566 354 533 0 (by decide)
      (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel)

private theorem cell1566 (hrh : RiemannHypothesis) :
    MassSpan SignedMassAbove ((3040351 / 625 : ℚ) : ℝ) ((48887899 / 10000 : ℚ) : ℝ) := by
  exact
    mid_row_69_valid.arc_of_points (by decide +kernel) hrh
      (ShortRow.arc_prefix (mid_69_prefix le_rfl)) point1566 point1567 355 532 0 (by decide)
      (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel)

private theorem cell1567 (hrh : RiemannHypothesis) :
    MassSpan SignedMassAbove ((48887899 / 10000 : ℚ) : ℝ) ((9826279 / 2000 : ℚ) : ℝ) := by
  exact
    mid_row_69_valid.arc_of_points (by decide +kernel) hrh
      (ShortRow.arc_prefix (mid_69_prefix le_rfl)) point1567 point1568 356 531 0 (by decide)
      (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel)

/-- The two endpoint tests on each cell of row 69 give the continuous
comparison from 4792.5987 through 4913.1395. The exponential bounds
at the internal knots are shared by both adjacent cells. -/
theorem arc_1563_through_1568 (hrh : RiemannHypothesis) :
    MassSpan SignedMassAbove 4792.5987 4913.1395 := by
  have h := cell1563 hrh
  have h := h.join (cell1564 hrh)
  have h := h.join (cell1565 hrh)
  have h := h.join (cell1566 hrh)
  have h := h.join (cell1567 hrh)
  norm_num only at h ⊢
  exact h

end PseudoPrime.PrimeTestBounds.MillerRabin
