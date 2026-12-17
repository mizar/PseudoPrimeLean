/-
Copyright (c) 2026 Mizar. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mizar
-/

module

public import PseudoPrime.PrimeTestBounds.MillerRabin.FixedShortArcCert
public import PseudoPrime.PrimeTestBounds.MillerRabin.FixedShortMidPrefix38
import all PseudoPrime.PrimeTestBounds.MillerRabin.FixedShortMidRow38

/-! # Moving comparisons on row 38 from knot 1568 through 1573 -/

@[expose] public section

namespace PseudoPrime.PrimeTestBounds.MillerRabin

private theorem point1568 : ArcPoint 1568 (9826279 / 2000) (254020483383 / 100000000) := by
  exact
    arc_point _ _ _ 10 (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel)

private theorem point1569 : ArcPoint 1569 (4937611 / 1000) (51058753271 / 20000000) := by
  exact
    arc_point _ _ _ 10 (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel)

private theorem point1570 : ArcPoint 1570 (992441 / 200) (64143357921 / 25000000) := by
  exact
    arc_point _ _ _ 10 (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel)

private theorem point1571 : ArcPoint 1571 (24934611 / 5000) (128929755681 / 50000000) := by
  exact
    arc_point _ _ _ 10 (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel)

private theorem point1572 : ArcPoint 1572 (3132352 / 625) (129576018771 / 50000000) := by
  exact
    arc_point _ _ _ 10 (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel)

private theorem point1573 : ArcPoint 1573 (10073457 / 2000) (32556380317 / 12500000) := by
  exact
    arc_point _ _ _ 10 (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel)

private theorem cell1568 (hrh : RiemannHypothesis) :
    MassSpan SignedMassAbove ((9826279 / 2000 : ℚ) : ℝ) ((4937611 / 1000 : ℚ) : ℝ) := by
  exact
    mid_row_38_valid.arc_of_points (by decide +kernel) hrh
      (ShortRow.arc_prefix (mid_38_prefix le_rfl)) point1568 point1569 357 530 0 (by decide)
      (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel)

private theorem cell1569 (hrh : RiemannHypothesis) :
    MassSpan SignedMassAbove ((4937611 / 1000 : ℚ) : ℝ) ((992441 / 200 : ℚ) : ℝ) := by
  exact
    mid_row_38_valid.arc_of_points (by decide +kernel) hrh
      (ShortRow.arc_prefix (mid_38_prefix le_rfl)) point1569 point1570 358 529 0 (by decide)
      (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel)

private theorem cell1570 (hrh : RiemannHypothesis) :
    MassSpan SignedMassAbove ((992441 / 200 : ℚ) : ℝ) ((24934611 / 5000 : ℚ) : ℝ) := by
  exact
    mid_row_38_valid.arc_of_points (by decide +kernel) hrh
      (ShortRow.arc_prefix (mid_38_prefix le_rfl)) point1570 point1571 359 528 0 (by decide)
      (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel)

private theorem cell1571 (hrh : RiemannHypothesis) :
    MassSpan SignedMassAbove ((24934611 / 5000 : ℚ) : ℝ) ((3132352 / 625 : ℚ) : ℝ) := by
  exact
    mid_row_38_valid.arc_of_points (by decide +kernel) hrh
      (ShortRow.arc_prefix (mid_38_prefix le_rfl)) point1571 point1572 360 527 0 (by decide)
      (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel)

private theorem cell1572 (hrh : RiemannHypothesis) :
    MassSpan SignedMassAbove ((3132352 / 625 : ℚ) : ℝ) ((10073457 / 2000 : ℚ) : ℝ) := by
  exact
    mid_row_38_valid.arc_of_points (by decide +kernel) hrh
      (ShortRow.arc_prefix (mid_38_prefix le_rfl)) point1572 point1573 361 526 0 (by decide)
      (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel)

/-- The two endpoint tests on each cell of row 38 give the continuous
comparison from 4913.1395 through 5036.7285. The exponential bounds
at the internal knots are shared by both adjacent cells. -/
theorem arc_1568_through_1573 (hrh : RiemannHypothesis) :
    MassSpan SignedMassAbove 4913.1395 5036.7285 := by
  have h := cell1568 hrh
  have h := h.join (cell1569 hrh)
  have h := h.join (cell1570 hrh)
  have h := h.join (cell1571 hrh)
  have h := h.join (cell1572 hrh)
  norm_num only at h ⊢
  exact h

end PseudoPrime.PrimeTestBounds.MillerRabin
