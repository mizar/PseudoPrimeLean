/-
Copyright (c) 2026 Mizar. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mizar
-/

module

public import PseudoPrime.PrimeTestBounds.MillerRabin.FixedShortArcCert
public import PseudoPrime.PrimeTestBounds.MillerRabin.FixedShortMidPrefix38
import all PseudoPrime.PrimeTestBounds.MillerRabin.FixedShortMidRow38

/-! # Moving comparisons on row 39 from knot 1578 through 1583 -/

@[expose] public section

namespace PseudoPrime.PrimeTestBounds.MillerRabin

private theorem point1578 : ArcPoint 1578 (5163443 / 1000) (66761098017 / 25000000) := by
  exact
    arc_point _ _ _ 10 (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel)

private theorem point1579 : ArcPoint 1579 (51891679 / 10000) (134191478827 / 50000000) := by
  exact
    arc_point _ _ _ 10 (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel)

private theorem point1580 : ArcPoint 1580 (6518777 / 1250) (269728232827 / 100000000) := by
  exact
    arc_point _ _ _ 10 (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel)

private theorem point1581 : ArcPoint 1581 (3275628 / 625) (271080251221 / 100000000) := by
  exact
    arc_point _ _ _ 10 (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel)

private theorem point1582 : ArcPoint 1582 (2633559 / 500) (54487809327 / 20000000) := by
  exact
    arc_point _ _ _ 10 (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel)

private theorem point1583 : ArcPoint 1583 (52933621 / 10000) (273804653039 / 100000000) := by
  exact
    arc_point _ _ _ 10 (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel)

private theorem cell1578 (hrh : RiemannHypothesis) :
    MassSpan SignedMassAbove ((5163443 / 1000 : ℚ) : ℝ) ((51891679 / 10000 : ℚ) : ℝ) := by
  exact
    mid_row_39_valid.arc_of_points (by decide +kernel) hrh
      (ShortRow.arc_prefix (mid_39_prefix le_rfl)) point1578 point1579 367 520 0 (by decide)
      (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel)

private theorem cell1579 (hrh : RiemannHypothesis) :
    MassSpan SignedMassAbove ((51891679 / 10000 : ℚ) : ℝ) ((6518777 / 1250 : ℚ) : ℝ) := by
  exact
    mid_row_39_valid.arc_of_points (by decide +kernel) hrh
      (ShortRow.arc_prefix (mid_39_prefix le_rfl)) point1579 point1580 368 519 0 (by decide)
      (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel)

private theorem cell1580 (hrh : RiemannHypothesis) :
    MassSpan SignedMassAbove ((6518777 / 1250 : ℚ) : ℝ) ((3275628 / 625 : ℚ) : ℝ) := by
  exact
    mid_row_39_valid.arc_of_points (by decide +kernel) hrh
      (ShortRow.arc_prefix (mid_39_prefix le_rfl)) point1580 point1581 369 518 0 (by decide)
      (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel)

private theorem cell1581 (hrh : RiemannHypothesis) :
    MassSpan SignedMassAbove ((3275628 / 625 : ℚ) : ℝ) ((2633559 / 500 : ℚ) : ℝ) := by
  exact
    mid_row_39_valid.arc_of_points (by decide +kernel) hrh
      (ShortRow.arc_prefix (mid_39_prefix le_rfl)) point1581 point1582 370 517 0 (by decide)
      (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel)

private theorem cell1582 (hrh : RiemannHypothesis) :
    MassSpan SignedMassAbove ((2633559 / 500 : ℚ) : ℝ) ((52933621 / 10000 : ℚ) : ℝ) := by
  exact
    mid_row_39_valid.arc_of_points (by decide +kernel) hrh
      (ShortRow.arc_prefix (mid_39_prefix le_rfl)) point1582 point1583 371 516 0 (by decide)
      (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel)

/-- The two endpoint tests on each cell of row 39 give the continuous
comparison from 5163.443 through 5293.3621. The exponential bounds
at the internal knots are shared by both adjacent cells. -/
theorem arc_1578_through_1583 (hrh : RiemannHypothesis) :
    MassSpan SignedMassAbove 5163.443 5293.3621 := by
  have h := cell1578 hrh
  have h := h.join (cell1579 hrh)
  have h := h.join (cell1580 hrh)
  have h := h.join (cell1581 hrh)
  have h := h.join (cell1582 hrh)
  norm_num only at h ⊢
  exact h

end PseudoPrime.PrimeTestBounds.MillerRabin
