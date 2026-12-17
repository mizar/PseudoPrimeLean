/-
Copyright (c) 2026 Mizar. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mizar
-/

module

public import PseudoPrime.PrimeTestBounds.MillerRabin.FixedShortArcCert
public import PseudoPrime.PrimeTestBounds.MillerRabin.FixedShortMidPrefix70
import all PseudoPrime.PrimeTestBounds.MillerRabin.FixedShortMidRow70

/-! # Moving comparisons on row 73 from knot 1603 through 1609 -/

@[expose] public section

namespace PseudoPrime.PrimeTestBounds.MillerRabin

private theorem point1603 : ArcPoint 1603 (467739 / 80) (75650234943 / 25000000) := by
  exact
    arc_point _ _ _ 10 (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel)

private theorem point1604 : ArcPoint 1604 (29379421 / 5000) (60823546659 / 20000000) := by
  exact
    arc_point _ _ _ 10 (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel)

private theorem point1605 : ArcPoint 1605 (59051769 / 10000) (305642129777 / 100000000) := by
  exact
    arc_point _ _ _ 10 (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel)

private theorem point1606 : ArcPoint 1606 (59346163 / 10000) (9599192729 / 3125000) := by
  exact
    arc_point _ _ _ 10 (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel)

private theorem point1607 : ArcPoint 1607 (59642031 / 10000) (308713884249 / 100000000) := by
  exact
    arc_point _ _ _ 10 (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel)

private theorem point1608 : ArcPoint 1608 (59939381 / 10000) (310261319033 / 100000000) := by
  exact
    arc_point _ _ _ 10 (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel)

private theorem point1609 : ArcPoint 1609 (3011911 / 500) (311816510367 / 100000000) := by
  exact
    arc_point _ _ _ 10 (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel)

private theorem cell1603 (hrh : RiemannHypothesis) :
    MassSpan SignedMassAbove ((467739 / 80 : ℚ) : ℝ) ((29379421 / 5000 : ℚ) : ℝ) := by
  exact
    mid_row_73_valid.arc_of_points (by decide +kernel) hrh
      (ShortRow.arc_prefix (mid_73_prefix le_rfl)) point1603 point1604 392 495 0 (by decide)
      (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel)

private theorem cell1604 (hrh : RiemannHypothesis) :
    MassSpan SignedMassAbove ((29379421 / 5000 : ℚ) : ℝ) ((59051769 / 10000 : ℚ) : ℝ) := by
  exact
    mid_row_73_valid.arc_of_points (by decide +kernel) hrh
      (ShortRow.arc_prefix (mid_73_prefix le_rfl)) point1604 point1605 393 494 0 (by decide)
      (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel)

private theorem cell1605 (hrh : RiemannHypothesis) :
    MassSpan SignedMassAbove ((59051769 / 10000 : ℚ) : ℝ) ((59346163 / 10000 : ℚ) : ℝ) := by
  exact
    mid_row_73_valid.arc_of_points (by decide +kernel) hrh
      (ShortRow.arc_prefix (mid_73_prefix le_rfl)) point1605 point1606 394 493 0 (by decide)
      (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel)

private theorem cell1606 (hrh : RiemannHypothesis) :
    MassSpan SignedMassAbove ((59346163 / 10000 : ℚ) : ℝ) ((59642031 / 10000 : ℚ) : ℝ) := by
  exact
    mid_row_73_valid.arc_of_points (by decide +kernel) hrh
      (ShortRow.arc_prefix (mid_73_prefix le_rfl)) point1606 point1607 395 492 0 (by decide)
      (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel)

private theorem cell1607 (hrh : RiemannHypothesis) :
    MassSpan SignedMassAbove ((59642031 / 10000 : ℚ) : ℝ) ((59939381 / 10000 : ℚ) : ℝ) := by
  exact
    mid_row_73_valid.arc_of_points (by decide +kernel) hrh
      (ShortRow.arc_prefix (mid_73_prefix le_rfl)) point1607 point1608 396 491 0 (by decide)
      (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel)

private theorem cell1608 (hrh : RiemannHypothesis) :
    MassSpan SignedMassAbove ((59939381 / 10000 : ℚ) : ℝ) ((3011911 / 500 : ℚ) : ℝ) := by
  exact
    mid_row_73_valid.arc_of_points (by decide +kernel) hrh
      (ShortRow.arc_prefix (mid_73_prefix le_rfl)) point1608 point1609 397 490 0 (by decide)
      (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel)

/-- The two endpoint tests on each cell of row 73 give the continuous
comparison from 5846.7375 through 6023.822. The exponential bounds
at the internal knots are shared by both adjacent cells. -/
theorem arc_1603_through_1609 (hrh : RiemannHypothesis) :
    MassSpan SignedMassAbove 5846.7375 6023.822 := by
  have h := cell1603 hrh
  have h := h.join (cell1604 hrh)
  have h := h.join (cell1605 hrh)
  have h := h.join (cell1606 hrh)
  have h := h.join (cell1607 hrh)
  have h := h.join (cell1608 hrh)
  norm_num only at h ⊢
  exact h

end PseudoPrime.PrimeTestBounds.MillerRabin
