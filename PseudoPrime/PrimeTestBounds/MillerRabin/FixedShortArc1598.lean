/-
Copyright (c) 2026 Mizar. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mizar
-/

module

public import PseudoPrime.PrimeTestBounds.MillerRabin.FixedShortArcCert
public import PseudoPrime.PrimeTestBounds.MillerRabin.FixedShortMidPrefix38
import all PseudoPrime.PrimeTestBounds.MillerRabin.FixedShortMidRow38

/-! # Moving comparisons on row 41 from knot 1598 through 1603 -/

@[expose] public section

namespace PseudoPrime.PrimeTestBounds.MillerRabin

private theorem point1598 : ArcPoint 1598 (28515841 / 5000) (295129695949 / 100000000) := by
  exact
    arc_point _ _ _ 10 (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel)

private theorem point1599 : ArcPoint 1599 (57315959 / 10000) (148304519853 / 50000000) := by
  exact
    arc_point _ _ _ 10 (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel)

private theorem point1600 : ArcPoint 1600 (57601659 / 10000) (59619159741 / 20000000) := by
  exact
    arc_point _ _ _ 10 (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel)

private theorem point1601 : ArcPoint 1601 (57888791 / 10000) (149795005057 / 50000000) := by
  exact
    arc_point _ _ _ 10 (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel)

private theorem point1602 : ArcPoint 1602 (727217 / 125) (301091711289 / 100000000) := by
  exact
    arc_point _ _ _ 10 (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel)

private theorem point1603 : ArcPoint 1603 (467739 / 80) (75650234943 / 25000000) := by
  exact
    arc_point _ _ _ 10 (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel)

private theorem cell1598 (hrh : RiemannHypothesis) :
    MassSpan SignedMassAbove ((28515841 / 5000 : ℚ) : ℝ) ((57315959 / 10000 : ℚ) : ℝ) := by
  exact
    mid_row_41_valid.arc_of_points (by decide +kernel) hrh
      (ShortRow.arc_prefix (mid_41_prefix le_rfl)) point1598 point1599 387 500 0 (by decide)
      (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel)

private theorem cell1599 (hrh : RiemannHypothesis) :
    MassSpan SignedMassAbove ((57315959 / 10000 : ℚ) : ℝ) ((57601659 / 10000 : ℚ) : ℝ) := by
  exact
    mid_row_41_valid.arc_of_points (by decide +kernel) hrh
      (ShortRow.arc_prefix (mid_41_prefix le_rfl)) point1599 point1600 388 499 0 (by decide)
      (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel)

private theorem cell1600 (hrh : RiemannHypothesis) :
    MassSpan SignedMassAbove ((57601659 / 10000 : ℚ) : ℝ) ((57888791 / 10000 : ℚ) : ℝ) := by
  exact
    mid_row_41_valid.arc_of_points (by decide +kernel) hrh
      (ShortRow.arc_prefix (mid_41_prefix le_rfl)) point1600 point1601 389 498 0 (by decide)
      (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel)

private theorem cell1601 (hrh : RiemannHypothesis) :
    MassSpan SignedMassAbove ((57888791 / 10000 : ℚ) : ℝ) ((727217 / 125 : ℚ) : ℝ) := by
  exact
    mid_row_41_valid.arc_of_points (by decide +kernel) hrh
      (ShortRow.arc_prefix (mid_41_prefix le_rfl)) point1601 point1602 390 497 0 (by decide)
      (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel)

private theorem cell1602 (hrh : RiemannHypothesis) :
    MassSpan SignedMassAbove ((727217 / 125 : ℚ) : ℝ) ((467739 / 80 : ℚ) : ℝ) := by
  exact
    mid_row_41_valid.arc_of_points (by decide +kernel) hrh
      (ShortRow.arc_prefix (mid_41_prefix le_rfl)) point1602 point1603 391 496 0 (by decide)
      (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel)

/-- The two endpoint tests on each cell of row 41 give the continuous
comparison from 5703.1682 through 5846.7375. The exponential bounds
at the internal knots are shared by both adjacent cells. -/
theorem arc_1598_through_1603 (hrh : RiemannHypothesis) :
    MassSpan SignedMassAbove 5703.1682 5846.7375 := by
  have h := cell1598 hrh
  have h := h.join (cell1599 hrh)
  have h := h.join (cell1600 hrh)
  have h := h.join (cell1601 hrh)
  have h := h.join (cell1602 hrh)
  norm_num only at h ⊢
  exact h

end PseudoPrime.PrimeTestBounds.MillerRabin
