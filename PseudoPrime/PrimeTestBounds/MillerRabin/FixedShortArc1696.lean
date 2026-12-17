/-
Copyright (c) 2026 Mizar. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mizar
-/

module

public import PseudoPrime.PrimeTestBounds.MillerRabin.FixedShortArcCert
public import PseudoPrime.PrimeTestBounds.MillerRabin.FixedShortMidPrefix38
import all PseudoPrime.PrimeTestBounds.MillerRabin.FixedShortMidRow38

/-! # Moving comparisons on row 51 from knot 1696 through 1705 -/

@[expose] public section

namespace PseudoPrime.PrimeTestBounds.MillerRabin

private theorem point1696 : ArcPoint 1696 (18577049 / 2000) (60218123711 / 12500000) := by
  exact
    arc_point _ _ _ 11 (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel)

private theorem point1697 : ArcPoint 1697 (93349113 / 10000) (484159746497 / 100000000) := by
  exact
    arc_point _ _ _ 11 (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel)

private theorem point1698 : ArcPoint 1698 (11726913 / 1250) (243293303663 / 50000000) := by
  exact
    arc_point _ _ _ 11 (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel)

private theorem point1699 : ArcPoint 1699 (94283831 / 10000) (97805126569 / 20000000) := by
  exact
    arc_point _ _ _ 11 (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel)

private theorem point1700 : ArcPoint 1700 (5922169 / 625) (49147688403 / 10000000) := by
  exact
    arc_point _ _ _ 11 (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel)

private theorem point1701 : ArcPoint 1701 (95227937 / 10000) (123485105541 / 25000000) := by
  exact
    arc_point _ _ _ 11 (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel)

private theorem point1702 : ArcPoint 1702 (95703541 / 10000) (496416308833 / 100000000) := by
  exact
    arc_point _ _ _ 11 (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel)

private theorem point1703 : ArcPoint 1703 (96181527 / 10000) (31181537871 / 6250000) := by
  exact
    arc_point _ _ _ 11 (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel)

private theorem point1704 : ArcPoint 1704 (24165477 / 2500) (1566891799 / 312500) := by
  exact
    arc_point _ _ _ 11 (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel)

private theorem point1705 : ArcPoint 1705 (12143087 / 1250) (100783736117 / 20000000) := by
  exact
    arc_point _ _ _ 11 (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel)

private theorem cell1696 (hrh : RiemannHypothesis) :
    MassSpan SignedMassAbove ((18577049 / 2000 : ℚ) : ℝ) ((93349113 / 10000 : ℚ) : ℝ) := by
  exact
    mid_row_51_valid.arc_of_points (by decide +kernel) hrh
      (ShortRow.arc_prefix (mid_51_prefix le_rfl)) point1696 point1697 485 402 0 (by decide)
      (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel)

private theorem cell1697 (hrh : RiemannHypothesis) :
    MassSpan SignedMassAbove ((93349113 / 10000 : ℚ) : ℝ) ((11726913 / 1250 : ℚ) : ℝ) := by
  exact
    mid_row_51_valid.arc_of_points (by decide +kernel) hrh
      (ShortRow.arc_prefix (mid_51_prefix le_rfl)) point1697 point1698 486 401 0 (by decide)
      (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel)

private theorem cell1698 (hrh : RiemannHypothesis) :
    MassSpan SignedMassAbove ((11726913 / 1250 : ℚ) : ℝ) ((94283831 / 10000 : ℚ) : ℝ) := by
  exact
    mid_row_51_valid.arc_of_points (by decide +kernel) hrh
      (ShortRow.arc_prefix (mid_51_prefix le_rfl)) point1698 point1699 487 400 0 (by decide)
      (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel)

private theorem cell1699 (hrh : RiemannHypothesis) :
    MassSpan SignedMassAbove ((94283831 / 10000 : ℚ) : ℝ) ((5922169 / 625 : ℚ) : ℝ) := by
  exact
    mid_row_51_valid.arc_of_points (by decide +kernel) hrh
      (ShortRow.arc_prefix (mid_51_prefix le_rfl)) point1699 point1700 488 399 0 (by decide)
      (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel)

private theorem cell1700 (hrh : RiemannHypothesis) :
    MassSpan SignedMassAbove ((5922169 / 625 : ℚ) : ℝ) ((95227937 / 10000 : ℚ) : ℝ) := by
  exact
    mid_row_51_valid.arc_of_points (by decide +kernel) hrh
      (ShortRow.arc_prefix (mid_51_prefix le_rfl)) point1700 point1701 489 398 0 (by decide)
      (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel)

private theorem cell1701 (hrh : RiemannHypothesis) :
    MassSpan SignedMassAbove ((95227937 / 10000 : ℚ) : ℝ) ((95703541 / 10000 : ℚ) : ℝ) := by
  exact
    mid_row_51_valid.arc_of_points (by decide +kernel) hrh
      (ShortRow.arc_prefix (mid_51_prefix le_rfl)) point1701 point1702 490 397 0 (by decide)
      (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel)

private theorem cell1702 (hrh : RiemannHypothesis) :
    MassSpan SignedMassAbove ((95703541 / 10000 : ℚ) : ℝ) ((96181527 / 10000 : ℚ) : ℝ) := by
  exact
    mid_row_51_valid.arc_of_points (by decide +kernel) hrh
      (ShortRow.arc_prefix (mid_51_prefix le_rfl)) point1702 point1703 491 396 0 (by decide)
      (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel)

private theorem cell1703 (hrh : RiemannHypothesis) :
    MassSpan SignedMassAbove ((96181527 / 10000 : ℚ) : ℝ) ((24165477 / 2500 : ℚ) : ℝ) := by
  exact
    mid_row_51_valid.arc_of_points (by decide +kernel) hrh
      (ShortRow.arc_prefix (mid_51_prefix le_rfl)) point1703 point1704 492 395 0 (by decide)
      (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel)

private theorem cell1704 (hrh : RiemannHypothesis) :
    MassSpan SignedMassAbove ((24165477 / 2500 : ℚ) : ℝ) ((12143087 / 1250 : ℚ) : ℝ) := by
  exact
    mid_row_51_valid.arc_of_points (by decide +kernel) hrh
      (ShortRow.arc_prefix (mid_51_prefix le_rfl)) point1704 point1705 493 394 0 (by decide)
      (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel)

/-- The two endpoint tests on each cell of row 51 give the continuous
comparison from 9288.5245 through 9714.4696. The exponential bounds
at the internal knots are shared by both adjacent cells. -/
theorem arc_1696_through_1705 (hrh : RiemannHypothesis) :
    MassSpan SignedMassAbove 9288.5245 9714.4696 := by
  have h := cell1696 hrh
  have h := h.join (cell1697 hrh)
  have h := h.join (cell1698 hrh)
  have h := h.join (cell1699 hrh)
  have h := h.join (cell1700 hrh)
  have h := h.join (cell1701 hrh)
  have h := h.join (cell1702 hrh)
  have h := h.join (cell1703 hrh)
  have h := h.join (cell1704 hrh)
  norm_num only at h ⊢
  exact h

end PseudoPrime.PrimeTestBounds.MillerRabin
