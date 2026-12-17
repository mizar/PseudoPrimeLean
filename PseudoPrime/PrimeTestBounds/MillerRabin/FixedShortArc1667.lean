/-
Copyright (c) 2026 Mizar. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mizar
-/

module

public import PseudoPrime.PrimeTestBounds.MillerRabin.FixedShortArcCert
public import PseudoPrime.PrimeTestBounds.MillerRabin.FixedShortMidPrefix38
import all PseudoPrime.PrimeTestBounds.MillerRabin.FixedShortMidRow38

/-! # Moving comparisons on row 48 from knot 1667 through 1675 -/

@[expose] public section

namespace PseudoPrime.PrimeTestBounds.MillerRabin

private theorem point1667 : ArcPoint 1667 (2009841 / 250) (208360077837 / 50000000) := by
  exact
    arc_point _ _ _ 11 (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel)

private theorem point1668 : ArcPoint 1668 (8079493 / 1000) (418808974147 / 100000000) := by
  exact
    arc_point _ _ _ 11 (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel)

private theorem point1669 : ArcPoint 1669 (81198231 / 10000) (210454131433 / 50000000) := by
  exact
    arc_point _ _ _ 11 (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel)

private theorem point1670 : ArcPoint 1670 (5100222 / 625) (211509037157 / 50000000) := by
  exact
    arc_point _ _ _ 11 (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel)

private theorem point1671 : ArcPoint 1671 (82010903 / 10000) (85027692247 / 20000000) := by
  exact
    arc_point _ _ _ 11 (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel)

private theorem point1672 : ArcPoint 1672 (16484059 / 2000) (2670434229 / 625000) := by
  exact
    arc_point _ _ _ 11 (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel)

private theorem point1673 : ArcPoint 1673 (41415869 / 5000) (107352793451 / 25000000) := by
  exact
    arc_point _ _ _ 11 (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel)

private theorem point1674 : ArcPoint 1674 (83245241 / 10000) (43156360627 / 10000000) := by
  exact
    arc_point _ _ _ 11 (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel)

private theorem point1675 : ArcPoint 1675 (83660817 / 10000) (433726827849 / 100000000) := by
  exact
    arc_point _ _ _ 11 (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel)

private theorem cell1667 (hrh : RiemannHypothesis) :
    MassSpan SignedMassAbove ((2009841 / 250 : ℚ) : ℝ) ((8079493 / 1000 : ℚ) : ℝ) := by
  exact
    mid_row_48_valid.arc_of_points (by decide +kernel) hrh
      (ShortRow.arc_prefix (mid_48_prefix le_rfl)) point1667 point1668 456 431 0 (by decide)
      (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel)

private theorem cell1668 (hrh : RiemannHypothesis) :
    MassSpan SignedMassAbove ((8079493 / 1000 : ℚ) : ℝ) ((81198231 / 10000 : ℚ) : ℝ) := by
  exact
    mid_row_48_valid.arc_of_points (by decide +kernel) hrh
      (ShortRow.arc_prefix (mid_48_prefix le_rfl)) point1668 point1669 457 430 0 (by decide)
      (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel)

private theorem cell1669 (hrh : RiemannHypothesis) :
    MassSpan SignedMassAbove ((81198231 / 10000 : ℚ) : ℝ) ((5100222 / 625 : ℚ) : ℝ) := by
  exact
    mid_row_48_valid.arc_of_points (by decide +kernel) hrh
      (ShortRow.arc_prefix (mid_48_prefix le_rfl)) point1669 point1670 458 429 0 (by decide)
      (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel)

private theorem cell1670 (hrh : RiemannHypothesis) :
    MassSpan SignedMassAbove ((5100222 / 625 : ℚ) : ℝ) ((82010903 / 10000 : ℚ) : ℝ) := by
  exact
    mid_row_48_valid.arc_of_points (by decide +kernel) hrh
      (ShortRow.arc_prefix (mid_48_prefix le_rfl)) point1670 point1671 459 428 0 (by decide)
      (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel)

private theorem cell1671 (hrh : RiemannHypothesis) :
    MassSpan SignedMassAbove ((82010903 / 10000 : ℚ) : ℝ) ((16484059 / 2000 : ℚ) : ℝ) := by
  exact
    mid_row_48_valid.arc_of_points (by decide +kernel) hrh
      (ShortRow.arc_prefix (mid_48_prefix le_rfl)) point1671 point1672 460 427 0 (by decide)
      (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel)

private theorem cell1672 (hrh : RiemannHypothesis) :
    MassSpan SignedMassAbove ((16484059 / 2000 : ℚ) : ℝ) ((41415869 / 5000 : ℚ) : ℝ) := by
  exact
    mid_row_48_valid.arc_of_points (by decide +kernel) hrh
      (ShortRow.arc_prefix (mid_48_prefix le_rfl)) point1672 point1673 461 426 0 (by decide)
      (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel)

private theorem cell1673 (hrh : RiemannHypothesis) :
    MassSpan SignedMassAbove ((41415869 / 5000 : ℚ) : ℝ) ((83245241 / 10000 : ℚ) : ℝ) := by
  exact
    mid_row_48_valid.arc_of_points (by decide +kernel) hrh
      (ShortRow.arc_prefix (mid_48_prefix le_rfl)) point1673 point1674 462 425 0 (by decide)
      (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel)

private theorem cell1674 (hrh : RiemannHypothesis) :
    MassSpan SignedMassAbove ((83245241 / 10000 : ℚ) : ℝ) ((83660817 / 10000 : ℚ) : ℝ) := by
  exact
    mid_row_48_valid.arc_of_points (by decide +kernel) hrh
      (ShortRow.arc_prefix (mid_48_prefix le_rfl)) point1674 point1675 463 424 0 (by decide)
      (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel)

/-- The two endpoint tests on each cell of row 48 give the continuous
comparison from 8039.364 through 8366.0817. The exponential bounds
at the internal knots are shared by both adjacent cells. -/
theorem arc_1667_through_1675 (hrh : RiemannHypothesis) :
    MassSpan SignedMassAbove 8039.364 8366.0817 := by
  have h := cell1667 hrh
  have h := h.join (cell1668 hrh)
  have h := h.join (cell1669 hrh)
  have h := h.join (cell1670 hrh)
  have h := h.join (cell1671 hrh)
  have h := h.join (cell1672 hrh)
  have h := h.join (cell1673 hrh)
  have h := h.join (cell1674 hrh)
  norm_num only at h ⊢
  exact h

end PseudoPrime.PrimeTestBounds.MillerRabin
