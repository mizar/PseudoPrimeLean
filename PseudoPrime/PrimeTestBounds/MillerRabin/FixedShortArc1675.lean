/-
Copyright (c) 2026 Mizar. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mizar
-/

module

public import PseudoPrime.PrimeTestBounds.MillerRabin.FixedShortArcCert
public import PseudoPrime.PrimeTestBounds.MillerRabin.FixedShortMidPrefix38
import all PseudoPrime.PrimeTestBounds.MillerRabin.FixedShortMidRow38

/-! # Moving comparisons on row 49 from knot 1675 through 1685 -/

@[expose] public section

namespace PseudoPrime.PrimeTestBounds.MillerRabin

private theorem point1675 : ArcPoint 1675 (83660817 / 10000) (433726827849 / 100000000) := by
  exact
    arc_point _ _ _ 11 (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel)

private theorem point1676 : ArcPoint 1676 (84078473 / 10000) (435900892621 / 100000000) := by
  exact
    arc_point _ _ _ 11 (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel)

private theorem point1677 : ArcPoint 1677 (84498223 / 10000) (219042927469 / 50000000) := by
  exact
    arc_point _ _ _ 11 (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel)

private theorem point1678 : ArcPoint 1678 (42460037 / 5000) (27517610589 / 6250000) := by
  exact
    arc_point _ _ _ 11 (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel)

private theorem point1679 : ArcPoint 1679 (85344039 / 10000) (442488690977 / 100000000) := by
  exact
    arc_point _ _ _ 11 (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel)

private theorem point1680 : ArcPoint 1680 (5360633 / 625) (44470667477 / 10000000) := by
  exact
    arc_point _ _ _ 11 (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel)

private theorem point1681 : ArcPoint 1681 (5387397 / 625) (223467888127 / 50000000) := by
  exact
    arc_point _ _ _ 11 (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel)

private theorem point1682 : ArcPoint 1682 (1082859 / 125) (89835210231 / 20000000) := by
  exact
    arc_point _ _ _ 11 (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel)

private theorem point1683 : ArcPoint 1683 (17412249 / 2000) (451427555481 / 100000000) := by
  exact
    arc_point _ _ _ 11 (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel)

private theorem point1684 : ArcPoint 1684 (5468496 / 625) (5671129319 / 1250000) := by
  exact
    arc_point _ _ _ 11 (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel)

private theorem point1685 : ArcPoint 1685 (17586561 / 2000) (5699555973 / 1250000) := by
  exact
    arc_point _ _ _ 11 (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel)

private theorem cell1675 (hrh : RiemannHypothesis) :
    MassSpan SignedMassAbove ((83660817 / 10000 : ℚ) : ℝ) ((84078473 / 10000 : ℚ) : ℝ) := by
  exact
    mid_row_49_valid.arc_of_points (by decide +kernel) hrh
      (ShortRow.arc_prefix (mid_49_prefix le_rfl)) point1675 point1676 464 423 0 (by decide)
      (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel)

private theorem cell1676 (hrh : RiemannHypothesis) :
    MassSpan SignedMassAbove ((84078473 / 10000 : ℚ) : ℝ) ((84498223 / 10000 : ℚ) : ℝ) := by
  exact
    mid_row_49_valid.arc_of_points (by decide +kernel) hrh
      (ShortRow.arc_prefix (mid_49_prefix le_rfl)) point1676 point1677 465 422 0 (by decide)
      (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel)

private theorem cell1677 (hrh : RiemannHypothesis) :
    MassSpan SignedMassAbove ((84498223 / 10000 : ℚ) : ℝ) ((42460037 / 5000 : ℚ) : ℝ) := by
  exact
    mid_row_49_valid.arc_of_points (by decide +kernel) hrh
      (ShortRow.arc_prefix (mid_49_prefix le_rfl)) point1677 point1678 466 421 0 (by decide)
      (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel)

private theorem cell1678 (hrh : RiemannHypothesis) :
    MassSpan SignedMassAbove ((42460037 / 5000 : ℚ) : ℝ) ((85344039 / 10000 : ℚ) : ℝ) := by
  exact
    mid_row_49_valid.arc_of_points (by decide +kernel) hrh
      (ShortRow.arc_prefix (mid_49_prefix le_rfl)) point1678 point1679 467 420 0 (by decide)
      (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel)

private theorem cell1679 (hrh : RiemannHypothesis) :
    MassSpan SignedMassAbove ((85344039 / 10000 : ℚ) : ℝ) ((5360633 / 625 : ℚ) : ℝ) := by
  exact
    mid_row_49_valid.arc_of_points (by decide +kernel) hrh
      (ShortRow.arc_prefix (mid_49_prefix le_rfl)) point1679 point1680 468 419 0 (by decide)
      (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel)

private theorem cell1680 (hrh : RiemannHypothesis) :
    MassSpan SignedMassAbove ((5360633 / 625 : ℚ) : ℝ) ((5387397 / 625 : ℚ) : ℝ) := by
  exact
    mid_row_49_valid.arc_of_points (by decide +kernel) hrh
      (ShortRow.arc_prefix (mid_49_prefix le_rfl)) point1680 point1681 469 418 0 (by decide)
      (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel)

private theorem cell1681 (hrh : RiemannHypothesis) :
    MassSpan SignedMassAbove ((5387397 / 625 : ℚ) : ℝ) ((1082859 / 125 : ℚ) : ℝ) := by
  exact
    mid_row_49_valid.arc_of_points (by decide +kernel) hrh
      (ShortRow.arc_prefix (mid_49_prefix le_rfl)) point1681 point1682 470 417 0 (by decide)
      (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel)

private theorem cell1682 (hrh : RiemannHypothesis) :
    MassSpan SignedMassAbove ((1082859 / 125 : ℚ) : ℝ) ((17412249 / 2000 : ℚ) : ℝ) := by
  exact
    mid_row_49_valid.arc_of_points (by decide +kernel) hrh
      (ShortRow.arc_prefix (mid_49_prefix le_rfl)) point1682 point1683 471 416 0 (by decide)
      (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel)

private theorem cell1683 (hrh : RiemannHypothesis) :
    MassSpan SignedMassAbove ((17412249 / 2000 : ℚ) : ℝ) ((5468496 / 625 : ℚ) : ℝ) := by
  exact
    mid_row_49_valid.arc_of_points (by decide +kernel) hrh
      (ShortRow.arc_prefix (mid_49_prefix le_rfl)) point1683 point1684 472 415 0 (by decide)
      (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel)

private theorem cell1684 (hrh : RiemannHypothesis) :
    MassSpan SignedMassAbove ((5468496 / 625 : ℚ) : ℝ) ((17586561 / 2000 : ℚ) : ℝ) := by
  exact
    mid_row_49_valid.arc_of_points (by decide +kernel) hrh
      (ShortRow.arc_prefix (mid_49_prefix le_rfl)) point1684 point1685 473 414 0 (by decide)
      (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel)

/-- The two endpoint tests on each cell of row 49 give the continuous
comparison from 8366.0817 through 8793.2805. The exponential bounds
at the internal knots are shared by both adjacent cells. -/
theorem arc_1675_through_1685 (hrh : RiemannHypothesis) :
    MassSpan SignedMassAbove 8366.0817 8793.2805 := by
  have h := cell1675 hrh
  have h := h.join (cell1676 hrh)
  have h := h.join (cell1677 hrh)
  have h := h.join (cell1678 hrh)
  have h := h.join (cell1679 hrh)
  have h := h.join (cell1680 hrh)
  have h := h.join (cell1681 hrh)
  have h := h.join (cell1682 hrh)
  have h := h.join (cell1683 hrh)
  have h := h.join (cell1684 hrh)
  norm_num only at h ⊢
  exact h

end PseudoPrime.PrimeTestBounds.MillerRabin
