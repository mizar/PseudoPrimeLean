/-
Copyright (c) 2026 Mizar. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mizar
-/

module

public import PseudoPrime.PrimeTestBounds.MillerRabin.FixedShortArcCert
public import PseudoPrime.PrimeTestBounds.MillerRabin.FixedShortMidPrefix38
import all PseudoPrime.PrimeTestBounds.MillerRabin.FixedShortMidRow38

/-! # Moving comparisons on row 50 from knot 1685 through 1696 -/

@[expose] public section

namespace PseudoPrime.PrimeTestBounds.MillerRabin

private theorem point1685 : ArcPoint 1685 (17586561 / 2000) (5699555973 / 1250000) := by
  exact
    arc_point _ _ _ 11 (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel)

private theorem point1686 : ArcPoint 1686 (44185931 / 5000) (458250009297 / 100000000) := by
  exact
    arc_point _ _ _ 11 (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel)

private theorem point1687 : ArcPoint 1687 (88813119 / 10000) (460546997027 / 100000000) := by
  exact
    arc_point _ _ _ 11 (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel)

private theorem point1688 : ArcPoint 1688 (89256587 / 10000) (57856937307 / 12500000) := by
  exact
    arc_point _ _ _ 11 (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel)

private theorem point1689 : ArcPoint 1689 (22425569 / 2500) (465175571297 / 100000000) := by
  exact
    arc_point _ _ _ 11 (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel)

private theorem point1690 : ArcPoint 1690 (90150197 / 10000) (29219204597 / 6250000) := by
  exact
    arc_point _ _ _ 11 (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel)

private theorem point1691 : ArcPoint 1691 (90600363 / 10000) (58731332939 / 12500000) := by
  exact
    arc_point _ _ _ 11 (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel)

private theorem point1692 : ArcPoint 1692 (5690799 / 625) (118051449941 / 25000000) := by
  exact
    arc_point _ _ _ 11 (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel)

private theorem point1693 : ArcPoint 1693 (91507471 / 10000) (94914548237 / 20000000) := by
  exact
    arc_point _ _ _ 11 (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel)

private theorem point1694 : ArcPoint 1694 (22991109 / 2500) (9539030939 / 2000000) := by
  exact
    arc_point _ _ _ 11 (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel)

private theorem point1695 : ArcPoint 1695 (9242369 / 1000) (29958892283 / 6250000) := by
  exact
    arc_point _ _ _ 11 (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel)

private theorem point1696 : ArcPoint 1696 (18577049 / 2000) (60218123711 / 12500000) := by
  exact
    arc_point _ _ _ 11 (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel)

private theorem cell1685 (hrh : RiemannHypothesis) :
    MassSpan SignedMassAbove ((17586561 / 2000 : ℚ) : ℝ) ((44185931 / 5000 : ℚ) : ℝ) := by
  exact
    mid_row_50_valid.arc_of_points (by decide +kernel) hrh
      (ShortRow.arc_prefix (mid_50_prefix le_rfl)) point1685 point1686 474 413 0 (by decide)
      (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel)

private theorem cell1686 (hrh : RiemannHypothesis) :
    MassSpan SignedMassAbove ((44185931 / 5000 : ℚ) : ℝ) ((88813119 / 10000 : ℚ) : ℝ) := by
  exact
    mid_row_50_valid.arc_of_points (by decide +kernel) hrh
      (ShortRow.arc_prefix (mid_50_prefix le_rfl)) point1686 point1687 475 412 0 (by decide)
      (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel)

private theorem cell1687 (hrh : RiemannHypothesis) :
    MassSpan SignedMassAbove ((88813119 / 10000 : ℚ) : ℝ) ((89256587 / 10000 : ℚ) : ℝ) := by
  exact
    mid_row_50_valid.arc_of_points (by decide +kernel) hrh
      (ShortRow.arc_prefix (mid_50_prefix le_rfl)) point1687 point1688 476 411 0 (by decide)
      (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel)

private theorem cell1688 (hrh : RiemannHypothesis) :
    MassSpan SignedMassAbove ((89256587 / 10000 : ℚ) : ℝ) ((22425569 / 2500 : ℚ) : ℝ) := by
  exact
    mid_row_50_valid.arc_of_points (by decide +kernel) hrh
      (ShortRow.arc_prefix (mid_50_prefix le_rfl)) point1688 point1689 477 410 0 (by decide)
      (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel)

private theorem cell1689 (hrh : RiemannHypothesis) :
    MassSpan SignedMassAbove ((22425569 / 2500 : ℚ) : ℝ) ((90150197 / 10000 : ℚ) : ℝ) := by
  exact
    mid_row_50_valid.arc_of_points (by decide +kernel) hrh
      (ShortRow.arc_prefix (mid_50_prefix le_rfl)) point1689 point1690 478 409 0 (by decide)
      (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel)

private theorem cell1690 (hrh : RiemannHypothesis) :
    MassSpan SignedMassAbove ((90150197 / 10000 : ℚ) : ℝ) ((90600363 / 10000 : ℚ) : ℝ) := by
  exact
    mid_row_50_valid.arc_of_points (by decide +kernel) hrh
      (ShortRow.arc_prefix (mid_50_prefix le_rfl)) point1690 point1691 479 408 0 (by decide)
      (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel)

private theorem cell1691 (hrh : RiemannHypothesis) :
    MassSpan SignedMassAbove ((90600363 / 10000 : ℚ) : ℝ) ((5690799 / 625 : ℚ) : ℝ) := by
  exact
    mid_row_50_valid.arc_of_points (by decide +kernel) hrh
      (ShortRow.arc_prefix (mid_50_prefix le_rfl)) point1691 point1692 480 407 0 (by decide)
      (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel)

private theorem cell1692 (hrh : RiemannHypothesis) :
    MassSpan SignedMassAbove ((5690799 / 625 : ℚ) : ℝ) ((91507471 / 10000 : ℚ) : ℝ) := by
  exact
    mid_row_50_valid.arc_of_points (by decide +kernel) hrh
      (ShortRow.arc_prefix (mid_50_prefix le_rfl)) point1692 point1693 481 406 0 (by decide)
      (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel)

private theorem cell1693 (hrh : RiemannHypothesis) :
    MassSpan SignedMassAbove ((91507471 / 10000 : ℚ) : ℝ) ((22991109 / 2500 : ℚ) : ℝ) := by
  exact
    mid_row_50_valid.arc_of_points (by decide +kernel) hrh
      (ShortRow.arc_prefix (mid_50_prefix le_rfl)) point1693 point1694 482 405 0 (by decide)
      (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel)

private theorem cell1694 (hrh : RiemannHypothesis) :
    MassSpan SignedMassAbove ((22991109 / 2500 : ℚ) : ℝ) ((9242369 / 1000 : ℚ) : ℝ) := by
  exact
    mid_row_50_valid.arc_of_points (by decide +kernel) hrh
      (ShortRow.arc_prefix (mid_50_prefix le_rfl)) point1694 point1695 483 404 0 (by decide)
      (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel)

private theorem cell1695 (hrh : RiemannHypothesis) :
    MassSpan SignedMassAbove ((9242369 / 1000 : ℚ) : ℝ) ((18577049 / 2000 : ℚ) : ℝ) := by
  exact
    mid_row_50_valid.arc_of_points (by decide +kernel) hrh
      (ShortRow.arc_prefix (mid_50_prefix le_rfl)) point1695 point1696 484 403 0 (by decide)
      (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel)

/-- The two endpoint tests on each cell of row 50 give the continuous
comparison from 8793.2805 through 9288.5245. The exponential bounds
at the internal knots are shared by both adjacent cells. -/
theorem arc_1685_through_1696 (hrh : RiemannHypothesis) :
    MassSpan SignedMassAbove 8793.2805 9288.5245 := by
  have h := cell1685 hrh
  have h := h.join (cell1686 hrh)
  have h := h.join (cell1687 hrh)
  have h := h.join (cell1688 hrh)
  have h := h.join (cell1689 hrh)
  have h := h.join (cell1690 hrh)
  have h := h.join (cell1691 hrh)
  have h := h.join (cell1692 hrh)
  have h := h.join (cell1693 hrh)
  have h := h.join (cell1694 hrh)
  have h := h.join (cell1695 hrh)
  norm_num only at h ⊢
  exact h

end PseudoPrime.PrimeTestBounds.MillerRabin
