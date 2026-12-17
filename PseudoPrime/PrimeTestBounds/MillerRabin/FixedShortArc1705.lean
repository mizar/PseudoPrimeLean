/-
Copyright (c) 2026 Mizar. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mizar
-/

module

public import PseudoPrime.PrimeTestBounds.MillerRabin.FixedShortArcCert
public import PseudoPrime.PrimeTestBounds.MillerRabin.FixedShortMidPrefix38
import all PseudoPrime.PrimeTestBounds.MillerRabin.FixedShortMidRow38

/-! # Moving comparisons on row 52 from knot 1705 through 1715 -/

@[expose] public section

namespace PseudoPrime.PrimeTestBounds.MillerRabin

private theorem point1705 : ArcPoint 1705 (12143087 / 1250) (100783736117 / 20000000) := by
  exact
    arc_point _ _ _ 11 (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel)

private theorem point1706 : ArcPoint 1706 (48814951 / 5000) (253222291741 / 50000000) := by
  exact
    arc_point _ _ _ 11 (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel)

private theorem point1707 : ArcPoint 1707 (98117539 / 10000) (508983147521 / 100000000) := by
  exact
    arc_point _ _ _ 11 (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel)

private theorem point1708 : ArcPoint 1708 (98607619 / 10000) (102306887233 / 20000000) := by
  exact
    arc_point _ _ _ 11 (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel)

private theorem point1709 : ArcPoint 1709 (49550077 / 5000) (514098513197 / 100000000) := by
  exact
    arc_point _ _ _ 11 (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel)

private theorem point1710 : ArcPoint 1710 (99595157 / 10000) (258337721359 / 50000000) := by
  exact
    arc_point _ _ _ 11 (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel)

private theorem point1711 : ArcPoint 1711 (1251158 / 125) (8113520143 / 1562500) := by
  exact
    arc_point _ _ _ 11 (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel)

private theorem point1712 : ArcPoint 1712 (20118523 / 2000) (260934058623 / 50000000) := by
  exact
    arc_point _ _ _ 11 (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel)

private theorem point1713 : ArcPoint 1713 (20219019 / 2000) (524483992069 / 100000000) := by
  exact
    arc_point _ _ _ 11 (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel)

private theorem point1714 : ArcPoint 1714 (25400023 / 2500) (26355648951 / 5000000) := by
  exact
    arc_point _ _ _ 11 (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel)

private theorem point1715 : ArcPoint 1715 (102107619 / 10000) (529755143823 / 100000000) := by
  exact
    arc_point _ _ _ 11 (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel)

private theorem cell1705 (hrh : RiemannHypothesis) :
    MassSpan SignedMassAbove ((12143087 / 1250 : ℚ) : ℝ) ((48814951 / 5000 : ℚ) : ℝ) := by
  exact
    mid_row_52_valid.arc_of_points (by decide +kernel) hrh
      (ShortRow.arc_prefix (mid_52_prefix le_rfl)) point1705 point1706 494 393 0 (by decide)
      (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel)

private theorem cell1706 (hrh : RiemannHypothesis) :
    MassSpan SignedMassAbove ((48814951 / 5000 : ℚ) : ℝ) ((98117539 / 10000 : ℚ) : ℝ) := by
  exact
    mid_row_52_valid.arc_of_points (by decide +kernel) hrh
      (ShortRow.arc_prefix (mid_52_prefix le_rfl)) point1706 point1707 495 392 0 (by decide)
      (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel)

private theorem cell1707 (hrh : RiemannHypothesis) :
    MassSpan SignedMassAbove ((98117539 / 10000 : ℚ) : ℝ) ((98607619 / 10000 : ℚ) : ℝ) := by
  exact
    mid_row_52_valid.arc_of_points (by decide +kernel) hrh
      (ShortRow.arc_prefix (mid_52_prefix le_rfl)) point1707 point1708 496 391 0 (by decide)
      (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel)

private theorem cell1708 (hrh : RiemannHypothesis) :
    MassSpan SignedMassAbove ((98607619 / 10000 : ℚ) : ℝ) ((49550077 / 5000 : ℚ) : ℝ) := by
  exact
    mid_row_52_valid.arc_of_points (by decide +kernel) hrh
      (ShortRow.arc_prefix (mid_52_prefix le_rfl)) point1708 point1709 497 390 0 (by decide)
      (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel)

private theorem cell1709 (hrh : RiemannHypothesis) :
    MassSpan SignedMassAbove ((49550077 / 5000 : ℚ) : ℝ) ((99595157 / 10000 : ℚ) : ℝ) := by
  exact
    mid_row_52_valid.arc_of_points (by decide +kernel) hrh
      (ShortRow.arc_prefix (mid_52_prefix le_rfl)) point1709 point1710 498 389 0 (by decide)
      (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel)

private theorem cell1710 (hrh : RiemannHypothesis) :
    MassSpan SignedMassAbove ((99595157 / 10000 : ℚ) : ℝ) ((1251158 / 125 : ℚ) : ℝ) := by
  exact
    mid_row_52_valid.arc_of_points (by decide +kernel) hrh
      (ShortRow.arc_prefix (mid_52_prefix le_rfl)) point1710 point1711 499 388 0 (by decide)
      (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel)

private theorem cell1711 (hrh : RiemannHypothesis) :
    MassSpan SignedMassAbove ((1251158 / 125 : ℚ) : ℝ) ((20118523 / 2000 : ℚ) : ℝ) := by
  exact
    mid_row_52_valid.arc_of_points (by decide +kernel) hrh
      (ShortRow.arc_prefix (mid_52_prefix le_rfl)) point1711 point1712 500 387 0 (by decide)
      (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel)

private theorem cell1712 (hrh : RiemannHypothesis) :
    MassSpan SignedMassAbove ((20118523 / 2000 : ℚ) : ℝ) ((20219019 / 2000 : ℚ) : ℝ) := by
  exact
    mid_row_52_valid.arc_of_points (by decide +kernel) hrh
      (ShortRow.arc_prefix (mid_52_prefix le_rfl)) point1712 point1713 501 386 0 (by decide)
      (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel)

private theorem cell1713 (hrh : RiemannHypothesis) :
    MassSpan SignedMassAbove ((20219019 / 2000 : ℚ) : ℝ) ((25400023 / 2500 : ℚ) : ℝ) := by
  exact
    mid_row_52_valid.arc_of_points (by decide +kernel) hrh
      (ShortRow.arc_prefix (mid_52_prefix le_rfl)) point1713 point1714 502 385 0 (by decide)
      (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel)

private theorem cell1714 (hrh : RiemannHypothesis) :
    MassSpan SignedMassAbove ((25400023 / 2500 : ℚ) : ℝ) ((102107619 / 10000 : ℚ) : ℝ) := by
  exact
    mid_row_52_valid.arc_of_points (by decide +kernel) hrh
      (ShortRow.arc_prefix (mid_52_prefix le_rfl)) point1714 point1715 503 384 0 (by decide)
      (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel)

/-- The two endpoint tests on each cell of row 52 give the continuous
comparison from 9714.4696 through 10210.7619. The exponential bounds
at the internal knots are shared by both adjacent cells. -/
theorem arc_1705_through_1715 (hrh : RiemannHypothesis) :
    MassSpan SignedMassAbove 9714.4696 10210.7619 := by
  have h := cell1705 hrh
  have h := h.join (cell1706 hrh)
  have h := h.join (cell1707 hrh)
  have h := h.join (cell1708 hrh)
  have h := h.join (cell1709 hrh)
  have h := h.join (cell1710 hrh)
  have h := h.join (cell1711 hrh)
  have h := h.join (cell1712 hrh)
  have h := h.join (cell1713 hrh)
  have h := h.join (cell1714 hrh)
  norm_num only at h ⊢
  exact h

end PseudoPrime.PrimeTestBounds.MillerRabin
