/-
Copyright (c) 2026 Mizar. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mizar
-/

module

public import PseudoPrime.PrimeTestBounds.MillerRabin.FixedShortArcCert
public import PseudoPrime.PrimeTestBounds.MillerRabin.FixedShortMidPrefix53
import all PseudoPrime.PrimeTestBounds.MillerRabin.FixedShortMidRow53

/-! # Moving comparisons on row 53 from knot 1715 through 1725 -/

@[expose] public section

namespace PseudoPrime.PrimeTestBounds.MillerRabin

private theorem point1715 : ArcPoint 1715 (102107619 / 10000) (529755143823 / 100000000) := by
  exact
    arc_point _ _ _ 11 (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel)

private theorem point1716 : ArcPoint 1716 (102617689 / 10000) (532410552531 / 100000000) := by
  exact
    arc_point _ _ _ 11 (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel)

private theorem point1717 : ArcPoint 1717 (20626063 / 2000) (133769817883 / 25000000) := by
  exact
    arc_point _ _ _ 11 (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel)

private theorem point1718 : ArcPoint 1718 (25911377 / 2500) (268880683771 / 50000000) := by
  exact
    arc_point _ _ _ 11 (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel)

private theorem point1719 : ArcPoint 1719 (104163283 / 10000) (270228453807 / 50000000) := by
  exact
    arc_point _ _ _ 11 (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel)

private theorem point1720 : ArcPoint 1720 (26170913 / 2500) (543165959137 / 100000000) := by
  exact
    arc_point _ _ _ 11 (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel)

private theorem point1721 : ArcPoint 1721 (26301657 / 2500) (545888589837 / 100000000) := by
  exact
    arc_point _ _ _ 11 (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel)

private theorem point1722 : ArcPoint 1722 (6608264 / 625) (548624867781 / 100000000) := by
  exact
    arc_point _ _ _ 11 (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel)

private theorem point1723 : ArcPoint 1723 (106260453 / 10000) (275687430687 / 50000000) := by
  exact
    arc_point _ _ _ 11 (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel)

private theorem point1724 : ArcPoint 1724 (106791329 / 10000) (69267329921 / 12500000) := by
  exact
    arc_point _ _ _ 11 (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel)

private theorem point1725 : ArcPoint 1725 (21464973 / 2000) (556916270857 / 100000000) := by
  exact
    arc_point _ _ _ 11 (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel)

private theorem cell1715 (hrh : RiemannHypothesis) :
    MassSpan SignedMassAbove ((102107619 / 10000 : ℚ) : ℝ) ((102617689 / 10000 : ℚ) : ℝ) := by
  exact
    mid_row_53_valid.arc_of_points (by decide +kernel) hrh
      (ShortRow.arc_prefix (mid_53_prefix le_rfl)) point1715 point1716 504 383 0 (by decide)
      (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel)

private theorem cell1716 (hrh : RiemannHypothesis) :
    MassSpan SignedMassAbove ((102617689 / 10000 : ℚ) : ℝ) ((20626063 / 2000 : ℚ) : ℝ) := by
  exact
    mid_row_53_valid.arc_of_points (by decide +kernel) hrh
      (ShortRow.arc_prefix (mid_53_prefix le_rfl)) point1716 point1717 505 382 0 (by decide)
      (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel)

private theorem cell1717 (hrh : RiemannHypothesis) :
    MassSpan SignedMassAbove ((20626063 / 2000 : ℚ) : ℝ) ((25911377 / 2500 : ℚ) : ℝ) := by
  exact
    mid_row_53_valid.arc_of_points (by decide +kernel) hrh
      (ShortRow.arc_prefix (mid_53_prefix le_rfl)) point1717 point1718 506 381 0 (by decide)
      (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel)

private theorem cell1718 (hrh : RiemannHypothesis) :
    MassSpan SignedMassAbove ((25911377 / 2500 : ℚ) : ℝ) ((104163283 / 10000 : ℚ) : ℝ) := by
  exact
    mid_row_53_valid.arc_of_points (by decide +kernel) hrh
      (ShortRow.arc_prefix (mid_53_prefix le_rfl)) point1718 point1719 507 380 0 (by decide)
      (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel)

private theorem cell1719 (hrh : RiemannHypothesis) :
    MassSpan SignedMassAbove ((104163283 / 10000 : ℚ) : ℝ) ((26170913 / 2500 : ℚ) : ℝ) := by
  exact
    mid_row_53_valid.arc_of_points (by decide +kernel) hrh
      (ShortRow.arc_prefix (mid_53_prefix le_rfl)) point1719 point1720 508 379 0 (by decide)
      (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel)

private theorem cell1720 (hrh : RiemannHypothesis) :
    MassSpan SignedMassAbove ((26170913 / 2500 : ℚ) : ℝ) ((26301657 / 2500 : ℚ) : ℝ) := by
  exact
    mid_row_53_valid.arc_of_points (by decide +kernel) hrh
      (ShortRow.arc_prefix (mid_53_prefix le_rfl)) point1720 point1721 509 378 0 (by decide)
      (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel)

private theorem cell1721 (hrh : RiemannHypothesis) :
    MassSpan SignedMassAbove ((26301657 / 2500 : ℚ) : ℝ) ((6608264 / 625 : ℚ) : ℝ) := by
  exact
    mid_row_53_valid.arc_of_points (by decide +kernel) hrh
      (ShortRow.arc_prefix (mid_53_prefix le_rfl)) point1721 point1722 510 377 0 (by decide)
      (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel)

private theorem cell1722 (hrh : RiemannHypothesis) :
    MassSpan SignedMassAbove ((6608264 / 625 : ℚ) : ℝ) ((106260453 / 10000 : ℚ) : ℝ) := by
  exact
    mid_row_53_valid.arc_of_points (by decide +kernel) hrh
      (ShortRow.arc_prefix (mid_53_prefix le_rfl)) point1722 point1723 511 376 0 (by decide)
      (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel)

private theorem cell1723 (hrh : RiemannHypothesis) :
    MassSpan SignedMassAbove ((106260453 / 10000 : ℚ) : ℝ) ((106791329 / 10000 : ℚ) : ℝ) := by
  exact
    mid_row_53_valid.arc_of_points (by decide +kernel) hrh
      (ShortRow.arc_prefix (mid_53_prefix le_rfl)) point1723 point1724 512 375 0 (by decide)
      (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel)

private theorem cell1724 (hrh : RiemannHypothesis) :
    MassSpan SignedMassAbove ((106791329 / 10000 : ℚ) : ℝ) ((21464973 / 2000 : ℚ) : ℝ) := by
  exact
    mid_row_53_valid.arc_of_points (by decide +kernel) hrh
      (ShortRow.arc_prefix (mid_53_prefix le_rfl)) point1724 point1725 513 374 0 (by decide)
      (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel)

/-- The two endpoint tests on each cell of row 53 give the continuous
comparison from 10210.7619 through 10732.4865. The exponential bounds
at the internal knots are shared by both adjacent cells. -/
theorem arc_1715_through_1725 (hrh : RiemannHypothesis) :
    MassSpan SignedMassAbove 10210.7619 10732.4865 := by
  have h := cell1715 hrh
  have h := h.join (cell1716 hrh)
  have h := h.join (cell1717 hrh)
  have h := h.join (cell1718 hrh)
  have h := h.join (cell1719 hrh)
  have h := h.join (cell1720 hrh)
  have h := h.join (cell1721 hrh)
  have h := h.join (cell1722 hrh)
  have h := h.join (cell1723 hrh)
  have h := h.join (cell1724 hrh)
  norm_num only at h ⊢
  exact h

end PseudoPrime.PrimeTestBounds.MillerRabin
