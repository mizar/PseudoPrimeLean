/-
Copyright (c) 2026 Mizar. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mizar
-/

module

public import PseudoPrime.PrimeTestBounds.MillerRabin.FixedShortArcCert
public import PseudoPrime.PrimeTestBounds.MillerRabin.FixedShortMidPrefix70
import all PseudoPrime.PrimeTestBounds.MillerRabin.FixedShortMidRow70

/-! # Moving comparisons on row 72 from knot 1593 through 1598 -/

@[expose] public section

namespace PseudoPrime.PrimeTestBounds.MillerRabin

private theorem point1593 : ArcPoint 1593 (13907851 / 2500) (287842917793 / 100000000) := by
  exact
    arc_point _ _ _ 10 (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel)

private theorem point1594 : ArcPoint 1594 (55908669 / 10000) (289285736423 / 100000000) := by
  exact
    arc_point _ _ _ 10 (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel)

private theorem point1595 : ArcPoint 1595 (28093661 / 5000) (290735787211 / 100000000) := by
  exact
    arc_point _ _ _ 10 (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel)

private theorem point1596 : ArcPoint 1596 (5646737 / 1000) (292193106409 / 100000000) := by
  exact
    arc_point _ _ _ 10 (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel)

private theorem point1597 : ArcPoint 1597 (56748821 / 10000) (293657730449 / 100000000) := by
  exact
    arc_point _ _ _ 10 (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel)

private theorem point1598 : ArcPoint 1598 (28515841 / 5000) (295129695949 / 100000000) := by
  exact
    arc_point _ _ _ 10 (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel)

private theorem cell1593 (hrh : RiemannHypothesis) :
    MassSpan SignedMassAbove ((13907851 / 2500 : ℚ) : ℝ) ((55908669 / 10000 : ℚ) : ℝ) := by
  exact
    mid_row_72_valid.arc_of_points (by decide +kernel) hrh
      (ShortRow.arc_prefix (mid_72_prefix le_rfl)) point1593 point1594 382 505 0 (by decide)
      (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel)

private theorem cell1594 (hrh : RiemannHypothesis) :
    MassSpan SignedMassAbove ((55908669 / 10000 : ℚ) : ℝ) ((28093661 / 5000 : ℚ) : ℝ) := by
  exact
    mid_row_72_valid.arc_of_points (by decide +kernel) hrh
      (ShortRow.arc_prefix (mid_72_prefix le_rfl)) point1594 point1595 383 504 0 (by decide)
      (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel)

private theorem cell1595 (hrh : RiemannHypothesis) :
    MassSpan SignedMassAbove ((28093661 / 5000 : ℚ) : ℝ) ((5646737 / 1000 : ℚ) : ℝ) := by
  exact
    mid_row_72_valid.arc_of_points (by decide +kernel) hrh
      (ShortRow.arc_prefix (mid_72_prefix le_rfl)) point1595 point1596 384 503 0 (by decide)
      (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel)

private theorem cell1596 (hrh : RiemannHypothesis) :
    MassSpan SignedMassAbove ((5646737 / 1000 : ℚ) : ℝ) ((56748821 / 10000 : ℚ) : ℝ) := by
  exact
    mid_row_72_valid.arc_of_points (by decide +kernel) hrh
      (ShortRow.arc_prefix (mid_72_prefix le_rfl)) point1596 point1597 385 502 0 (by decide)
      (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel)

private theorem cell1597 (hrh : RiemannHypothesis) :
    MassSpan SignedMassAbove ((56748821 / 10000 : ℚ) : ℝ) ((28515841 / 5000 : ℚ) : ℝ) := by
  exact
    mid_row_72_valid.arc_of_points (by decide +kernel) hrh
      (ShortRow.arc_prefix (mid_72_prefix le_rfl)) point1597 point1598 386 501 0 (by decide)
      (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel)

/-- The two endpoint tests on each cell of row 72 give the continuous
comparison from 5563.1404 through 5703.1682. The exponential bounds
at the internal knots are shared by both adjacent cells. -/
theorem arc_1593_through_1598 (hrh : RiemannHypothesis) :
    MassSpan SignedMassAbove 5563.1404 5703.1682 := by
  have h := cell1593 hrh
  have h := h.join (cell1594 hrh)
  have h := h.join (cell1595 hrh)
  have h := h.join (cell1596 hrh)
  have h := h.join (cell1597 hrh)
  norm_num only at h ⊢
  exact h

end PseudoPrime.PrimeTestBounds.MillerRabin
