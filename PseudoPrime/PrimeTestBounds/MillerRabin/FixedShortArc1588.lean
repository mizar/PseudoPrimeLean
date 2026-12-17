/-
Copyright (c) 2026 Mizar. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mizar
-/

module

public import PseudoPrime.PrimeTestBounds.MillerRabin.FixedShortArcCert
public import PseudoPrime.PrimeTestBounds.MillerRabin.FixedShortMidPrefix38
import all PseudoPrime.PrimeTestBounds.MillerRabin.FixedShortMidRow38

/-! # Moving comparisons on row 40 from knot 1588 through 1593 -/

@[expose] public section

namespace PseudoPrime.PrimeTestBounds.MillerRabin

private theorem point1588 : ArcPoint 1588 (13566417 / 2500) (280736050831 / 100000000) := by
  exact
    arc_point _ _ _ 10 (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel)

private theorem point1589 : ArcPoint 1589 (54536093 / 10000) (282143246141 / 100000000) := by
  exact
    arc_point _ _ _ 10 (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel)

private theorem point1590 : ArcPoint 1590 (54807873 / 10000) (35444686881 / 12500000) := by
  exact
    arc_point _ _ _ 10 (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel)

private theorem point1591 : ArcPoint 1591 (55081013 / 10000) (284978832907 / 100000000) := by
  exact
    arc_point _ _ _ 10 (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel)

private theorem point1592 : ArcPoint 1592 (55355521 / 10000) (286407295251 / 100000000) := by
  exact
    arc_point _ _ _ 10 (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel)

private theorem point1593 : ArcPoint 1593 (13907851 / 2500) (287842917793 / 100000000) := by
  exact
    arc_point _ _ _ 10 (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel)

private theorem cell1588 (hrh : RiemannHypothesis) :
    MassSpan SignedMassAbove ((13566417 / 2500 : ℚ) : ℝ) ((54536093 / 10000 : ℚ) : ℝ) := by
  exact
    mid_row_40_valid.arc_of_points (by decide +kernel) hrh
      (ShortRow.arc_prefix (mid_40_prefix le_rfl)) point1588 point1589 377 510 0 (by decide)
      (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel)

private theorem cell1589 (hrh : RiemannHypothesis) :
    MassSpan SignedMassAbove ((54536093 / 10000 : ℚ) : ℝ) ((54807873 / 10000 : ℚ) : ℝ) := by
  exact
    mid_row_40_valid.arc_of_points (by decide +kernel) hrh
      (ShortRow.arc_prefix (mid_40_prefix le_rfl)) point1589 point1590 378 509 0 (by decide)
      (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel)

private theorem cell1590 (hrh : RiemannHypothesis) :
    MassSpan SignedMassAbove ((54807873 / 10000 : ℚ) : ℝ) ((55081013 / 10000 : ℚ) : ℝ) := by
  exact
    mid_row_40_valid.arc_of_points (by decide +kernel) hrh
      (ShortRow.arc_prefix (mid_40_prefix le_rfl)) point1590 point1591 379 508 0 (by decide)
      (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel)

private theorem cell1591 (hrh : RiemannHypothesis) :
    MassSpan SignedMassAbove ((55081013 / 10000 : ℚ) : ℝ) ((55355521 / 10000 : ℚ) : ℝ) := by
  exact
    mid_row_40_valid.arc_of_points (by decide +kernel) hrh
      (ShortRow.arc_prefix (mid_40_prefix le_rfl)) point1591 point1592 380 507 0 (by decide)
      (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel)

private theorem cell1592 (hrh : RiemannHypothesis) :
    MassSpan SignedMassAbove ((55355521 / 10000 : ℚ) : ℝ) ((13907851 / 2500 : ℚ) : ℝ) := by
  exact
    mid_row_40_valid.arc_of_points (by decide +kernel) hrh
      (ShortRow.arc_prefix (mid_40_prefix le_rfl)) point1592 point1593 381 506 0 (by decide)
      (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel)

/-- The two endpoint tests on each cell of row 40 give the continuous
comparison from 5426.5668 through 5563.1404. The exponential bounds
at the internal knots are shared by both adjacent cells. -/
theorem arc_1588_through_1593 (hrh : RiemannHypothesis) :
    MassSpan SignedMassAbove 5426.5668 5563.1404 := by
  have h := cell1588 hrh
  have h := h.join (cell1589 hrh)
  have h := h.join (cell1590 hrh)
  have h := h.join (cell1591 hrh)
  have h := h.join (cell1592 hrh)
  norm_num only at h ⊢
  exact h

end PseudoPrime.PrimeTestBounds.MillerRabin
