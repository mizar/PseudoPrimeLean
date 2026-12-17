/-
Copyright (c) 2026 Mizar. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mizar
-/

module

public import PseudoPrime.PrimeTestBounds.MillerRabin.FixedShortBoxSpan
public import PseudoPrime.PrimeTestBounds.MillerRabin.FixedShortMidStep
public import PseudoPrime.PrimeTestBounds.MillerRabin.FixedShortTickChain
public import PseudoPrime.PrimeTestBounds.MillerRabin.FixedShortMidPrefix21
import all PseudoPrime.PrimeTestBounds.MillerRabin.FixedShortMidRow21

/-! # Fixed cuts from 1531148 to 1542223 on row 23 -/

@[expose] public section

namespace PseudoPrime.PrimeTestBounds.MillerRabin

private theorem left1424 :
    midRow23.midSum true 1210 214 = 90029304232173629762642363495855034453748485072 := by
  decide +kernel

private theorem right1424 :
    midRow23.midSum false 1425 674 = -12447316698631863836702276686279341681848502336 := by
  decide +kernel

private theorem cell1531148 (hrh : RiemannHypothesis) :
    MassSpan SignedMassAbove ((240819373 / 100000 : ℚ) : ℝ) ((241124339 / 100000 : ℚ) : ℝ) := by
  have h :=
    cut_window 1531148 21 (309348913 / 250000) (1237395653 / 1000000) (1424152831 / 100000000)
      (356038209 / 25000000) (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel)
  have hz : CorrectedBoundary 1531148 (-255) := (fixedShort_ticks_11 psiTick_after_10).2.2.2.2.2.1
  refine
    mid_row_23_valid.box_span (by decide +kernel) hrh (ShortRow.arc_prefix (mid_23_prefix le_rfl)) h
      hz 1424 213 674 (240819373 / 100000) (241124339 / 100000) 9 (by decide) (by decide)
      (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ?_
  rw [ShortRow.boxBase, ShortRow.arcCredit, left1424, right1424]
  decide +kernel

private theorem cell1535073 (hrh : RiemannHypothesis) :
    MassSpan SignedMassAbove ((241124339 / 100000 : ℚ) : ℝ) ((241398843 / 100000 : ℚ) : ℝ) := by
  have h :=
    cut_window 1535073 21 (1238980629 / 1000000) (123898063 / 100000) (1424408847 / 100000000)
      (356102213 / 25000000) (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel)
  have hz : CorrectedBoundary 1535073 (-41) := (fixedShort_ticks_11 psiTick_after_10).2.2.2.2.2.2.1
  refine
    mid_row_23_valid.box_span (by decide +kernel) hrh (ShortRow.arc_prefix (mid_23_prefix le_rfl)) h
      hz 1424 213 674 (241124339 / 100000) (241398843 / 100000) 9 (by decide) (by decide)
      (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ?_
  rw [ShortRow.boxBase, ShortRow.arcCredit, left1424, right1424]
  decide +kernel

private theorem cell1538611 (hrh : RiemannHypothesis) :
    MassSpan SignedMassAbove ((241398843 / 100000 : ℚ) : ℝ) ((24167887 / 10000 : ℚ) : ℝ) := by
  have h :=
    cut_window 1538611 21 (620203797 / 500000) (248081519 / 200000) (1424639059 / 100000000)
      (178079883 / 12500000) (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel)
  have hz : CorrectedBoundary 1538611 (-209) :=
    (fixedShort_ticks_11 psiTick_after_10).2.2.2.2.2.2.2.1
  refine
    mid_row_23_valid.box_span (by decide +kernel) hrh (ShortRow.arc_prefix (mid_23_prefix le_rfl)) h
      hz 1424 213 674 (241398843 / 100000) (24167887 / 10000) 9 (by decide) (by decide) (by decide)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ?_
  rw [ShortRow.boxBase, ShortRow.arcCredit, left1424, right1424]
  decide +kernel

private theorem cell1542223 (hrh : RiemannHypothesis) :
    MassSpan SignedMassAbove ((24167887 / 10000 : ℚ) : ℝ) ((120972089 / 50000 : ℚ) : ℝ) := by
  have h :=
    cut_window 1542223 21 (1241862713 / 1000000) (620931357 / 500000) (712436771 / 50000000)
      (1424873547 / 100000000) (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel)
  have hz : CorrectedBoundary 1542223 (-168) :=
    (fixedShort_ticks_11 psiTick_after_10).2.2.2.2.2.2.2.2.1
  refine
    mid_row_23_valid.box_span (by decide +kernel) hrh (ShortRow.arc_prefix (mid_23_prefix le_rfl)) h
      hz 1424 213 674 (24167887 / 10000) (120972089 / 50000) 9 (by decide) (by decide) (by decide)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ?_
  rw [ShortRow.boxBase, ShortRow.arcCredit, left1424, right1424]
  decide +kernel

/-- The fixed cuts on row 23 cover the closed interval from
2408.19373 to 2419.44178. Each cut uses its own signed psi bound. -/
theorem fixed_cuts_1531148 (hrh : RiemannHypothesis) :
    MassSpan SignedMassAbove 2408.19373 2419.44178 := by
  have h := cell1531148 hrh
  have h := h.join (cell1535073 hrh)
  have h := h.join (cell1538611 hrh)
  have h := h.join (cell1542223 hrh)
  norm_num only at h ⊢
  exact h

end PseudoPrime.PrimeTestBounds.MillerRabin
