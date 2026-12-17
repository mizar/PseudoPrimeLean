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

/-! # Fixed cuts from 2072937 to 2082892 on row 26 -/

@[expose] public section

namespace PseudoPrime.PrimeTestBounds.MillerRabin

private theorem left1454 :
    midRow26.midSum true 1210 244 = 113776273071788445602062499544063106159815811776 := by
  decide +kernel

private theorem right1454 :
    midRow26.midSum false 1455 644 = -14402252437987297123189262581795133781208155268 := by
  decide +kernel

private theorem cell2072937 (hrh : RiemannHypothesis) :
    MassSpan SignedMassAbove ((17484393 / 6250 : ℚ) : ℝ) ((280097637 / 100000 : ℚ) : ℝ) := by
  have h :=
    cut_window 2072937 21 (1439769773 / 1000000) (719884887 / 500000) (727223849 / 50000000)
      (1454447703 / 100000000) (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel)
  have hz : CorrectedBoundary 2072937 (-259) := (fixedShort_ticks_18 psiTick_after_17).2.2.2.2.2.2.1
  refine
    mid_row_26_valid.box_span (by decide +kernel) hrh (ShortRow.arc_prefix (mid_26_prefix le_rfl)) h
      hz 1454 243 644 (17484393 / 6250) (280097637 / 100000) 9 (by decide) (by decide) (by decide)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ?_
  rw [ShortRow.boxBase, ShortRow.arcCredit, left1454, right1454]
  decide +kernel

private theorem cell2078140 (hrh : RiemannHypothesis) :
    MassSpan SignedMassAbove ((280097637 / 100000 : ℚ) : ℝ) ((280414447 / 100000 : ℚ) : ℝ) := by
  have h :=
    cut_window 2078140 21 (720787763 / 500000) (1441575527 / 1000000) (72734919 / 5000000)
      (290939677 / 20000000) (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel)
  have hz : CorrectedBoundary 2078140 (-70) :=
    (fixedShort_ticks_18 psiTick_after_17).2.2.2.2.2.2.2.1
  refine
    mid_row_26_valid.box_span (by decide +kernel) hrh (ShortRow.arc_prefix (mid_26_prefix le_rfl)) h
      hz 1454 243 644 (280097637 / 100000) (280414447 / 100000) 9 (by decide) (by decide)
      (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ?_
  rw [ShortRow.boxBase, ShortRow.arcCredit, left1454, right1454]
  decide +kernel

private theorem cell2082892 (hrh : RiemannHypothesis) :
    MassSpan SignedMassAbove ((280414447 / 100000 : ℚ) : ℝ) ((14036003 / 5000 : ℚ) : ℝ) := by
  have h :=
    cut_window 2082892 21 (721611391 / 500000) (1443222783 / 1000000) (290985357 / 20000000)
      (145492679 / 10000000) (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel)
  have hz : CorrectedBoundary 2082892 (-84) :=
    (fixedShort_ticks_18 psiTick_after_17).2.2.2.2.2.2.2.2.1
  refine
    mid_row_26_valid.box_span (by decide +kernel) hrh (ShortRow.arc_prefix (mid_26_prefix le_rfl)) h
      hz 1454 243 644 (280414447 / 100000) (14036003 / 5000) 9 (by decide) (by decide) (by decide)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ?_
  rw [ShortRow.boxBase, ShortRow.arcCredit, left1454, right1454]
  decide +kernel

/-- The fixed cuts on row 26 cover the closed interval from
2797.50288 to 2807.2006. Each cut uses its own signed psi bound. -/
theorem fixed_cuts_2072937 (hrh : RiemannHypothesis) :
    MassSpan SignedMassAbove 2797.50288 2807.2006 := by
  have h := cell2072937 hrh
  have h := h.join (cell2078140 hrh)
  have h := h.join (cell2082892 hrh)
  norm_num only at h ⊢
  exact h

end PseudoPrime.PrimeTestBounds.MillerRabin
