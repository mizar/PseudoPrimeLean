/-
Copyright (c) 2026 Mizar. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mizar
-/

module

public import PseudoPrime.PrimeTestBounds.MillerRabin.FixedShortBoxSpan
public import PseudoPrime.PrimeTestBounds.MillerRabin.FixedShortMidStep
public import PseudoPrime.PrimeTestBounds.MillerRabin.FixedShortTickChain
public import PseudoPrime.PrimeTestBounds.MillerRabin.FixedShortMidPrefix27
import all PseudoPrime.PrimeTestBounds.MillerRabin.FixedShortMidRow27

/-! # Fixed cuts from 2293479 to 2299018 on row 27 -/

@[expose] public section

namespace PseudoPrime.PrimeTestBounds.MillerRabin

private theorem left1464 :
    midRow27.midSum true 1210 254 = 122452788203446112083551178940787136694048341928 := by
  decide +kernel

private theorem right1464 :
    midRow27.midSum false 1465 634 = -15108154809773847513600406247460330657808682164 := by
  decide +kernel

private theorem cell2293479 (hrh : RiemannHypothesis) :
    MassSpan SignedMassAbove ((7352723 / 2500 : ℚ) : ℝ) ((294460381 / 100000 : ℚ) : ℝ) := by
  have h :=
    cut_window 2293479 21 (378605913 / 250000) (1514423653 / 1000000) (1464558041 / 100000000)
      (732279023 / 50000000) (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel)
  have hz : CorrectedBoundary 2293479 (-155) :=
    (fixedShort_ticks_20 psiTick_after_19).2.2.2.2.2.2.2.2.2.1
  refine
    mid_row_27_valid.box_span (by decide +kernel) hrh (ShortRow.arc_prefix (mid_27_prefix le_rfl)) h
      hz 1464 253 634 (7352723 / 2500) (294460381 / 100000) 9 (by decide) (by decide) (by decide)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ?_
  rw [ShortRow.boxBase, ShortRow.arcCredit, left1464, right1464]
  decide +kernel

private theorem cell2299018 (hrh : RiemannHypothesis) :
    MassSpan SignedMassAbove ((294460381 / 100000 : ℚ) : ℝ) ((73699761 / 25000 : ℚ) : ℝ) := by
  have h :=
    cut_window 2299018 21 (758125649 / 500000) (1516251299 / 1000000) (1464799261 / 100000000)
      (732399633 / 50000000) (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel)
  have hz : CorrectedBoundary 2299018 (-163) :=
    (fixedShort_ticks_20 psiTick_after_19).2.2.2.2.2.2.2.2.2.2.1
  refine
    mid_row_27_valid.box_span (by decide +kernel) hrh (ShortRow.arc_prefix (mid_27_prefix le_rfl)) h
      hz 1464 253 634 (294460381 / 100000) (73699761 / 25000) 9 (by decide) (by decide) (by decide)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ?_
  rw [ShortRow.boxBase, ShortRow.arcCredit, left1464, right1464]
  decide +kernel

/-- The fixed cuts on row 27 cover the closed interval from
2941.0892 to 2947.99044. Each cut uses its own signed psi bound. -/
theorem fixed_cuts_2293479 (hrh : RiemannHypothesis) :
    MassSpan SignedMassAbove 2941.0892 2947.99044 := by
  have h := cell2293479 hrh
  have h := h.join (cell2299018 hrh)
  norm_num only at h ⊢
  exact h

end PseudoPrime.PrimeTestBounds.MillerRabin
