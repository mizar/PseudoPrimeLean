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

/-! # Fixed cuts from 3429277 to 3438029 on row 31 -/

@[expose] public section

namespace PseudoPrime.PrimeTestBounds.MillerRabin

private theorem left1504 :
    midRow31.midSum true 1210 294 = 161522479462942501380470187743484632000420903172 := by
  decide +kernel

private theorem right1504 :
    midRow31.midSum false 1505 594 = -18409666053623379964699169303196560305580563044 := by
  decide +kernel

private theorem cell3429277 (hrh : RiemannHypothesis) :
    MassSpan SignedMassAbove ((11218456 / 3125 : ℚ) : ℝ) ((89861163 / 25000 : ℚ) : ℝ) := by
  have h :=
    cut_window 3429277 22 (370366143 / 200000) (462957679 / 250000) (752392999 / 50000000)
      (1504786003 / 100000000) (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel)
  have hz : CorrectedBoundary 3429277 (-359) :=
    (fixedShort_ticks_29 psiTick_after_28).2.2.2.2.2.2.2.1
  refine
    mid_row_31_valid.box_span (by decide +kernel) hrh (ShortRow.arc_prefix (mid_31_prefix le_rfl)) h
      hz 1504 293 594 (11218456 / 3125) (89861163 / 25000) 9 (by decide) (by decide) (by decide)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ?_
  rw [ShortRow.boxBase, ShortRow.arcCredit, left1504, right1504]
  decide +kernel

private theorem left1505 :
    midRow31.midSum true 1210 295 = 162162049342621409146608406642556225079949701120 := by
  exact ShortRow.mid_forward left1504 (k := 1504) (by decide) (by decide +kernel)

private theorem right1505 :
    midRow31.midSum false 1506 593 = -18196462816028432210633681692420074616945661048 := by
  exact ShortRow.mid_backward (k := 1505) (i := 593) right1504 (by decide +kernel)

private theorem cell3438029 (hrh : RiemannHypothesis) :
    MassSpan SignedMassAbove ((89861163 / 25000 : ℚ) : ℝ) ((44986763 / 12500 : ℚ) : ℝ) := by
  have h :=
    cut_window 3438029 22 (463548069 / 250000) (1854192277 / 1000000) (188130111 / 12500000)
      (1505040893 / 100000000) (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel)
  have hz : CorrectedBoundary 3438029 (-508) :=
    (fixedShort_ticks_29 psiTick_after_28).2.2.2.2.2.2.2.2.1
  refine
    mid_row_31_valid.box_span (by decide +kernel) hrh (ShortRow.arc_prefix (mid_31_prefix le_rfl)) h
      hz 1505 294 593 (89861163 / 25000) (44986763 / 12500) 9 (by decide) (by decide) (by decide)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ?_
  rw [ShortRow.boxBase, ShortRow.arcCredit, left1505, right1505]
  decide +kernel

/-- The fixed cuts on row 31 cover the closed interval from
3589.90592 to 3598.94104. Each cut uses its own signed psi bound. -/
theorem fixed_cuts_3429277 (hrh : RiemannHypothesis) :
    MassSpan SignedMassAbove 3589.90592 3598.94104 := by
  have h := cell3429277 hrh
  have h := h.join (cell3438029 hrh)
  norm_num only at h ⊢
  exact h

end PseudoPrime.PrimeTestBounds.MillerRabin
