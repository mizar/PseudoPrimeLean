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

/-! # Fixed cuts from 3091801 to 3106533 on row 30 -/

@[expose] public section

namespace PseudoPrime.PrimeTestBounds.MillerRabin

private theorem left1494 :
    midRow30.midSum true 1210 284 = 151060398953827672502978498790650389391512639696 := by
  decide +kernel

private theorem right1494 :
    midRow30.midSum false 1495 604 = -17510598816135383927092011907628149911478120624 := by
  decide +kernel

private theorem cell3091801 (hrh : RiemannHypothesis) :
    MassSpan SignedMassAbove ((341017051 / 100000 : ℚ) : ℝ) ((21339499 / 6250 : ℚ) : ℝ) := by
  have h :=
    cut_window 3091801 22 (351670357 / 200000) (879175893 / 500000) (149442643 / 10000000)
      (298885287 / 20000000) (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel)
  have hz : CorrectedBoundary 3091801 (10) := (fixedShort_ticks_27 psiTick_after_26).2.2.2.2.1
  refine
    mid_row_30_valid.box_span (by decide +kernel) hrh (ShortRow.arc_prefix (mid_30_prefix le_rfl)) h
      hz 1494 283 604 (341017051 / 100000) (21339499 / 6250) 9 (by decide) (by decide) (by decide)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ?_
  rw [ShortRow.boxBase, ShortRow.arcCredit, left1494, right1494]
  decide +kernel

private theorem cell3099395 (hrh : RiemannHypothesis) :
    MassSpan SignedMassAbove ((21339499 / 6250 : ℚ) : ℝ) ((13672863 / 4000 : ℚ) : ℝ) := by
  have h :=
    cut_window 3099395 22 (1760509869 / 1000000) (176050987 / 100000) (747335873 / 50000000)
      (1494671751 / 100000000) (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel)
  have hz : CorrectedBoundary 3099395 (117) := (fixedShort_ticks_27 psiTick_after_26).2.2.2.2.2.1
  refine
    mid_row_30_valid.box_span (by decide +kernel) hrh (ShortRow.arc_prefix (mid_30_prefix le_rfl)) h
      hz 1494 283 604 (21339499 / 6250) (13672863 / 4000) 9 (by decide) (by decide) (by decide)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ?_
  rw [ShortRow.boxBase, ShortRow.arcCredit, left1494, right1494]
  decide +kernel

private theorem cell3106533 (hrh : RiemannHypothesis) :
    MassSpan SignedMassAbove ((13672863 / 4000 : ℚ) : ℝ) ((34219307 / 10000 : ℚ) : ℝ) := by
  have h :=
    cut_window 3106533 22 (1762535957 / 1000000) (881267979 / 500000) (298980357 / 20000000)
      (149490179 / 10000000) (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel)
  have hz : CorrectedBoundary 3106533 (147) := (fixedShort_ticks_27 psiTick_after_26).2.2.2.2.2.2.1
  refine
    mid_row_30_valid.box_span (by decide +kernel) hrh (ShortRow.arc_prefix (mid_30_prefix le_rfl)) h
      hz 1494 283 604 (13672863 / 4000) (34219307 / 10000) 9 (by decide) (by decide) (by decide)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ?_
  rw [ShortRow.boxBase, ShortRow.arcCredit, left1494, right1494]
  decide +kernel

/-- The fixed cuts on row 30 cover the closed interval from
3410.17051 to 3421.9307. Each cut uses its own signed psi bound. -/
theorem fixed_cuts_3091801 (hrh : RiemannHypothesis) :
    MassSpan SignedMassAbove 3410.17051 3421.9307 := by
  have h := cell3091801 hrh
  have h := h.join (cell3099395 hrh)
  have h := h.join (cell3106533 hrh)
  norm_num only at h ⊢
  exact h

end PseudoPrime.PrimeTestBounds.MillerRabin
