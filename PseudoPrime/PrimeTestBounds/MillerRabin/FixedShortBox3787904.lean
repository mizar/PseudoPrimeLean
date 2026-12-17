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

/-! # Fixed cuts from 3787904 to 3796864 on row 32 -/

@[expose] public section

namespace PseudoPrime.PrimeTestBounds.MillerRabin

private theorem left1514 :
    midRow32.midSum true 1210 304 = 172444772150606080618947309242339125364965779016 := by
  decide +kernel

private theorem right1514 :
    midRow32.midSum false 1515 584 = -19328203715451911194984449952684642141614803924 := by
  decide +kernel

private theorem cell3787904 (hrh : RiemannHypothesis) :
    MassSpan SignedMassAbove ((377144387 / 100000 : ℚ) : ℝ) ((18879333 / 5000 : ℚ) : ℝ) := by
  have h :=
    cut_window 3787904 22 (1946253837 / 1000000) (973126919 / 500000) (94670771 / 6250000)
      (1514732341 / 100000000) (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel)
  have hz : CorrectedBoundary 3787904 (79) :=
    (fixedShort_ticks_31 psiTick_after_30).2.2.2.2.2.2.2.2.2.1
  refine
    mid_row_32_valid.box_span (by decide +kernel) hrh (ShortRow.arc_prefix (mid_32_prefix le_rfl)) h
      hz 1514 303 584 (377144387 / 100000) (18879333 / 5000) 9 (by decide) (by decide) (by decide)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ?_
  rw [ShortRow.boxBase, ShortRow.arcCredit, left1514, right1514]
  decide +kernel

private theorem cell3796864 (hrh : RiemannHypothesis) :
    MassSpan SignedMassAbove ((18879333 / 5000 : ℚ) : ℝ) ((94499537 / 25000 : ℚ) : ℝ) := by
  have h :=
    cut_window 3796864 22 (389710867 / 200000) (60892323 / 31250) (7574843 / 500000)
      (302993721 / 20000000) (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel)
  have hz : CorrectedBoundary 3796864 (222) :=
    (fixedShort_ticks_31 psiTick_after_30).2.2.2.2.2.2.2.2.2.2.1
  refine
    mid_row_32_valid.box_span (by decide +kernel) hrh (ShortRow.arc_prefix (mid_32_prefix le_rfl)) h
      hz 1514 303 584 (18879333 / 5000) (94499537 / 25000) 9 (by decide) (by decide) (by decide)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ?_
  rw [ShortRow.boxBase, ShortRow.arcCredit, left1514, right1514]
  decide +kernel

/-- The fixed cuts on row 32 cover the closed interval from
3771.44387 to 3779.98148. Each cut uses its own signed psi bound. -/
theorem fixed_cuts_3787904 (hrh : RiemannHypothesis) :
    MassSpan SignedMassAbove 3771.44387 3779.98148 := by
  have h := cell3787904 hrh
  have h := h.join (cell3796864 hrh)
  norm_num only at h ⊢
  exact h

end PseudoPrime.PrimeTestBounds.MillerRabin
