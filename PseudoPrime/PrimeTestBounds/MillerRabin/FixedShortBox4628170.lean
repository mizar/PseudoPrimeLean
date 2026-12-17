/-
Copyright (c) 2026 Mizar. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mizar
-/

module

public import PseudoPrime.PrimeTestBounds.MillerRabin.FixedShortBoxSpan
public import PseudoPrime.PrimeTestBounds.MillerRabin.FixedShortMidStep
public import PseudoPrime.PrimeTestBounds.MillerRabin.FixedShortTickChain
public import PseudoPrime.PrimeTestBounds.MillerRabin.FixedShortMidPrefix33
import all PseudoPrime.PrimeTestBounds.MillerRabin.FixedShortMidRow33

/-! # Fixed cuts from 4628170 to 4628170 on row 34 -/

@[expose] public section

namespace PseudoPrime.PrimeTestBounds.MillerRabin

private theorem left1534 :
    midRow34.midSum true 1210 324 = 195843241822595606511957860950443690982363989512 := by
  decide +kernel

private theorem right1534 :
    midRow34.midSum false 1535 564 = -21296003756420758161964905620589207645226976180 := by
  decide +kernel

private theorem cell4628170 (hrh : RiemannHypothesis) :
    MassSpan SignedMassAbove ((416566159 / 100000 : ℚ) : ℝ) ((52132367 / 12500 : ℚ) : ℝ) := by
  have h :=
    cut_window 4628170 22 (10756591 / 5000) (2151318201 / 1000000) (1534767207 / 100000000)
      (383691803 / 25000000) (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel)
  have hz : CorrectedBoundary 4628170 (92) :=
    (fixedShort_ticks_35 psiTick_after_34).2.2.2.2.2.2.2.2.2.2.2.2.2.1
  refine
    mid_row_34_valid.box_span (by decide +kernel) hrh (ShortRow.arc_prefix (mid_34_prefix le_rfl)) h
      hz 1534 323 564 (416566159 / 100000) (52132367 / 12500) 10 (by decide) (by decide) (by decide)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ?_
  rw [ShortRow.boxBase, ShortRow.arcCredit, left1534, right1534]
  decide +kernel

/-- The fixed cuts on row 34 cover the closed interval from
4165.66159 to 4170.58936. Each cut uses its own signed psi bound. -/
theorem fixed_cuts_4628170 (hrh : RiemannHypothesis) :
    MassSpan SignedMassAbove 4165.66159 4170.58936 := by
  have h := cell4628170 hrh
  norm_num only at h ⊢
  exact h

end PseudoPrime.PrimeTestBounds.MillerRabin
