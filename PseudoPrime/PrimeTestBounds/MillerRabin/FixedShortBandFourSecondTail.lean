/-
Copyright (c) 2026 Mizar. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mizar
-/

module

public import PseudoPrime.PrimeTestBounds.MillerRabin.FixedShortTailAdjust
public import PseudoPrime.PrimeTestBounds.MillerRabin.FixedShortRowBudget
public import PseudoPrime.PrimeTestBounds.MillerRabin.FixedShortLowRow36
import all PseudoPrime.PrimeTestBounds.MillerRabin.FixedShortLowRow36

/-! # Integer calibration for low row 36 -/

@[expose] public section

namespace PseudoPrime.PrimeTestBounds.MillerRabin

private theorem adjustment :
    lowRow36.tailAdjust 4 = 1626751079154126932558098029398096586190008576 := by
  decide +kernel

/-- Under RH, row 36 at multiplier 4 has this fixed integer correction
for every cutoff. The denominator includes its normalized energy. -/
theorem low_36_budget_4 (hrh : RiemannHypothesis) :
    RowBudget lowRow36 4 1626751079154126932558098029398096586190008576
      92673414893340998406144000000000000000000000 := by
  have hl : lowRow36.s * lowRow36.n = 1600 := by decide +kernel
  have hw : lowRow36.W = 28960442154169062001920 := by decide +kernel
  intro m D h
  apply low_row_36_valid.adjusted hl hrh (by decide)
  rw [adjustment, hw]
  norm_num only at h ⊢
  exact h

end PseudoPrime.PrimeTestBounds.MillerRabin
