/-
Copyright (c) 2026 Mizar. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mizar
-/

module

public import PseudoPrime.PrimeTestBounds.MillerRabin.FixedShortTailAdjust
public import PseudoPrime.PrimeTestBounds.MillerRabin.FixedShortRowBudget
public import PseudoPrime.PrimeTestBounds.MillerRabin.FixedShortLowRow34
import all PseudoPrime.PrimeTestBounds.MillerRabin.FixedShortLowRow34

/-! # Integer calibration for low row 34 -/

@[expose] public section

namespace PseudoPrime.PrimeTestBounds.MillerRabin

private theorem adjustment :
    lowRow34.tailAdjust 3 = 12430498208721152128775876442301625240514048 := by
  decide +kernel

/-- Under RH, row 34 at multiplier 3 has this fixed integer correction
for every cutoff. The denominator includes its normalized energy. -/
theorem low_34_budget_3 (hrh : RiemannHypothesis) :
    RowBudget lowRow34 3 12430498208721152128775876442301625240514048
      939919726347285943481600000000000000000000 := by
  have hl : lowRow34.s * lowRow34.n = 1600 := by decide +kernel
  have hw : lowRow34.W = 293724914483526857338 := by decide +kernel
  intro m D h
  apply low_row_34_valid.adjusted hl hrh (by decide)
  rw [adjustment, hw]
  norm_num only at h ⊢
  exact h

end PseudoPrime.PrimeTestBounds.MillerRabin
