/-
Copyright (c) 2026 Mizar. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mizar
-/

module

public import PseudoPrime.PrimeTestBounds.MillerRabin.FixedShortTailAdjust
public import PseudoPrime.PrimeTestBounds.MillerRabin.FixedShortLowRow25
import all PseudoPrime.PrimeTestBounds.MillerRabin.FixedShortLowRow25

/-! # Tail correction for low row 25 -/

@[expose] public section

namespace PseudoPrime.PrimeTestBounds.MillerRabin

private theorem adjustment :
    lowRow25.tailAdjust 3 = 11908497227716304443258539553791000245494016 := by decide +kernel

/-- With RH, the integer adjustment supplies the row 25 triple bound
as soon as the direct score exceeds the indicated budget deficit. -/
theorem low_25_bound_3 (hrh : RiemannHypothesis) {m : ℕ} {D : ℝ}
    (h :
      D <
        ((directScore lowRow25 3 m : ℝ) + 11908497227716304443258539553791000245494016) /
          893507742703645730457600000000000000000000) :
    lowRow25.LowBound 3 m D := by
  have hl : lowRow25.s * lowRow25.n = 1600 := by decide +kernel
  have hw : lowRow25.W = 279221169594889290768 := by decide +kernel
  apply low_row_25_valid.adjusted hl hrh (by decide)
  rw [adjustment, hw]
  norm_num only at h ⊢
  exact h

end PseudoPrime.PrimeTestBounds.MillerRabin
