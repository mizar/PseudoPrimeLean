/-
Copyright (c) 2026 Mizar. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mizar
-/

module

public import PseudoPrime.PrimeTestBounds.MillerRabin.FixedShortTailAdjust
public import PseudoPrime.PrimeTestBounds.MillerRabin.FixedShortLowRow27
import all PseudoPrime.PrimeTestBounds.MillerRabin.FixedShortLowRow27

/-! # Tail correction for low row 27 -/

@[expose] public section

namespace PseudoPrime.PrimeTestBounds.MillerRabin

private theorem adjustment :
    lowRow27.tailAdjust 4 = 1590013222995212428637937616694491792225385472 := by decide +kernel

/-- With RH, the integer adjustment supplies the row 27 four-character bound
as soon as the direct score exceeds the indicated budget deficit. -/
theorem low_27_bound_4 (hrh : RiemannHypothesis) {m : ℕ} {D : ℝ}
    (h :
      D <
        ((directScore lowRow27 4 m : ℝ) + 1590013222995212428637937616694491792225385472) /
          89650218470058844248128000000000000000000000) :
    lowRow27.LowBound 4 m D := by
  have hl : lowRow27.s * lowRow27.n = 1600 := by decide +kernel
  have hw : lowRow27.W = 28015693271893388827540 := by decide +kernel
  apply low_row_27_valid.adjusted hl hrh (by decide)
  rw [adjustment, hw]
  norm_num only at h ⊢
  exact h

end PseudoPrime.PrimeTestBounds.MillerRabin
