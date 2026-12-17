/-
Copyright (c) 2026 Mizar. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mizar
-/

module

public import PseudoPrime.PrimeTestBounds.MillerRabin.FixedShortTailChain
public import PseudoPrime.PrimeTestBounds.MillerRabin.FixedShortLowPrefix
import all PseudoPrime.PrimeTestBounds.MillerRabin.FixedShortLowRow00

/-! # Kernel checks for the first low tail -/

@[expose] public section

namespace PseudoPrime.PrimeTestBounds.MillerRabin

/-- All 390 segments including the 389 slope jumps, for the single
character and the three-character trace at the first low row. -/
theorem low_zero_tails :
    lowRow0.tailSum 1 389 = -3423905689251470803910927446131127873288 ∧
      lowRow0.tailSum 3 389 = -6334713018594750259260965135378935324576 := by
  constructor
  · decide +kernel
  · decide +kernel

end PseudoPrime.PrimeTestBounds.MillerRabin
