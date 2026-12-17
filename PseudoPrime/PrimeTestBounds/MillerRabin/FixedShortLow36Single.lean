/-
Copyright (c) 2026 Mizar. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mizar
-/

module

public import PseudoPrime.PrimeTestBounds.MillerRabin.FixedShortBandFourSecond
public import PseudoPrime.PrimeTestBounds.MillerRabin.FixedShortLow36Prefix
public import PseudoPrime.PrimeTestBounds.MillerRabin.FixedShortScoreSingle
import all PseudoPrime.PrimeTestBounds.MillerRabin.FixedShortLowRow36
import all PseudoPrime.PrimeTestBounds.MillerRabin.FixedShortMask

/-! # The single-character score on row 36 -/

@[expose] public section

namespace PseudoPrime.PrimeTestBounds.MillerRabin

/-- Transfer the four-character score from 1401 to 1575, then combine
it with the triple score there. The common gain uses the odd prime sieve. -/
theorem low_36_single_1575 :
    directScore lowRow36 1 1575 = 3553519777704456975445062077760874982077497991 := by
  have h : directGain lowRow36 1401 1575 = 261199616064500419921677350971634934715631938 := by
    rw [direct_gain_slice _ (by decide : 1000 ≤ 1401)]
    decide +kernel
  rw [direct_score_single, low_36_score_1575, direct_score_step _ 4 (by decide : 1401 ≤ 1575),
    low_36_four_1401, h]
  decide +kernel

end PseudoPrime.PrimeTestBounds.MillerRabin
