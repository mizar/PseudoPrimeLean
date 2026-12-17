/-
Copyright (c) 2026 Mizar. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mizar
-/

module

public import PseudoPrime.PrimeTestBounds.MillerRabin.FixedShortBox999989
public import PseudoPrime.PrimeTestBounds.MillerRabin.FixedShortBox1036043
public import PseudoPrime.PrimeTestBounds.MillerRabin.FixedShortBox1072678
public import PseudoPrime.PrimeTestBounds.MillerRabin.FixedShortBox1119338
public import PseudoPrime.PrimeTestBounds.MillerRabin.FixedShortBox1147000
public import PseudoPrime.PrimeTestBounds.MillerRabin.FixedShortBox1194390
public import PseudoPrime.PrimeTestBounds.MillerRabin.FixedShortBox1252184
public import PseudoPrime.PrimeTestBounds.MillerRabin.FixedShortBox1266045
public import PseudoPrime.PrimeTestBounds.MillerRabin.FixedShortBox1321236
public import PseudoPrime.PrimeTestBounds.MillerRabin.FixedShortBox1381833
public import PseudoPrime.PrimeTestBounds.MillerRabin.FixedShortBox1400067
public import PseudoPrime.PrimeTestBounds.MillerRabin.FixedShortBox1457808
public import PseudoPrime.PrimeTestBounds.MillerRabin.FixedShortBox1531148
public import PseudoPrime.PrimeTestBounds.MillerRabin.FixedShortBox1545650
public import PseudoPrime.PrimeTestBounds.MillerRabin.FixedShortBox1610410
public import PseudoPrime.PrimeTestBounds.MillerRabin.FixedShortBox1685396
public import PseudoPrime.PrimeTestBounds.MillerRabin.FixedShortBox1708190
public import PseudoPrime.PrimeTestBounds.MillerRabin.FixedShortBox1776451
public import PseudoPrime.PrimeTestBounds.MillerRabin.FixedShortBox1857919
public import PseudoPrime.PrimeTestBounds.MillerRabin.FixedShortBox1889154
public import PseudoPrime.PrimeTestBounds.MillerRabin.FixedShortBox1976048
public import PseudoPrime.PrimeTestBounds.MillerRabin.FixedShortBox2072937
public import PseudoPrime.PrimeTestBounds.MillerRabin.FixedShortBox2087480
public import PseudoPrime.PrimeTestBounds.MillerRabin.FixedShortBox2185496
public import PseudoPrime.PrimeTestBounds.MillerRabin.FixedShortBox2293479
public import PseudoPrime.PrimeTestBounds.MillerRabin.FixedShortBox2304360
public import PseudoPrime.PrimeTestBounds.MillerRabin.FixedShortBox2405026
public import PseudoPrime.PrimeTestBounds.MillerRabin.FixedShortBox2518646
public import PseudoPrime.PrimeTestBounds.MillerRabin.FixedShortBox2552411
public import PseudoPrime.PrimeTestBounds.MillerRabin.FixedShortBox2665388
public import PseudoPrime.PrimeTestBounds.MillerRabin.FixedShortBox2796126
public import PseudoPrime.PrimeTestBounds.MillerRabin.FixedShortBox2815169
public import PseudoPrime.PrimeTestBounds.MillerRabin.FixedShortBox2950016
public import PseudoPrime.PrimeTestBounds.MillerRabin.FixedShortBox3091801
public import PseudoPrime.PrimeTestBounds.MillerRabin.FixedShortBox3113347
public import PseudoPrime.PrimeTestBounds.MillerRabin.FixedShortBox3259578
public import PseudoPrime.PrimeTestBounds.MillerRabin.FixedShortBox3429277
public import PseudoPrime.PrimeTestBounds.MillerRabin.FixedShortBox3446703
public import PseudoPrime.PrimeTestBounds.MillerRabin.FixedShortBox3609923
public import PseudoPrime.PrimeTestBounds.MillerRabin.FixedShortBox3787904
public import PseudoPrime.PrimeTestBounds.MillerRabin.FixedShortBox3805209
public import PseudoPrime.PrimeTestBounds.MillerRabin.FixedShortBox3989295
public import PseudoPrime.PrimeTestBounds.MillerRabin.FixedShortBox4188161
public import PseudoPrime.PrimeTestBounds.MillerRabin.FixedShortBox4208093
public import PseudoPrime.PrimeTestBounds.MillerRabin.FixedShortBox4409218
public import PseudoPrime.PrimeTestBounds.MillerRabin.FixedShortBox4628170
public import PseudoPrime.PrimeTestBounds.MillerRabin.FixedShortBox4639207

/-! # Joining the fixed cuts between the two moving intervals -/

@[expose] public section

namespace PseudoPrime.PrimeTestBounds.MillerRabin

/-- The last sub-million cut and the 572 corrected boundary estimates
cover the closed gap between the two moving intervals. Joining uses
identical rational heights at consecutive endpoints. -/
theorem fixedShort_fixed_bridge (hrh : RiemannHypothesis) :
    MassSpan SignedMassAbove 1951.3281 4264.93246 := by
  have h := fixed_cuts_999989 hrh
  have h := h.join (fixed_cuts_1036043 hrh)
  have h := h.join (fixed_cuts_1072678 hrh)
  have h := h.join (fixed_cuts_1119338 hrh)
  have h := h.join (fixed_cuts_1147000 hrh)
  have h := h.join (fixed_cuts_1194390 hrh)
  have h := h.join (fixed_cuts_1252184 hrh)
  have h := h.join (fixed_cuts_1266045 hrh)
  have h := h.join (fixed_cuts_1321236 hrh)
  have h := h.join (fixed_cuts_1381833 hrh)
  have h := h.join (fixed_cuts_1400067 hrh)
  have h := h.join (fixed_cuts_1457808 hrh)
  have h := h.join (fixed_cuts_1531148 hrh)
  have h := h.join (fixed_cuts_1545650 hrh)
  have h := h.join (fixed_cuts_1610410 hrh)
  have h := h.join (fixed_cuts_1685396 hrh)
  have h := h.join (fixed_cuts_1708190 hrh)
  have h := h.join (fixed_cuts_1776451 hrh)
  have h := h.join (fixed_cuts_1857919 hrh)
  have h := h.join (fixed_cuts_1889154 hrh)
  have h := h.join (fixed_cuts_1976048 hrh)
  have h := h.join (fixed_cuts_2072937 hrh)
  have h := h.join (fixed_cuts_2087480 hrh)
  have h := h.join (fixed_cuts_2185496 hrh)
  have h := h.join (fixed_cuts_2293479 hrh)
  have h := h.join (fixed_cuts_2304360 hrh)
  have h := h.join (fixed_cuts_2405026 hrh)
  have h := h.join (fixed_cuts_2518646 hrh)
  have h := h.join (fixed_cuts_2552411 hrh)
  have h := h.join (fixed_cuts_2665388 hrh)
  have h := h.join (fixed_cuts_2796126 hrh)
  have h := h.join (fixed_cuts_2815169 hrh)
  have h := h.join (fixed_cuts_2950016 hrh)
  have h := h.join (fixed_cuts_3091801 hrh)
  have h := h.join (fixed_cuts_3113347 hrh)
  have h := h.join (fixed_cuts_3259578 hrh)
  have h := h.join (fixed_cuts_3429277 hrh)
  have h := h.join (fixed_cuts_3446703 hrh)
  have h := h.join (fixed_cuts_3609923 hrh)
  have h := h.join (fixed_cuts_3787904 hrh)
  have h := h.join (fixed_cuts_3805209 hrh)
  have h := h.join (fixed_cuts_3989295 hrh)
  have h := h.join (fixed_cuts_4188161 hrh)
  have h := h.join (fixed_cuts_4208093 hrh)
  have h := h.join (fixed_cuts_4409218 hrh)
  have h := h.join (fixed_cuts_4628170 hrh)
  have h := h.join (fixed_cuts_4639207 hrh)
  exact h

end PseudoPrime.PrimeTestBounds.MillerRabin
