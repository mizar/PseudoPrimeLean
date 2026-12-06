/-
Copyright (c) 2026 Mizar. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mizar
-/

module

public import PseudoPrime.PrimeTestBounds.MillerRabin.CubicCert.Full
public import PseudoPrime.PrimeTestBounds.MillerRabin.RefinedPackedDecay
import PseudoPrime.PrimeTestBounds.MillerRabin.DecayCert.FullPrefix

/-! # Exact packed input for the refined spline convolution -/

public section
namespace PseudoPrime.PrimeTestBounds.MillerRabin

/-- The certified cubic word, rounded decay sequence, and terminal digit
give all 289,279 shifted samples used in the binary convolution. -/
theorem refined_packed_input_certified :
    refinedBinaryInput = CubicCert.cubicWord + (2 ^ 128) ^ 66560 *
      ((refinedPackDecay 222718 304696347018533).1 +
        (2 ^ 128) ^ 222718 * 2000005767095838) :=
  refined_binary_input_of_intervals CubicCert.cubic_interval_full DecayCert.full_decay_interval

end PseudoPrime.PrimeTestBounds.MillerRabin
