/-
Copyright (c) 2026 Mizar. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mizar
-/

module

public import PseudoPrime.PrimeTestBounds.MillerRabin.RefinedSampleMassCertificate
public import PseudoPrime.PrimeTestBounds.MillerRabin.RefinedClipMassCertificate
import all PseudoPrime.PrimeTestBounds.MillerRabin.RefinedComputedInput
import all PseudoPrime.PrimeTestBounds.MillerRabin.RefinedConvolutionWindow

/-! # Candidate Horner evaluations for the two parts of the factored mass -/

public section
namespace PseudoPrime.PrimeTestBounds.MillerRabin

/-- Check the weighted heights on a window of the computed sample word.
The incoming interval accounts for the weighted heights to its right. -/
noncomputable def refinedSamplePackedCheck (start len : ℕ)
    (acc : Analysis.IntegerInterval) : Analysis.IntegerInterval :=
  refinedSampleHorner (refinedDigitWindow computedSampleWord start len) len acc

/-- Check the clipping scores on a window of the binary convolution. The first
window is left-padded by zeroes; later windows read the preceding three coefficients. -/
noncomputable def refinedClipPackedCheck (start len : ℕ)
    (acc : Analysis.IntegerInterval) : Analysis.IntegerInterval :=
  let word := computedSampleWord % (2 ^ 128) ^ (start + len + 1)
  if start = 0 then refinedClipStreamInitial word len acc
  else refinedClipStream word start len acc

end PseudoPrime.PrimeTestBounds.MillerRabin
