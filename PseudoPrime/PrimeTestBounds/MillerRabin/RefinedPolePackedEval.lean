/-
Copyright (c) 2026 Mizar. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mizar
-/

module

public import PseudoPrime.PrimeTestBounds.MillerRabin.RefinedSplinePoleCertificate
import all PseudoPrime.PrimeTestBounds.MillerRabin.RefinedSplinePoleCertificate
import all PseudoPrime.PrimeTestBounds.MillerRabin.RefinedComputedInput
import all PseudoPrime.PrimeTestBounds.MillerRabin.RefinedConvolutionWindow
import all PseudoPrime.PrimeTestBounds.MillerRabin.RefinedBinaryConvolution

/-! # Evaluate candidate windows for the positive pole moment -/

namespace PseudoPrime.PrimeTestBounds.MillerRabin

/-- The integer height read from digit `j`, at the pole's fixed-point scale. -/
def polePackedRow (bits j : ℕ) : Analysis.IntegerInterval :=
  let z := ((refinedBinaryDigit bits j : ℤ) - 2000000000000000) * refinedPoleScale
  ⟨z, z⟩

public section

/-- Evaluate the selected candidate window using outward integer interval arithmetic.
Soundness uses the separate proof that the computed word matches the spline input. -/
noncomputable def refinedPoleCheckPacked (start len : ℕ) (acc : Analysis.IntegerInterval) :
    Analysis.IntegerInterval :=
  refinedMassBlock refinedPoleScale (refinedPoleRatio true)
    (polePackedRow (refinedDigitWindow computedSampleWord start len)) 0 len acc

end

end PseudoPrime.PrimeTestBounds.MillerRabin
