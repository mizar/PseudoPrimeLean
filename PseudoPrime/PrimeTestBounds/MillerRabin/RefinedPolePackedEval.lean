/-
Copyright (c) 2026 Mizar. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mizar
-/

module

public import PseudoPrime.PrimeTestBounds.MillerRabin.RefinedSplinePoleCertificate
import all PseudoPrime.PrimeTestBounds.MillerRabin.RefinedSplinePoleCertificate
import all PseudoPrime.PrimeTestBounds.MillerRabin.RefinedSampleGroups
import all PseudoPrime.PrimeTestBounds.MillerRabin.RefinedBinaryConvolution

/-! # Evaluate candidate windows for the positive pole moment -/

namespace PseudoPrime.PrimeTestBounds.MillerRabin

/-- Shift one sample back to its signed height and represent it at the pole scale.
Both endpoints are exact because the height is an integer. -/
private def polePoint (d : ℕ) : Analysis.IntegerInterval :=
  let z := ((d : ℤ) - 2000000000000000) * refinedPoleScale
  ⟨z, z⟩

/-- The scaled height of the digit at local index j in the specified window. -/
def polePackedRow (bits j : ℕ) : Analysis.IntegerInterval :=
  polePoint (refinedBinaryDigit bits j)

public section

/-- Evaluate the selected candidate window using outward integer interval arithmetic.
Soundness uses the separate proof that the computed word matches the spline input. -/
noncomputable def refinedPoleCheckPacked (start len : ℕ) (acc : Analysis.IntegerInterval) :
    Analysis.IntegerInterval :=
  sampledHorner refinedPoleScale (refinedPoleRatio true) start len acc

end

end PseudoPrime.PrimeTestBounds.MillerRabin
