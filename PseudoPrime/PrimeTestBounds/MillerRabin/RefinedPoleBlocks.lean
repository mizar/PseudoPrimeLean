/-
Copyright (c) 2026 Mizar. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mizar
-/

module

public import PseudoPrime.Analysis.IntegerIntervals
public import PseudoPrime.PrimeTestBounds.MillerRabin.RefinedSplinePoleCertificate
import all PseudoPrime.PrimeTestBounds.MillerRabin.RefinedSplinePoleCertificate

/-! # Assemble checked Horner intervals for the pole bound -/

namespace PseudoPrime.PrimeTestBounds.MillerRabin

public section

/-- A checked Horner block relates its incoming and outgoing integer intervals. -/
def PoleBlock (positive : Bool) (i len : ℕ) (incoming outgoing : Analysis.IntegerInterval) : Prop :=
  refinedMassBlock refinedPoleScale (refinedPoleRatio positive)
    (refinedPoleRow refinedPoleScale) i len incoming = outgoing

/-- Glue adjacent blocks at their common interval. -/
theorem pole_block_append {positive : Bool} {i m n : ℕ}
    {incoming middle outgoing : Analysis.IntegerInterval}
    (hl : PoleBlock positive i m middle outgoing)
    (hr : PoleBlock positive (i + m) n incoming middle) :
    PoleBlock positive i (m + n) incoming outgoing := by
  unfold PoleBlock at hl hr ⊢
  rw [refined_mass_block_append, hr, hl]

/-- Finalize the Horner evaluation by applying the first exponential weight. -/
def poleFinalize (positive : Bool) (outgoing : Analysis.IntegerInterval) : ℤ :=
  (Analysis.roundedProduct refinedPoleScale
    (Analysis.roundedProduct refinedPoleScale
      (refinedPoleHalfFirst positive) (refinedPoleHalfFirst positive)) outgoing).lower

/-- A checked full block computes the actual lower endpoint after scaling. -/
theorem pole_block_finish {positive : Bool} {outgoing : Analysis.IntegerInterval}
    (h : PoleBlock positive 0 289281 ⟨0, 0⟩ outgoing) :
    (refinedPoleFixed positive).lower = poleFinalize positive outgoing := by
  unfold PoleBlock at h
  unfold refinedPoleFixed refinedPoleInterval poleFinalize
  rw [h]

end
end PseudoPrime.PrimeTestBounds.MillerRabin
