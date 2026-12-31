/-
Copyright (c) 2026 Mizar. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mizar
-/

module

public import PseudoPrime.PrimeTestBounds.MillerRabin.FixedShortSummary
import all PseudoPrime.PrimeTestBounds.MillerRabin.FixedShortPageSum
import all PseudoPrime.PrimeTestBounds.MillerRabin.PackedBlockProduct
import all PseudoPrime.PrimeTestBounds.MillerRabin.FixedShortSummary
import all PseudoPrime.PrimeTestBounds.MillerRabin.FixedShortPowers
import all PseudoPrime.PrimeTestBounds.MillerRabin.FixedShortMask
import all PseudoPrime.PrimeTestBounds.MillerRabin.FixedShortEnumeration
import all PseudoPrime.AnalyticNumberTheory.ThetaLeeNosal.JointPackedMask
import all PseudoPrime.AnalyticNumberTheory.ThetaLeeNosal.ThetaPackedBasis4096

/-! # Certified endpoint weights for the direct prime-power sum -/

public section

namespace PseudoPrime.PrimeTestBounds.MillerRabin

/-- Distribute the 168 small primes among 38 pages. Each pair
of endpoint weights contributes at its own two knot indices. -/
private def smallPages : List ℤ :=
  meshPageSum directSmall (fun p ↦ directRecord p 1) 0

/-- Formal encoding of the 168 small primes in radix 2^96. Projection
reads the pages directly and needs no reduction of the full integer. -/
def meshWeights22 : ℤ :=
  blockEval meshPageBase smallPages

/-- Verify all 168 records of batch 22, including the weight sum,
the positions and the rounding allowance. Only the scalar totals require reduction. -/
theorem mesh_weights_22 :
    (∑ p ∈ directSmall, (directRecord p 1).summary 0) =
      (11314831560667501948426, meshWeights22, 584725689) := by
  exact mesh_summary_pages directSmall (fun p ↦ directRecord p 1) 0 (by decide) (by decide +kernel)

end PseudoPrime.PrimeTestBounds.MillerRabin
