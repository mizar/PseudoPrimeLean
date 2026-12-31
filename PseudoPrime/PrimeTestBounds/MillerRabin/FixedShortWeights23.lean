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

/-- Distribute the 132 proper prime powers among 38 pages. Each pair
of endpoint weights contributes at its own two knot indices. -/
private def powerPages : List ℤ :=
  meshPageSum directPowers (fun x ↦ directRecord x.2 x.1) 0

/-- Formal encoding of the 132 proper prime powers in radix 2^96. Projection
reads the pages directly and needs no reduction of the full integer. -/
def meshWeights23 : ℤ :=
  blockEval meshPageBase powerPages

/-- Verify all 132 records of batch 23, including the weight sum,
the positions and the rounding allowance. Only the scalar totals require reduction. -/
theorem mesh_weights_23 :
    (∑ x ∈ directPowers, (directRecord x.2 x.1).summary 0) =
      (1382474659676224372701, meshWeights23, 96485306) := by
  exact
    mesh_summary_pages directPowers (fun x ↦ directRecord x.2 x.1) 0 (by decide) (by decide +kernel)

end PseudoPrime.PrimeTestBounds.MillerRabin
