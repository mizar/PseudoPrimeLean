/-
Copyright (c) 2026 Mizar. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mizar
-/

module

public import PseudoPrime.PrimeTestBounds.MillerRabin.UniformPrincipalUpperRows
import all PseudoPrime.PrimeTestBounds.MillerRabin.UniformPrincipalUpperRows

/-! # Principal upper bound at 72 on (971, 1008] -/

namespace PseudoPrime.PrimeTestBounds.MillerRabin

/-- Logarithm, coordinate, root and exponential inputs for the local weight check. -/
private def rows : List (UpperRow 1000000 100000000) :=
  [⟨72, 977, 4, 2607819, 2607822, 18552, 18556, 31256999, 1018725156, 1⟩,
    ⟨72, 983, 4, 2613942, 2613945, 11939, 11943, 31352830, 1012010552, 1⟩,
    ⟨72, 991, 4, 2622047, 2622050, 3186, 3190, 31480152, 1003191080, 1⟩,
    ⟨72, 997, 4, 2628083, 2628086, (-3333), 0, 31575306, 996672517, 0⟩]

/-- The principal sum at 72 on (971, 1008] is at most the rational sum of
the checked logarithm and weight products. Only the left interval includes a shared endpoint. -/
public theorem uniform_segment72_9 :
    principalSegment 72 971 1008 ≤ ((4134762063 / 20000000000000000 : ℚ) : ℝ) := by
  exact
    principal_segment_of_keys (by decide) (by decide) rows (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel)

end PseudoPrime.PrimeTestBounds.MillerRabin
