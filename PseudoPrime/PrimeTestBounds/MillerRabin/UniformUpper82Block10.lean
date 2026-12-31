/-
Copyright (c) 2026 Mizar. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mizar
-/

module

public import PseudoPrime.PrimeTestBounds.MillerRabin.UniformPrincipalUpperRows
import all PseudoPrime.PrimeTestBounds.MillerRabin.UniformPrincipalUpperRows

/-! # Principal upper bound at 82 on (1097, 1148] -/

namespace PseudoPrime.PrimeTestBounds.MillerRabin

/-- Logarithm, coordinate, root and exponential inputs for the local weight check. -/
private def rows : List (UpperRow 1000000 100000000) :=
  [⟨82, 1103, 4, 2599068, 2599071, 28003, 28007, 33211443, 1028398768, 1⟩,
    ⟨82, 1109, 4, 2604493, 2604496, 22144, 22148, 33301651, 1022390997, 1⟩,
    ⟨82, 1117, 4, 2611681, 2611684, 14381, 14385, 33421549, 1014484902, 1⟩,
    ⟨82, 1123, 4, 2617038, 2617041, 8595, 8599, 33511192, 1008632042, 1⟩,
    ⟨82, 1129, 4, 2622367, 2622370, 2840, 2844, 33600595, 1002844035, 1⟩]

/-- The principal sum at 82 on (1097, 1148] is at most the rational sum of
the checked logarithm and weight products. Only the left interval includes a shared endpoint. -/
public theorem uniform_segment82_10 :
    principalSegment 82 1097 1148 ≤ ((17544129 / 50000000000000 : ℚ) : ℝ) := by
  exact
    principal_segment_of_keys (by decide) (by decide) rows (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel)

end PseudoPrime.PrimeTestBounds.MillerRabin
