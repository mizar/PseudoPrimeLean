/-
Copyright (c) 2026 Mizar. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mizar
-/

module

public import PseudoPrime.PrimeTestBounds.MillerRabin.UniformPrincipalUpperRows
import all PseudoPrime.PrimeTestBounds.MillerRabin.UniformPrincipalUpperRows

/-! # Principal upper bound at 52 on (691, 728] -/

namespace PseudoPrime.PrimeTestBounds.MillerRabin

/-- Logarithm, coordinate, root and exponential inputs for the local weight check. -/
private def rows : List (UpperRow 1000000 100000000) :=
  [⟨52, 701, 4, 2601263, 2601266, 25632, 25636, 26476404, 1025963322, 1⟩,
    ⟨52, 709, 4, 2612610, 2612613, 13377, 13382, 26627053, 1013466871, 1⟩,
    ⟨52, 719, 4, 2626616, 2626619, (-1749), 0, 26814175, 998252498, 0⟩,
    ⟨52, 727, 4, 2637681, 2637684, (-13699), 0, 26962937, 986394374, 0⟩]

/-- The principal sum at 52 on (691, 728] is at most the rational sum of
the checked logarithm and weight products. Only the left interval includes a shared endpoint. -/
public theorem uniform_segment52_7 :
    principalSegment 52 691 728 ≤ ((13116363419 / 100000000000000000 : ℚ) : ℝ) := by
  exact
    principal_segment_of_keys (by decide) (by decide) rows (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel)

end PseudoPrime.PrimeTestBounds.MillerRabin
