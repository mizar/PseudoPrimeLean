/-
Copyright (c) 2026 Mizar. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mizar
-/

module

public import PseudoPrime.PrimeTestBounds.MillerRabin.QuarterPrincipalEulerUpper

/-! # Principal upper bound at 141 on (1933, 1974] -/

namespace PseudoPrime.PrimeTestBounds.MillerRabin

/-- Logarithm, coordinate, root and exponential inputs for the local weight check. -/
private noncomputable def rows : List (UpperRow 1000 1000000) :=
  [⟨141, 1949, 4, 2625, 2628, (-4), 0, 44147, 996007959, 0⟩,
    ⟨141, 1951, 4, 2626, 2629, (-5), 0, 44170, 995012449, 0⟩,
    ⟨141, 1973, 4, 2637, 2640, (-17), 0, 44418, 983143655, 0⟩]

/-- The principal sum at 141 on (1933, 1974] is at most the rational sum of
the checked logarithm and weight products. Only the left interval includes a shared endpoint. -/
public theorem quarter_segment141_13 : principalSegment 141 1933 1974 ≤ ((0 / 1 : ℚ) : ℝ) := by
  exact
    principalSegment_euler_le (by decide) (by decide) rows (by decide +kernel) (by decide +kernel)
      (by decide +kernel)

end PseudoPrime.PrimeTestBounds.MillerRabin
