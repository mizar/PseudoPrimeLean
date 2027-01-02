/-
Copyright (c) 2026 Mizar. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mizar
-/

module

public import PseudoPrime.PrimeTestBounds.MillerRabin.QuarterPrincipalEulerUpper

/-! # Principal upper bound at 184 on (2467, 2576] -/

namespace PseudoPrime.PrimeTestBounds.MillerRabin

/-- Logarithm, coordinate, root and exponential inputs for the local weight check. -/
private noncomputable def rows : List (UpperRow 1000 1000000) :=
  [⟨184, 2473, 4, 2597, 2600, 27, 31, 49729, 1027367802, 1⟩,
    ⟨184, 2477, 4, 2598, 2601, 25, 30, 49769, 1025315120, 1⟩,
    ⟨184, 2503, 4, 2609, 2612, 14, 18, 50029, 1014098458, 1⟩,
    ⟨184, 2521, 4, 2616, 2619, 6, 10, 50209, 1006018036, 1⟩,
    ⟨184, 2531, 4, 2620, 2623, 2, 6, 50309, 1002002001, 1⟩,
    ⟨184, 2539, 4, 2623, 2626, (-2), 3, 50388, 998001968, 1⟩,
    ⟨184, 2543, 4, 2625, 2628, (-4), 0, 50428, 996007959, 0⟩,
    ⟨184, 2549, 4, 2627, 2630, (-6), 0, 50487, 994017934, 0⟩,
    ⟨184, 2551, 4, 2628, 2631, (-7), 0, 50507, 993024412, 0⟩,
    ⟨184, 2557, 4, 2630, 2633, (-9), 0, 50566, 991040349, 0⟩]

/-- The principal sum at 184 on (2467, 2576] is at most the rational sum of
the checked logarithm and weight products. Only the left interval includes a shared endpoint. -/
public theorem quarter_segment184_16 :
    principalSegment 184 2467 2576 ≤ ((469615422751645199 / 10000000000000000000000 : ℚ) : ℝ) := by
  exact
    principalSegment_euler_le (by decide) (by decide) rows (by decide +kernel) (by decide +kernel)
      (by decide +kernel)

end PseudoPrime.PrimeTestBounds.MillerRabin
