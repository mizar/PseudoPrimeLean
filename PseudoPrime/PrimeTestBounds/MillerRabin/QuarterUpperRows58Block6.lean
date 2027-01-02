/-
Copyright (c) 2026 Mizar. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mizar
-/

module

public import PseudoPrime.PrimeTestBounds.MillerRabin.UniformPrincipalUpperRows
import all PseudoPrime.PrimeTestBounds.MillerRabin.UniformPrincipalUpperRows

/-! # Principal upper bound at 58 on (719, 812] -/

namespace PseudoPrime.PrimeTestBounds.MillerRabin

/-- Logarithm, coordinate, root and exponential inputs for the local weight check. -/
private noncomputable def rows : List (UpperRow 1000 1000000) :=
  [⟨58, 727, 4, 2527, 2530, 102, 106, 26962, 1107383471, 1⟩,
    ⟨58, 729, 4, 2530, 2533, 99, 103, 27000, 1104066298, 1⟩,
    ⟨58, 733, 4, 2535, 2538, 93, 98, 27073, 1097461732, 1⟩,
    ⟨58, 739, 4, 2543, 2546, 85, 89, 27184, 1088717065, 1⟩,
    ⟨58, 743, 4, 2549, 2552, 78, 83, 27258, 1081122658, 1⟩,
    ⟨58, 751, 4, 2559, 2562, 68, 72, 27404, 1070365307, 1⟩,
    ⟨58, 757, 4, 2567, 2570, 59, 63, 27513, 1060775238, 1⟩,
    ⟨58, 761, 4, 2573, 2576, 52, 57, 27586, 1053375741, 1⟩,
    ⟨58, 769, 4, 2583, 2586, 42, 46, 27730, 1042894478, 1⟩,
    ⟨58, 773, 4, 2588, 2591, 36, 40, 27802, 1036655845, 1⟩,
    ⟨58, 787, 4, 2606, 2609, 17, 21, 28053, 1017145321, 1⟩,
    ⟨58, 797, 4, 2619, 2622, 3, 7, 28231, 1003004504, 1⟩,
    ⟨58, 809, 4, 2634, 2637, (-13), 0, 28442, 987084105, 0⟩,
    ⟨58, 811, 4, 2636, 2639, (-16), 0, 28478, 984127291, 0⟩]

/-- The principal sum at 58 on (719, 812] is at most the rational sum of
the checked logarithm and weight products. Only the left interval includes a shared endpoint. -/
public theorem quarter_segment58_6 :
    principalSegment 58 719 812 ≤ ((2961221347 / 40000000000000 : ℚ) : ℝ) := by
  exact
    principal_segment_of_keys (by decide) (by decide) rows (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel)

end PseudoPrime.PrimeTestBounds.MillerRabin
