/-
Copyright (c) 2026 Mizar. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mizar
-/

module

public import PseudoPrime.PrimeTestBounds.MillerRabin.UniformPrincipalUpperRows
import all PseudoPrime.PrimeTestBounds.MillerRabin.UniformPrincipalUpperRows

/-! # Principal upper bound at 96 on (1259, 1344] -/

namespace PseudoPrime.PrimeTestBounds.MillerRabin

/-- Logarithm, coordinate, root and exponential inputs for the local weight check. -/
private def rows : List (UpperRow 1000000 100000000) :=
  [⟨96, 1277, 4, 2587919, 2587922, 40044, 40048, 35735136, 1040856568, 1⟩,
    ⟨96, 1279, 4, 2589484, 2589487, 38354, 38358, 35763109, 1039099007, 1⟩,
    ⟨96, 1283, 4, 2592607, 2592610, 34981, 34985, 35818989, 1035600031, 1⟩,
    ⟨96, 1289, 4, 2597272, 2597275, 29943, 29947, 35902646, 1030395798, 1⟩,
    ⟨96, 1291, 4, 2598823, 2598826, 28267, 28272, 35930488, 1028670301, 1⟩,
    ⟨96, 1297, 4, 2603459, 2603462, 23261, 23265, 36013886, 1023533646, 1⟩,
    ⟨96, 1301, 4, 2606539, 2606542, 19934, 19938, 36069377, 1020134008, 1⟩,
    ⟨96, 1303, 4, 2608075, 2608078, 18275, 18279, 36097091, 1018443008, 1⟩,
    ⟨96, 1307, 4, 2611140, 2611143, 14965, 14969, 36152454, 1015077535, 1⟩,
    ⟨96, 1319, 4, 2620279, 2620282, 5095, 5099, 36318039, 1005108001, 1⟩,
    ⟨96, 1321, 4, 2621795, 2621798, 3458, 3462, 36345563, 1003463984, 1⟩,
    ⟨96, 1327, 4, 2626326, 2626329, (-1436), 0, 36428011, 998564999, 0⟩,
    ⟨96, 1331, 4, 2629336, 2629339, (-4687), 0, 36482872, 995323936, 0⟩]

/-- The principal sum at 96 on (1259, 1344] is at most the rational sum of
the checked logarithm and weight products. Only the left interval includes a shared endpoint. -/
public theorem uniform_segment96_11 :
    principalSegment 96 1259 1344 ≤ ((9855657 / 12500000000000 : ℚ) : ℝ) := by
  exact
    principal_segment_of_keys (by decide) (by decide) rows (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel)

end PseudoPrime.PrimeTestBounds.MillerRabin
