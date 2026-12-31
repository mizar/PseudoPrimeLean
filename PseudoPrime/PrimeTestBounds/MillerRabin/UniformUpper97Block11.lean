/-
Copyright (c) 2026 Mizar. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mizar
-/

module

public import PseudoPrime.PrimeTestBounds.MillerRabin.UniformPrincipalUpperRows
import all PseudoPrime.PrimeTestBounds.MillerRabin.UniformPrincipalUpperRows

/-! # Principal upper bound at 97 on (1259, 1358] -/

namespace PseudoPrime.PrimeTestBounds.MillerRabin

/-- Logarithm, coordinate, root and exponential inputs for the local weight check. -/
private def rows : List (UpperRow 1000000 100000000) :=
  [⟨97, 1277, 4, 2577556, 2577559, 51236, 51240, 35735136, 1052571268, 1⟩,
    ⟨97, 1279, 4, 2579121, 2579124, 49546, 49550, 35763109, 1050793926, 1⟩,
    ⟨97, 1283, 4, 2582244, 2582247, 46173, 46177, 35818989, 1047255568, 1⟩,
    ⟨97, 1289, 4, 2586910, 2586913, 41133, 41138, 35902646, 1041990678, 1⟩,
    ⟨97, 1291, 4, 2588460, 2588463, 39459, 39464, 35930488, 1040247846, 1⟩,
    ⟨97, 1297, 4, 2593097, 2593100, 34452, 34456, 36013886, 1035052343, 1⟩,
    ⟨97, 1301, 4, 2596176, 2596179, 31126, 31130, 36069377, 1031615477, 1⟩,
    ⟨97, 1303, 4, 2597712, 2597715, 29467, 29472, 36097091, 1029905447, 1⟩,
    ⟨97, 1307, 4, 2600777, 2600780, 26157, 26161, 36152454, 1026502095, 1⟩,
    ⟨97, 1319, 4, 2609917, 2609920, 16286, 16290, 36318039, 1016419337, 1⟩,
    ⟨97, 1321, 4, 2611432, 2611435, 14650, 14654, 36345563, 1014757836, 1⟩,
    ⟨97, 1327, 4, 2615964, 2615967, 9755, 9759, 36428011, 1009802734, 1⟩,
    ⟨97, 1331, 4, 2618973, 2618976, 6505, 6510, 36482872, 1006526202, 1⟩]

/-- The principal sum at 97 on (1259, 1358] is at most the rational sum of
the checked logarithm and weight products. Only the left interval includes a shared endpoint. -/
public theorem uniform_segment97_11 :
    principalSegment 97 1259 1358 ≤ ((88433831 / 100000000000000 : ℚ) : ℝ) := by
  exact
    principal_segment_of_keys (by decide) (by decide) rows (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel)

end PseudoPrime.PrimeTestBounds.MillerRabin
