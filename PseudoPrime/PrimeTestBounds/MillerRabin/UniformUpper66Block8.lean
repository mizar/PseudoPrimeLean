/-
Copyright (c) 2026 Mizar. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mizar
-/

module

public import PseudoPrime.PrimeTestBounds.MillerRabin.UniformPrincipalUpperRows
import all PseudoPrime.PrimeTestBounds.MillerRabin.UniformPrincipalUpperRows

/-! # Principal upper bound at 66 on (829, 924] -/

namespace PseudoPrime.PrimeTestBounds.MillerRabin

/-- Logarithm, coordinate, root and exponential inputs for the local weight check. -/
private def rows : List (UpperRow 1000000 100000000) :=
  [⟨66, 839, 4, 2542554, 2542557, 89038, 89042, 28965496, 1093122191, 1⟩,
    ⟨66, 841, 4, 2544935, 2544938, 86466, 86471, 29000000, 1090314293, 1⟩,
    ⟨66, 853, 4, 2559103, 2559106, 71165, 71169, 29206163, 1073758379, 1⟩,
    ⟨66, 857, 4, 2563782, 2563785, 66112, 66116, 29274562, 1068346363, 1⟩,
    ⟨66, 859, 4, 2566113, 2566116, 63594, 63598, 29308701, 1065659651, 1⟩,
    ⟨66, 863, 4, 2570758, 2570761, 58578, 58582, 29376861, 1060327686, 1⟩,
    ⟨66, 877, 4, 2586851, 2586854, 41197, 41201, 29614185, 1042057369, 1⟩,
    ⟨66, 881, 4, 2591401, 2591404, 36283, 36287, 29681644, 1036949260, 1⟩,
    ⟨66, 883, 4, 2593669, 2593672, 33834, 33838, 29715315, 1034412878, 1⟩,
    ⟨66, 887, 4, 2598189, 2598192, 28952, 28956, 29782545, 1029375182, 1⟩,
    ⟨66, 907, 4, 2620486, 2620489, 4871, 4876, 30116440, 1004882882, 1⟩,
    ⟨66, 911, 4, 2624887, 2624890, 118, 123, 30182776, 1000118006, 1⟩,
    ⟨66, 919, 4, 2633630, 2633633, (-9324), 0, 30315012, 990719303, 0⟩]

/-- The principal sum at 66 on (829, 924] is at most the rational sum of
the checked logarithm and weight products. Only the left interval includes a shared endpoint. -/
public theorem uniform_segment66_8 :
    principalSegment 66 829 924 ≤ ((77871307797 / 100000000000000000 : ℚ) : ℝ) := by
  exact
    principal_segment_of_keys (by decide) (by decide) rows (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel)

end PseudoPrime.PrimeTestBounds.MillerRabin
