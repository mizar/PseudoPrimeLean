/-
Copyright (c) 2026 Mizar. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mizar
-/

module

public import PseudoPrime.PrimeTestBounds.MillerRabin.UniformPrincipalUpperRows
import all PseudoPrime.PrimeTestBounds.MillerRabin.UniformPrincipalUpperRows

/-! # Principal upper bound at 56 on (599, 647] -/

namespace PseudoPrime.PrimeTestBounds.MillerRabin

/-- Logarithm, coordinate, root and exponential inputs for the local weight check. -/
private noncomputable def rows : List (UpperRow 1000 1000000) :=
  [⟨56, 601, 3, 2372, 2375, 270, 274, 24515, 1309964448, 1⟩,
    ⟨56, 607, 3, 2382, 2385, 259, 263, 24637, 1295633803, 1⟩,
    ⟨56, 613, 3, 2392, 2395, 248, 252, 24758, 1281459930, 1⟩,
    ⟨56, 617, 3, 2398, 2401, 241, 246, 24839, 1272521033, 1⟩,
    ⟨56, 619, 3, 2401, 2404, 238, 242, 24879, 1268709190, 1⟩,
    ⟨56, 625, 3, 2411, 2414, 227, 232, 25000, 1254829864, 1⟩,
    ⟨56, 631, 3, 2420, 2423, 218, 222, 25119, 1243587065, 1⟩,
    ⟨56, 641, 4, 2436, 2439, 200, 205, 25317, 1221402755, 1⟩,
    ⟨56, 643, 4, 2439, 2442, 197, 201, 25357, 1217744038, 1⟩,
    ⟨56, 647, 4, 2445, 2448, 191, 195, 25436, 1210459449, 1⟩]

/-- The principal sum at 56 on (599, 647] is at most the rational sum of
the checked logarithm and weight products. Only the left interval includes a shared endpoint. -/
public theorem quarter_segment56_13 :
    principalSegment 56 599 647 ≤ ((29768363619 / 500000000000000 : ℚ) : ℝ) := by
  exact
    principal_segment_of_keys (by decide) (by decide) rows (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel)

end PseudoPrime.PrimeTestBounds.MillerRabin
