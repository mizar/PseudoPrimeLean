/-
Copyright (c) 2026 Mizar. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mizar
-/

module

public import PseudoPrime.PrimeTestBounds.MillerRabin.UniformPrincipalUpperRows
import all PseudoPrime.PrimeTestBounds.MillerRabin.UniformPrincipalUpperRows

/-! # Principal upper bound at 56 on (73, 113] -/

namespace PseudoPrime.PrimeTestBounds.MillerRabin

/-- Logarithm, coordinate, root and exponential inputs for the local weight check. -/
private noncomputable def rows : List (UpperRow 1000 1000000) :=
  [⟨56, 79, 0, 343, 346, 2461, 2465, 8888, 11716522197, 7283⟩,
    ⟨56, 81, 1, 368, 371, 2434, 2438, 9000, 11404408588, 6994⟩,
    ⟨56, 83, 1, 392, 395, 2408, 2412, 9110, 11111715464, 6721⟩,
    ⟨56, 89, 1, 462, 465, 2332, 2337, 9433, 10298517973, 5980⟩,
    ⟨56, 97, 1, 548, 551, 2239, 2244, 9848, 9383942643, 5131⟩,
    ⟨56, 101, 1, 588, 591, 2196, 2200, 10049, 8988985537, 4755⟩,
    ⟨56, 103, 1, 608, 611, 2175, 2179, 10148, 8802185112, 4583⟩,
    ⟨56, 107, 1, 646, 649, 2134, 2138, 10344, 8448593677, 4260⟩,
    ⟨56, 109, 1, 664, 667, 2114, 2118, 10440, 8281300315, 4109⟩,
    ⟨56, 113, 1, 701, 704, 2074, 2078, 10630, 7956585884, 3818⟩]

/-- The principal sum at 56 on (73, 113] is at most the rational sum of
the checked logarithm and weight products. Only the left interval includes a shared endpoint. -/
public theorem quarter_segment56_3 :
    principalSegment 56 73 113 ≤ ((8797533016107 / 40000000000000 : ℚ) : ℝ) := by
  exact
    principal_segment_of_keys (by decide) (by decide) rows (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel)

end PseudoPrime.PrimeTestBounds.MillerRabin
