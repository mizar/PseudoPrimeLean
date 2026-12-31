/-
Copyright (c) 2026 Mizar. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mizar
-/

module

public import PseudoPrime.PrimeTestBounds.MillerRabin.UniformPrincipalUpperRows
import all PseudoPrime.PrimeTestBounds.MillerRabin.UniformPrincipalUpperRows

/-! # Principal upper bound at 46 on (571, 644] -/

namespace PseudoPrime.PrimeTestBounds.MillerRabin

/-- Logarithm, coordinate, root and exponential inputs for the local weight check. -/
private def rows : List (UpperRow 1000000 100000000) :=
  [⟨46, 577, 4, 2529199, 2529202, 103461, 103466, 24020824, 1109002539, 1⟩,
    ⟨46, 587, 4, 2546382, 2546385, 84904, 84908, 24228082, 1088612552, 1⟩,
    ⟨46, 593, 4, 2556552, 2556555, 73920, 73924, 24351591, 1076720663, 1⟩,
    ⟨46, 599, 4, 2566619, 2566622, 63048, 63052, 24474476, 1065077960, 1⟩,
    ⟨46, 601, 4, 2569952, 2569955, 59448, 59452, 24515301, 1061250573, 1⟩,
    ⟨46, 607, 4, 2579886, 2579889, 48719, 48724, 24637369, 1049925278, 1⟩,
    ⟨46, 613, 4, 2589722, 2589725, 38097, 38101, 24758836, 1038831992, 1⟩,
    ⟨46, 617, 4, 2596226, 2596229, 31072, 31076, 24839484, 1031559771, 1⟩,
    ⟨46, 619, 4, 2599462, 2599465, 27577, 27582, 24879710, 1027960764, 1⟩,
    ⟨46, 625, 4, 2609109, 2609112, 17159, 17163, 25000000, 1017307060, 1⟩,
    ⟨46, 631, 4, 2618663, 2618666, 6840, 6844, 25119713, 1006863445, 1⟩,
    ⟨46, 641, 4, 2634387, 2634390, (-10142), 0, 25317977, 989909226, 0⟩,
    ⟨46, 643, 4, 2637502, 2637505, (-13506), 0, 25357444, 986584766, 0⟩]

/-- The principal sum at 46 on (571, 644] is at most the rational sum of
the checked logarithm and weight products. Only the left interval includes a shared endpoint. -/
public theorem uniform_segment46_6 :
    principalSegment 46 571 644 ≤ ((32824264927 / 50000000000000000 : ℚ) : ℝ) := by
  exact
    principal_segment_of_keys (by decide) (by decide) rows (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel)

end PseudoPrime.PrimeTestBounds.MillerRabin
