/-
Copyright (c) 2026 Mizar. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mizar
-/

module

public import PseudoPrime.PrimeTestBounds.MillerRabin.QuarterPrincipalEulerUpper

/-! # Principal upper bound at 184 on (157, 277] -/

namespace PseudoPrime.PrimeTestBounds.MillerRabin

/-- Logarithm, coordinate, root and exponential inputs for the local weight check. -/
private noncomputable def rows : List (UpperRow 1000 1000000) :=
  [⟨184, 163, 0, 120, 123, 2964, 2968, 12767, 19375318217, 7759⟩,
    ⟨184, 167, 0, 95, 98, 2937, 2941, 12922, 18859183800, 7524⟩,
    ⟨184, 169, 0, 84, 87, 2925, 2929, 13000, 18634226037, 7416⟩,
    ⟨184, 173, 0, 60, 63, 2899, 2904, 13152, 18155980295, 7208⟩,
    ⟨184, 179, 0, 26, 29, 2863, 2867, 13379, 17513990159, 6889⟩,
    ⟨184, 181, 0, 15, 18, 2851, 2855, 13453, 17305078259, 6790⟩,
    ⟨184, 191, 0, 36, 39, 2792, 2797, 13820, 16313614412, 6328⟩,
    ⟨184, 193, 0, 46, 49, 2782, 2786, 13892, 16151291236, 6234⟩,
    ⟨184, 197, 0, 67, 70, 2759, 2763, 14035, 15784050990, 6058⟩,
    ⟨184, 199, 0, 77, 80, 2748, 2752, 14106, 15611377873, 5974⟩,
    ⟨184, 211, 0, 135, 138, 2685, 2690, 14525, 14658201368, 5513⟩,
    ⟨184, 223, 0, 191, 194, 2625, 2629, 14933, 13804574175, 5077⟩,
    ⟨184, 227, 0, 209, 212, 2606, 2610, 15066, 13544763284, 4946⟩,
    ⟨184, 229, 0, 217, 220, 2597, 2601, 15132, 13423407336, 4884⟩,
    ⟨184, 233, 0, 235, 238, 2577, 2582, 15264, 13157606059, 4762⟩,
    ⟨184, 239, 0, 260, 263, 2550, 2555, 15459, 12807103772, 4583⟩,
    ⟨184, 241, 0, 268, 271, 2542, 2546, 15524, 12705055675, 4520⟩,
    ⟨184, 243, 0, 277, 280, 2532, 2536, 15588, 12578638262, 4459⟩,
    ⟨184, 251, 0, 309, 312, 2498, 2502, 15842, 12158153311, 4243⟩,
    ⟨184, 256, 0, 329, 332, 2476, 2480, 16000, 11893594753, 4109⟩,
    ⟨184, 257, 0, 333, 336, 2472, 2476, 16031, 11846115396, 4084⟩,
    ⟨184, 263, 1, 356, 359, 2447, 2451, 16217, 11553633764, 3935⟩,
    ⟨184, 269, 1, 378, 381, 2423, 2427, 16401, 11279647539, 3794⟩,
    ⟨184, 271, 1, 386, 389, 2414, 2419, 16462, 11178586171, 3751⟩,
    ⟨184, 277, 1, 408, 411, 2391, 2395, 16643, 10924412884, 3612⟩]

/-- The principal sum at 184 on (157, 277] is at most the rational sum of
the checked logarithm and weight products. Only the left interval includes a shared endpoint. -/
public theorem quarter_segment184_2 :
    principalSegment 184 157 277 ≤ ((1648528076940703968263 / 2500000000000000000000 : ℚ) : ℝ) := by
  exact
    principalSegment_euler_le (by decide) (by decide) rows (by decide +kernel) (by decide +kernel)
      (by decide +kernel)

end PseudoPrime.PrimeTestBounds.MillerRabin
