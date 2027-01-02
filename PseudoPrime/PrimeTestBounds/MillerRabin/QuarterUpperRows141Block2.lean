/-
Copyright (c) 2026 Mizar. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mizar
-/

module

public import PseudoPrime.PrimeTestBounds.MillerRabin.QuarterPrincipalEulerUpper

/-! # Principal upper bound at 141 on (157, 277] -/

namespace PseudoPrime.PrimeTestBounds.MillerRabin

/-- Logarithm, coordinate, root and exponential inputs for the local weight check. -/
private noncomputable def rows : List (UpperRow 1000 1000000) :=
  [⟨141, 163, 0, 143, 146, 2677, 2681, 12767, 14541403571, 6218⟩,
    ⟨141, 167, 0, 168, 171, 2650, 2654, 12922, 14154038632, 6000⟩,
    ⟨141, 169, 0, 180, 183, 2637, 2641, 13000, 13971226982, 5895⟩,
    ⟨141, 173, 0, 203, 206, 2612, 2616, 13152, 13626276158, 5697⟩,
    ⟨141, 179, 0, 237, 240, 2575, 2580, 13379, 13131317148, 5423⟩,
    ⟨141, 181, 0, 248, 251, 2563, 2568, 13453, 12974683027, 5332⟩,
    ⟨141, 191, 0, 302, 305, 2505, 2509, 13820, 12243558955, 4897⟩,
    ⟨141, 193, 0, 312, 315, 2494, 2499, 13892, 12109617831, 4828⟩,
    ⟨141, 197, 0, 333, 336, 2472, 2476, 14035, 11846115396, 4665⟩,
    ⟨141, 199, 0, 343, 346, 2461, 2465, 14106, 11716522197, 4589⟩,
    ⟨141, 211, 1, 402, 405, 2397, 2401, 14525, 10990156395, 4166⟩,
    ⟨141, 223, 1, 457, 460, 2338, 2342, 14933, 10360494828, 3796⟩,
    ⟨141, 227, 1, 475, 478, 2318, 2322, 15066, 10155343285, 3677⟩,
    ⟨141, 229, 1, 483, 486, 2310, 2314, 15132, 10074424644, 3627⟩,
    ⟨141, 233, 1, 501, 504, 2290, 2294, 15264, 9874937669, 3513⟩,
    ⟨141, 239, 1, 526, 529, 2263, 2267, 15459, 9611881590, 3359⟩,
    ⟨141, 241, 1, 535, 538, 2253, 2258, 15524, 9516241769, 3312⟩,
    ⟨141, 243, 1, 543, 546, 2245, 2249, 15588, 9440415547, 3259⟩,
    ⟨141, 251, 1, 575, 578, 2210, 2214, 15842, 9115716384, 3070⟩,
    ⟨141, 256, 1, 595, 598, 2189, 2193, 16000, 8926282359, 2960⟩,
    ⟨141, 257, 1, 599, 602, 2184, 2189, 16031, 8881762338, 2942⟩,
    ⟨141, 263, 1, 622, 625, 2160, 2164, 16217, 8671137650, 2813⟩,
    ⟨141, 269, 1, 644, 647, 2136, 2140, 16401, 8465507777, 2694⟩,
    ⟨141, 271, 1, 652, 655, 2127, 2131, 16462, 8389660029, 2652⟩,
    ⟨141, 277, 1, 674, 677, 2103, 2108, 16643, 8190705195, 2545⟩]

/-- The principal sum at 141 on (157, 277] is at most the rational sum of
the checked logarithm and weight products. Only the left interval includes a shared endpoint. -/
public theorem quarter_segment141_2 :
    principalSegment 141 157 277 ≤ ((1249499539398570030387 / 2500000000000000000000 : ℚ) : ℝ) := by
  exact
    principalSegment_euler_le (by decide) (by decide) rows (by decide +kernel) (by decide +kernel)
      (by decide +kernel)

end PseudoPrime.PrimeTestBounds.MillerRabin
