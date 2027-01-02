/-
Copyright (c) 2026 Mizar. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mizar
-/

module

public import PseudoPrime.PrimeTestBounds.MillerRabin.QuarterPrincipalEulerUpper

/-! # Principal upper bound at 184 on (2113, 2293] -/

namespace PseudoPrime.PrimeTestBounds.MillerRabin

/-- Logarithm, coordinate, root and exponential inputs for the local weight check. -/
private noncomputable def rows : List (UpperRow 1000 1000000) :=
  [⟨184, 2129, 4, 2447, 2450, 189, 193, 46141, 1208040950, 1⟩,
    ⟨184, 2131, 4, 2448, 2451, 187, 192, 46162, 1205627283, 1⟩,
    ⟨184, 2137, 4, 2451, 2454, 184, 188, 46227, 1202015820, 1⟩,
    ⟨184, 2141, 4, 2453, 2456, 182, 186, 46270, 1199614192, 1⟩,
    ⟨184, 2143, 4, 2454, 2457, 181, 185, 46292, 1198415177, 1⟩,
    ⟨184, 2153, 4, 2458, 2461, 177, 181, 46400, 1193631091, 1⟩,
    ⟨184, 2161, 4, 2462, 2465, 172, 177, 46486, 1187677830, 1⟩,
    ⟨184, 2179, 4, 2470, 2473, 164, 168, 46679, 1178214313, 1⟩,
    ⟨184, 2187, 4, 2474, 2477, 159, 164, 46765, 1172337944, 1⟩,
    ⟨184, 2197, 4, 2478, 2481, 155, 159, 46872, 1167657958, 1⟩,
    ⟨184, 2203, 4, 2481, 2484, 152, 156, 46936, 1164160235, 1⟩,
    ⟨184, 2207, 4, 2483, 2486, 150, 154, 46978, 1161834240, 1⟩,
    ⟨184, 2209, 4, 2484, 2487, 149, 153, 47000, 1160672986, 1⟩,
    ⟨184, 2213, 4, 2486, 2489, 146, 151, 47042, 1157196186, 1⟩,
    ⟨184, 2221, 4, 2489, 2492, 143, 147, 47127, 1153729799, 1⟩,
    ⟨184, 2237, 4, 2496, 2499, 136, 140, 47296, 1145681891, 1⟩,
    ⟨184, 2239, 4, 2497, 2500, 135, 139, 47318, 1144536782, 1⟩,
    ⟨184, 2243, 4, 2499, 2502, 132, 137, 47360, 1141108317, 1⟩,
    ⟨184, 2251, 4, 2503, 2506, 128, 132, 47444, 1136553001, 1⟩,
    ⟨184, 2267, 4, 2510, 2513, 120, 125, 47613, 1127496851, 1⟩,
    ⟨184, 2269, 4, 2511, 2514, 119, 124, 47634, 1126369915, 1⟩,
    ⟨184, 2273, 4, 2512, 2515, 118, 123, 47675, 1125244109, 1⟩,
    ⟨184, 2281, 4, 2516, 2519, 114, 118, 47759, 1120752124, 1⟩,
    ⟨184, 2287, 4, 2519, 2522, 111, 115, 47822, 1117394905, 1⟩,
    ⟨184, 2293, 4, 2521, 2524, 109, 113, 47885, 1115162349, 1⟩]

/-- The principal sum at 184 on (2113, 2293] is at most the rational sum of
the checked logarithm and weight products. Only the left interval includes a shared endpoint. -/
public theorem quarter_segment184_14 :
    principalSegment 184 2113 2293 ≤ ((353880957737194429 / 2000000000000000000000 : ℚ) : ℝ) := by
  exact
    principalSegment_euler_le (by decide) (by decide) rows (by decide +kernel) (by decide +kernel)
      (by decide +kernel)

end PseudoPrime.PrimeTestBounds.MillerRabin
