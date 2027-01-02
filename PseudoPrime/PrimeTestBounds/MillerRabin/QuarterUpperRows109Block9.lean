/-
Copyright (c) 2026 Mizar. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mizar
-/

module

public import PseudoPrime.PrimeTestBounds.MillerRabin.QuarterPrincipalEulerUpper

/-! # Principal upper bound at 109 on (1217, 1399] -/

namespace PseudoPrime.PrimeTestBounds.MillerRabin

/-- Logarithm, coordinate, root and exponential inputs for the local weight check. -/
private noncomputable def rows : List (UpperRow 1000 1000000) :=
  [⟨109, 1223, 3, 2416, 2419, 222, 226, 34971, 1248571376, 1⟩,
    ⟨109, 1229, 3, 2421, 2424, 217, 221, 35057, 1242344099, 1⟩,
    ⟨109, 1231, 3, 2423, 2426, 214, 219, 35085, 1238622653, 1⟩,
    ⟨109, 1237, 4, 2428, 2431, 209, 213, 35171, 1232444996, 1⟩,
    ⟨109, 1249, 4, 2437, 2440, 199, 204, 35341, 1220181964, 1⟩,
    ⟨109, 1259, 4, 2445, 2448, 191, 195, 35482, 1210459449, 1⟩,
    ⟨109, 1277, 4, 2459, 2462, 176, 180, 35735, 1192438057, 1⟩,
    ⟨109, 1279, 4, 2461, 2464, 173, 178, 35763, 1188866102, 1⟩,
    ⟨109, 1283, 4, 2464, 2467, 170, 174, 35818, 1185304849, 1⟩,
    ⟨109, 1289, 4, 2469, 2472, 165, 169, 35902, 1179393117, 1⟩,
    ⟨109, 1291, 4, 2470, 2473, 164, 168, 35930, 1178214313, 1⟩,
    ⟨109, 1297, 4, 2475, 2478, 158, 162, 36013, 1171166192, 1⟩,
    ⟨109, 1301, 4, 2478, 2481, 155, 159, 36069, 1167657958, 1⟩,
    ⟨109, 1303, 4, 2480, 2483, 153, 157, 36097, 1165324976, 1⟩,
    ⟨109, 1307, 4, 2483, 2486, 150, 154, 36152, 1161834240, 1⟩,
    ⟨109, 1319, 4, 2492, 2495, 140, 144, 36318, 1150273797, 1⟩,
    ⟨109, 1321, 4, 2493, 2496, 139, 143, 36345, 1149124099, 1⟩,
    ⟨109, 1327, 4, 2498, 2501, 133, 138, 36428, 1142249996, 1⟩,
    ⟨109, 1331, 4, 2501, 2504, 130, 134, 36482, 1138828381, 1⟩,
    ⟨109, 1361, 4, 2523, 2526, 106, 111, 36891, 1111821874, 1⟩,
    ⟨109, 1367, 4, 2528, 2531, 101, 105, 36972, 1106276639, 1⟩,
    ⟨109, 1369, 4, 2529, 2532, 100, 104, 37000, 1105170916, 1⟩,
    ⟨109, 1373, 4, 2532, 2535, 97, 101, 37054, 1101860372, 1⟩,
    ⟨109, 1381, 4, 2538, 2541, 90, 94, 37161, 1094174282, 1⟩,
    ⟨109, 1399, 4, 2551, 2554, 76, 80, 37403, 1078962573, 1⟩]

/-- The principal sum at 109 on (1217, 1399] is at most the rational sum of
the checked logarithm and weight products. Only the left interval includes a shared endpoint. -/
public theorem quarter_segment109_9 :
    principalSegment 109 1217 1399 ≤ ((85453561385479681 / 500000000000000000000 : ℚ) : ℝ) := by
  exact
    principalSegment_euler_le (by decide) (by decide) rows (by decide +kernel) (by decide +kernel)
      (by decide +kernel)

end PseudoPrime.PrimeTestBounds.MillerRabin
