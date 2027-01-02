/-
Copyright (c) 2026 Mizar. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mizar
-/

module

public import PseudoPrime.PrimeTestBounds.MillerRabin.QuarterPrincipalEulerUpper

/-! # Principal upper bound at 141 on (1567, 1741] -/

namespace PseudoPrime.PrimeTestBounds.MillerRabin

/-- Logarithm, coordinate, root and exponential inputs for the local weight check. -/
private noncomputable def rows : List (UpperRow 1000 1000000) :=
  [⟨141, 1571, 3, 2409, 2412, 230, 234, 39635, 1258600007, 1⟩,
    ⟨141, 1579, 3, 2414, 2417, 224, 228, 39736, 1251071017, 1⟩,
    ⟨141, 1583, 3, 2417, 2420, 221, 225, 39786, 1247323428, 1⟩,
    ⟨141, 1597, 4, 2426, 2429, 211, 215, 39962, 1234912353, 1⟩,
    ⟨141, 1601, 4, 2428, 2431, 209, 213, 40012, 1232444996, 1⟩,
    ⟨141, 1607, 4, 2432, 2435, 205, 209, 40087, 1227525064, 1⟩,
    ⟨141, 1609, 4, 2433, 2436, 204, 208, 40112, 1226298152, 1⟩,
    ⟨141, 1613, 4, 2436, 2439, 200, 205, 40162, 1221402755, 1⟩,
    ⟨141, 1619, 4, 2439, 2442, 197, 201, 40236, 1217744038, 1⟩,
    ⟨141, 1621, 4, 2441, 2444, 195, 199, 40261, 1215310984, 1⟩,
    ⟨141, 1627, 4, 2444, 2447, 192, 196, 40336, 1211670515, 1⟩,
    ⟨141, 1637, 4, 2450, 2453, 185, 189, 40459, 1203218437, 1⟩,
    ⟨141, 1657, 4, 2463, 2466, 171, 175, 40706, 1186490746, 1⟩,
    ⟨141, 1663, 4, 2466, 2469, 168, 172, 40779, 1182936609, 1⟩,
    ⟨141, 1667, 4, 2469, 2472, 165, 169, 40828, 1179393117, 1⟩,
    ⟨141, 1669, 4, 2470, 2473, 164, 168, 40853, 1178214313, 1⟩,
    ⟨141, 1681, 4, 2477, 2480, 156, 160, 41000, 1168826200, 1⟩,
    ⟨141, 1693, 4, 2484, 2487, 149, 153, 41146, 1160672986, 1⟩,
    ⟨141, 1697, 4, 2486, 2489, 146, 151, 41194, 1157196186, 1⟩,
    ⟨141, 1699, 4, 2488, 2491, 144, 148, 41218, 1154884106, 1⟩,
    ⟨141, 1709, 4, 2493, 2496, 139, 143, 41340, 1149124099, 1⟩,
    ⟨141, 1721, 4, 2500, 2503, 131, 135, 41484, 1139967779, 1⟩,
    ⟨141, 1723, 4, 2502, 2505, 129, 133, 41509, 1137690122, 1⟩,
    ⟨141, 1733, 4, 2507, 2510, 124, 128, 41629, 1132015869, 1⟩,
    ⟨141, 1741, 4, 2512, 2515, 118, 123, 41725, 1125244109, 1⟩]

/-- The principal sum at 141 on (1567, 1741] is at most the rational sum of
the checked logarithm and weight products. Only the left interval includes a shared endpoint. -/
public theorem quarter_segment141_11 :
    principalSegment 141 1567 1741 ≤ ((226910366841739923 / 1250000000000000000000 : ℚ) : ℝ) := by
  exact
    principalSegment_euler_le (by decide) (by decide) rows (by decide +kernel) (by decide +kernel)
      (by decide +kernel)

end PseudoPrime.PrimeTestBounds.MillerRabin
