/-
Copyright (c) 2026 Mizar. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mizar
-/

module

public import PseudoPrime.PrimeTestBounds.MillerRabin.QuarterPrincipalEulerUpper

/-! # Principal upper bound at 184 on (1933, 2113] -/

namespace PseudoPrime.PrimeTestBounds.MillerRabin

/-- Logarithm, coordinate, root and exponential inputs for the local weight check. -/
private noncomputable def rows : List (UpperRow 1000 1000000) :=
  [⟨184, 1949, 3, 2359, 2362, 284, 288, 44147, 1328432928, 1⟩,
    ⟨184, 1951, 3, 2360, 2363, 282, 287, 44170, 1325778717, 1⟩,
    ⟨184, 1973, 3, 2371, 2374, 271, 275, 44418, 1311275068, 1⟩,
    ⟨184, 1979, 3, 2374, 2377, 267, 272, 44485, 1306040444, 1⟩,
    ⟨184, 1987, 3, 2378, 2381, 263, 267, 44575, 1300826715, 1⟩,
    ⟨184, 1993, 3, 2381, 2384, 260, 264, 44643, 1296930084, 1⟩,
    ⟨184, 1997, 3, 2383, 2386, 258, 262, 44687, 1294338817, 1⟩,
    ⟨184, 1999, 3, 2384, 2387, 257, 261, 44710, 1293045123, 1⟩,
    ⟨184, 2003, 3, 2386, 2389, 254, 259, 44754, 1289171801, 1⟩,
    ⟨184, 2011, 3, 2390, 2393, 250, 254, 44844, 1284025415, 1⟩,
    ⟨184, 2017, 3, 2393, 2396, 247, 251, 44911, 1280179111, 1⟩,
    ⟨184, 2027, 3, 2398, 2401, 241, 246, 45022, 1272521033, 1⟩,
    ⟨184, 2029, 3, 2399, 2402, 240, 245, 45044, 1271249149, 1⟩,
    ⟨184, 2039, 3, 2404, 2407, 235, 239, 45155, 1264908766, 1⟩,
    ⟨184, 2048, 3, 2408, 2411, 231, 235, 45254, 1259859237, 1⟩,
    ⟨184, 2053, 3, 2411, 2414, 227, 232, 45310, 1254829864, 1⟩,
    ⟨184, 2063, 3, 2415, 2418, 223, 227, 45420, 1249820571, 1⟩,
    ⟨184, 2069, 3, 2418, 2421, 220, 224, 45486, 1246076727, 1⟩,
    ⟨184, 2081, 3, 2424, 2427, 213, 218, 45617, 1237384648, 1⟩,
    ⟨184, 2083, 4, 2425, 2428, 212, 216, 45639, 1236147883, 1⟩,
    ⟨184, 2087, 4, 2427, 2430, 210, 214, 45683, 1233678058, 1⟩,
    ⟨184, 2089, 4, 2428, 2431, 209, 213, 45705, 1232444996, 1⟩,
    ⟨184, 2099, 4, 2433, 2436, 204, 208, 45814, 1226298152, 1⟩,
    ⟨184, 2111, 4, 2438, 2441, 198, 202, 45945, 1218962391, 1⟩,
    ⟨184, 2113, 4, 2439, 2442, 197, 201, 45967, 1217744038, 1⟩]

/-- The principal sum at 184 on (1933, 2113] is at most the rational sum of
the checked logarithm and weight products. Only the left interval includes a shared endpoint. -/
public theorem quarter_segment184_13 :
    principalSegment 184 1933 2113 ≤ ((458763548550058521 / 2500000000000000000000 : ℚ) : ℝ) := by
  exact
    principalSegment_euler_le (by decide) (by decide) rows (by decide +kernel) (by decide +kernel)
      (by decide +kernel)

end PseudoPrime.PrimeTestBounds.MillerRabin
