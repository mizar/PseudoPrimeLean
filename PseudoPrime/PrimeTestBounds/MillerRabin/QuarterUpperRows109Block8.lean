/-
Copyright (c) 2026 Mizar. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mizar
-/

module

public import PseudoPrime.PrimeTestBounds.MillerRabin.QuarterPrincipalEulerUpper

/-! # Principal upper bound at 109 on (1033, 1217] -/

namespace PseudoPrime.PrimeTestBounds.MillerRabin

/-- Logarithm, coordinate, root and exponential inputs for the local weight check. -/
private noncomputable def rows : List (UpperRow 1000 1000000) :=
  [⟨109, 1039, 3, 2253, 2256, 398, 402, 32233, 1488844026, 2⟩,
    ⟨109, 1049, 3, 2263, 2266, 387, 391, 32388, 1472556487, 2⟩,
    ⟨109, 1051, 3, 2265, 2268, 385, 389, 32419, 1469614318, 2⟩,
    ⟨109, 1061, 3, 2274, 2277, 375, 380, 32572, 1454991411, 2⟩,
    ⟨109, 1063, 3, 2276, 2279, 373, 377, 32603, 1452084337, 2⟩,
    ⟨109, 1069, 3, 2282, 2285, 367, 371, 32695, 1443397916, 2⟩,
    ⟨109, 1087, 3, 2298, 2301, 349, 354, 32969, 1417649188, 1⟩,
    ⟨109, 1091, 3, 2302, 2305, 345, 349, 33030, 1411989915, 1⟩,
    ⟨109, 1093, 3, 2304, 2307, 343, 347, 33060, 1409168758, 1⟩,
    ⟨109, 1097, 3, 2307, 2310, 340, 344, 33120, 1404947587, 1⟩,
    ⟨109, 1103, 3, 2313, 2316, 333, 337, 33211, 1395147295, 1⟩,
    ⟨109, 1109, 3, 2318, 2321, 328, 332, 33301, 1388188970, 1⟩,
    ⟨109, 1117, 3, 2326, 2329, 319, 323, 33421, 1375751321, 1⟩,
    ⟨109, 1123, 3, 2331, 2334, 314, 318, 33511, 1368889734, 1⟩,
    ⟨109, 1129, 3, 2336, 2339, 308, 313, 33600, 1360700986, 1⟩,
    ⟨109, 1151, 3, 2356, 2359, 287, 291, 33926, 1332424210, 1⟩,
    ⟨109, 1153, 3, 2357, 2360, 286, 290, 33955, 1331092453, 1⟩,
    ⟨109, 1163, 3, 2366, 2369, 276, 280, 34102, 1317847861, 1⟩,
    ⟨109, 1171, 3, 2373, 2376, 268, 273, 34219, 1307347137, 1⟩,
    ⟨109, 1181, 3, 2381, 2384, 260, 264, 34365, 1296930084, 1⟩,
    ⟨109, 1187, 3, 2386, 2389, 254, 259, 34452, 1289171801, 1⟩,
    ⟨109, 1193, 3, 2391, 2394, 249, 253, 34539, 1282742030, 1⟩,
    ⟨109, 1201, 3, 2398, 2401, 241, 246, 34655, 1272521033, 1⟩,
    ⟨109, 1213, 3, 2408, 2411, 231, 235, 34828, 1259859237, 1⟩,
    ⟨109, 1217, 3, 2411, 2414, 227, 232, 34885, 1254829864, 1⟩]

/-- The principal sum at 109 on (1033, 1217] is at most the rational sum of
the checked logarithm and weight products. Only the left interval includes a shared endpoint. -/
public theorem quarter_segment109_8 :
    principalSegment 109 1033 1217 ≤ ((2173664089277737277 / 10000000000000000000000 : ℚ) : ℝ) := by
  exact
    principalSegment_euler_le (by decide) (by decide) rows (by decide +kernel) (by decide +kernel)
      (by decide +kernel)

end PseudoPrime.PrimeTestBounds.MillerRabin
