/-
Copyright (c) 2026 Mizar. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mizar
-/

module

public import PseudoPrime.PrimeTestBounds.MillerRabin.QuarterPrincipalEulerUpper

/-! # Principal upper bound at 184 on (1741, 1933] -/

namespace PseudoPrime.PrimeTestBounds.MillerRabin

/-- Logarithm, coordinate, root and exponential inputs for the local weight check. -/
private noncomputable def rows : List (UpperRow 1000 1000000) :=
  [⟨184, 1747, 3, 2249, 2252, 402, 407, 41797, 1494811329, 2⟩,
    ⟨184, 1753, 3, 2253, 2256, 398, 402, 41868, 1488844026, 2⟩,
    ⟨184, 1759, 3, 2256, 2259, 395, 399, 41940, 1484384186, 2⟩,
    ⟨184, 1777, 3, 2266, 2269, 384, 388, 42154, 1468145438, 2⟩,
    ⟨184, 1783, 3, 2270, 2273, 380, 384, 42225, 1462284585, 2⟩,
    ⟨184, 1787, 3, 2272, 2275, 378, 382, 42272, 1459362939, 2⟩,
    ⟨184, 1789, 3, 2273, 2276, 376, 381, 42296, 1456447129, 2⟩,
    ⟨184, 1801, 3, 2280, 2283, 369, 373, 42438, 1446287600, 1⟩,
    ⟨184, 1811, 3, 2285, 2288, 363, 368, 42555, 1437635856, 1⟩,
    ⟨184, 1823, 3, 2292, 2295, 356, 360, 42696, 1427607545, 1⟩,
    ⟨184, 1831, 3, 2296, 2299, 352, 356, 42790, 1421908519, 1⟩,
    ⟨184, 1847, 3, 2305, 2308, 342, 346, 42976, 1407760295, 1⟩,
    ⟨184, 1849, 3, 2306, 2309, 341, 345, 43000, 1406353237, 1⟩,
    ⟨184, 1861, 3, 2312, 2315, 334, 339, 43139, 1396543139, 1⟩,
    ⟨184, 1867, 3, 2316, 2319, 330, 334, 43208, 1390968125, 1⟩,
    ⟨184, 1871, 3, 2318, 2321, 328, 332, 43255, 1388188970, 1⟩,
    ⟨184, 1873, 3, 2319, 2322, 327, 331, 43278, 1386801475, 1⟩,
    ⟨184, 1877, 3, 2321, 2324, 325, 329, 43324, 1384030643, 1⟩,
    ⟨184, 1879, 3, 2322, 2325, 324, 328, 43347, 1382647304, 1⟩,
    ⟨184, 1889, 3, 2327, 2330, 318, 322, 43462, 1374376259, 1⟩,
    ⟨184, 1901, 3, 2334, 2337, 311, 315, 43600, 1364789217, 1⟩,
    ⟨184, 1907, 3, 2337, 2340, 307, 312, 43669, 1359340964, 1⟩,
    ⟨184, 1913, 3, 2340, 2343, 304, 308, 43737, 1355269053, 1⟩,
    ⟨184, 1931, 3, 2349, 2352, 294, 299, 43943, 1341783901, 1⟩,
    ⟨184, 1933, 3, 2350, 2353, 293, 297, 43965, 1340442787, 1⟩]

/-- The principal sum at 184 on (1741, 1933] is at most the rational sum of
the checked logarithm and weight products. Only the left interval includes a shared endpoint. -/
public theorem quarter_segment184_12 :
    principalSegment 184 1741 1933 ≤ ((2365511482821314831 / 10000000000000000000000 : ℚ) : ℝ) := by
  exact
    principalSegment_euler_le (by decide) (by decide) rows (by decide +kernel) (by decide +kernel)
      (by decide +kernel)

end PseudoPrime.PrimeTestBounds.MillerRabin
