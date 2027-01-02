/-
Copyright (c) 2026 Mizar. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mizar
-/

module

public import PseudoPrime.PrimeTestBounds.MillerRabin.QuarterPrincipalEulerUpper

/-! # Principal upper bound at 109 on (877, 1033] -/

namespace PseudoPrime.PrimeTestBounds.MillerRabin

/-- Logarithm, coordinate, root and exponential inputs for the local weight check. -/
private noncomputable def rows : List (UpperRow 1000 1000000) :=
  [⟨109, 881, 3, 2088, 2091, 576, 580, 29681, 1778908543, 11⟩,
    ⟨109, 883, 3, 2090, 2093, 574, 578, 29715, 1775354281, 11⟩,
    ⟨109, 887, 3, 2095, 2098, 569, 573, 29782, 1766499664, 10⟩,
    ⟨109, 907, 3, 2117, 2120, 545, 549, 30116, 1724608377, 9⟩,
    ⟨109, 911, 3, 2122, 2125, 540, 544, 30182, 1716006859, 8⟩,
    ⟨109, 919, 3, 2130, 2133, 531, 535, 30315, 1700632086, 8⟩,
    ⟨109, 929, 3, 2141, 2144, 519, 523, 30479, 1680346458, 7⟩,
    ⟨109, 937, 3, 2150, 2153, 509, 513, 30610, 1663626733, 6⟩,
    ⟨109, 941, 3, 2154, 2157, 505, 509, 30675, 1656985516, 6⟩,
    ⟨109, 947, 3, 2160, 2163, 498, 503, 30773, 1645427120, 6⟩,
    ⟨109, 953, 3, 2167, 2170, 491, 495, 30870, 1633949347, 5⟩,
    ⟨109, 961, 3, 2175, 2178, 482, 486, 31000, 1619309783, 5⟩,
    ⟨109, 967, 3, 2181, 2184, 476, 480, 31096, 1609623013, 5⟩,
    ⟨109, 971, 3, 2185, 2188, 471, 476, 31160, 1601594985, 5⟩,
    ⟨109, 977, 3, 2192, 2195, 464, 468, 31256, 1590422967, 4⟩,
    ⟨109, 983, 3, 2198, 2201, 457, 462, 31352, 1579328881, 4⟩,
    ⟨109, 991, 3, 2206, 2209, 449, 453, 31480, 1566744652, 4⟩,
    ⟨109, 997, 3, 2212, 2215, 442, 447, 31575, 1555815737, 4⟩,
    ⟨109, 1009, 3, 2224, 2227, 429, 434, 31764, 1535721031, 3⟩,
    ⟨109, 1013, 3, 2228, 2231, 425, 429, 31827, 1529590416, 3⟩,
    ⟨109, 1019, 3, 2234, 2237, 419, 423, 31921, 1520440350, 3⟩,
    ⟨109, 1021, 3, 2236, 2239, 416, 421, 31953, 1515885867, 3⟩,
    ⟨109, 1024, 3, 2239, 2242, 413, 417, 32000, 1511345021, 3⟩,
    ⟨109, 1031, 3, 2245, 2248, 407, 411, 32109, 1502304100, 3⟩,
    ⟨109, 1033, 3, 2247, 2250, 405, 409, 32140, 1499302496, 2⟩]

/-- The principal sum at 109 on (877, 1033] is at most the rational sum of
the checked logarithm and weight products. Only the left interval includes a shared endpoint. -/
public theorem quarter_segment109_7 :
    principalSegment 109 877 1033 ≤ ((1817948026861916791 / 2000000000000000000000 : ℚ) : ℝ) := by
  exact
    principalSegment_euler_le (by decide) (by decide) rows (by decide +kernel) (by decide +kernel)
      (by decide +kernel)

end PseudoPrime.PrimeTestBounds.MillerRabin
