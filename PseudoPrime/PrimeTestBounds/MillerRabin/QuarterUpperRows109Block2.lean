/-
Copyright (c) 2026 Mizar. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mizar
-/

module

public import PseudoPrime.PrimeTestBounds.MillerRabin.QuarterPrincipalEulerUpper

/-! # Principal upper bound at 109 on (157, 277] -/

namespace PseudoPrime.PrimeTestBounds.MillerRabin

/-- Logarithm, coordinate, root and exponential inputs for the local weight check. -/
private noncomputable def rows : List (UpperRow 1000 1000000) :=
  [⟨109, 163, 1, 401, 404, 2398, 2402, 12767, 11001152051, 4745⟩,
    ⟨109, 167, 1, 425, 428, 2372, 2376, 12922, 10718808465, 4556⟩,
    ⟨109, 169, 1, 437, 440, 2359, 2364, 13000, 10580365784, 4474⟩,
    ⟨109, 173, 1, 460, 463, 2334, 2339, 13152, 10319135621, 4299⟩,
    ⟨109, 179, 1, 495, 498, 2297, 2301, 13379, 9944304736, 4041⟩,
    ⟨109, 181, 1, 506, 509, 2285, 2289, 13453, 9825686214, 3962⟩,
    ⟨109, 191, 1, 559, 562, 2228, 2232, 13820, 9281284925, 3599⟩,
    ⟨109, 193, 1, 570, 573, 2216, 2220, 13892, 9170575095, 3528⟩,
    ⟨109, 197, 1, 590, 593, 2194, 2198, 14035, 8971025534, 3396⟩,
    ⟨109, 199, 1, 600, 603, 2183, 2187, 14106, 8872885015, 3332⟩,
    ⟨109, 211, 1, 659, 662, 2120, 2124, 14525, 8331137476, 2977⟩,
    ⟨109, 223, 1, 714, 717, 2060, 2064, 14933, 7845969801, 2665⟩,
    ⟨109, 227, 1, 732, 735, 2041, 2045, 15066, 7698303645, 2570⟩,
    ⟨109, 229, 1, 741, 744, 2031, 2035, 15132, 7621704245, 2522⟩,
    ⟨109, 233, 1, 758, 761, 2013, 2017, 15264, 7485740909, 2435⟩,
    ⟨109, 239, 1, 784, 787, 1985, 1989, 15459, 7279047377, 2306⟩,
    ⟨109, 241, 1, 792, 795, 1976, 1980, 15524, 7213829870, 2265⟩,
    ⟨109, 243, 1, 800, 803, 1967, 1971, 15588, 7149196684, 2225⟩,
    ⟨109, 251, 1, 833, 836, 1932, 1936, 15842, 6903303040, 2073⟩,
    ⟨109, 256, 1, 852, 855, 1911, 1915, 16000, 6759845258, 1985⟩,
    ⟨109, 257, 1, 856, 859, 1907, 1911, 16031, 6732859883, 1968⟩,
    ⟨109, 263, 1, 879, 882, 1882, 1886, 16217, 6566624977, 1868⟩,
    ⟨109, 269, 1, 902, 905, 1857, 1861, 16401, 6404494429, 1771⟩,
    ⟨109, 271, 1, 909, 912, 1850, 1854, 16462, 6359819515, 1744⟩,
    ⟨109, 277, 1, 931, 934, 1826, 1830, 16643, 6209000907, 1656⟩]

/-- The principal sum at 109 on (157, 277] is at most the rational sum of
the checked logarithm and weight products. Only the left interval includes a shared endpoint. -/
public theorem quarter_segment109_2 :
    principalSegment 109 157 277 ≤ ((1788168534955134591147 / 5000000000000000000000 : ℚ) : ℝ) := by
  exact
    principalSegment_euler_le (by decide) (by decide) rows (by decide +kernel) (by decide +kernel)
      (by decide +kernel)

end PseudoPrime.PrimeTestBounds.MillerRabin
