/-
Copyright (c) 2026 Mizar. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mizar
-/

module

public import PseudoPrime.PrimeTestBounds.MillerRabin.QuarterPrincipalEulerUpper

/-! # Principal upper bound at 184 on (1033, 1217] -/

namespace PseudoPrime.PrimeTestBounds.MillerRabin

/-- Logarithm, coordinate, root and exponential inputs for the local weight check. -/
private noncomputable def rows : List (UpperRow 1000 1000000) :=
  [⟨184, 1039, 2, 1730, 1733, 963, 967, 32233, 2619543320, 84⟩,
    ⟨184, 1049, 3, 1739, 1742, 953, 957, 32388, 2593478429, 80⟩,
    ⟨184, 1051, 3, 1741, 1744, 951, 955, 32419, 2588296657, 79⟩,
    ⟨184, 1061, 3, 1751, 1754, 940, 944, 32572, 2559981412, 75⟩,
    ⟨184, 1063, 3, 1752, 1755, 939, 943, 32603, 2557422708, 75⟩,
    ⟨184, 1069, 3, 1758, 1761, 933, 937, 32695, 2542124116, 73⟩,
    ⟨184, 1087, 3, 1775, 1778, 914, 918, 32969, 2494279720, 67⟩,
    ⟨184, 1091, 3, 1778, 1781, 911, 915, 33030, 2486808091, 66⟩,
    ⟨184, 1093, 3, 1780, 1783, 909, 913, 33060, 2481839447, 65⟩,
    ⟨184, 1097, 3, 1784, 1787, 905, 909, 33120, 2471931918, 64⟩,
    ⟨184, 1103, 3, 1789, 1792, 899, 903, 33211, 2457144731, 62⟩,
    ⟨184, 1109, 3, 1795, 1798, 893, 897, 33301, 2442446002, 60⟩,
    ⟨184, 1117, 3, 1802, 1805, 885, 889, 33421, 2422984386, 58⟩,
    ⟨184, 1123, 3, 1807, 1810, 880, 884, 33511, 2410899701, 56⟩,
    ⟨184, 1129, 3, 1813, 1816, 873, 877, 33600, 2394082332, 54⟩,
    ⟨184, 1151, 3, 1832, 1835, 853, 857, 33926, 2346676327, 49⟩,
    ⟨184, 1153, 3, 1834, 1837, 851, 855, 33955, 2341987665, 48⟩,
    ⟨184, 1163, 3, 1842, 1845, 842, 846, 34102, 2321004341, 46⟩,
    ⟨184, 1171, 3, 1849, 1852, 834, 839, 34219, 2302510383, 44⟩,
    ⟨184, 1181, 3, 1858, 1861, 825, 829, 34365, 2281880761, 42⟩,
    ⟨184, 1187, 3, 1863, 1866, 819, 823, 34452, 2268230467, 41⟩,
    ⟨184, 1193, 3, 1868, 1871, 814, 818, 34539, 2256917621, 40⟩,
    ⟨184, 1201, 3, 1874, 1877, 807, 812, 34655, 2241174364, 38⟩,
    ⟨184, 1213, 3, 1884, 1887, 797, 801, 34828, 2218874306, 36⟩,
    ⟨184, 1217, 3, 1888, 1891, 792, 796, 34885, 2207807623, 35⟩]

/-- The principal sum at 184 on (1033, 1217] is at most the rational sum of
the checked logarithm and weight products. Only the left interval includes a shared endpoint. -/
public theorem quarter_segment184_8 :
    principalSegment 184 1033 1217 ≤
      ((100755785863205868063 / 10000000000000000000000 : ℚ) : ℝ) := by
  exact
    principalSegment_euler_le (by decide) (by decide) rows (by decide +kernel) (by decide +kernel)
      (by decide +kernel)

end PseudoPrime.PrimeTestBounds.MillerRabin
