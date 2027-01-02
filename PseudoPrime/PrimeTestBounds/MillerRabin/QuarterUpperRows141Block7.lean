/-
Copyright (c) 2026 Mizar. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mizar
-/

module

public import PseudoPrime.PrimeTestBounds.MillerRabin.QuarterPrincipalEulerUpper

/-! # Principal upper bound at 141 on (877, 1033] -/

namespace PseudoPrime.PrimeTestBounds.MillerRabin

/-- Logarithm, coordinate, root and exponential inputs for the local weight check. -/
private noncomputable def rows : List (UpperRow 1000 1000000) :=
  [⟨141, 881, 3, 1831, 1834, 854, 858, 29681, 2349024175, 56⟩,
    ⟨141, 883, 3, 1833, 1836, 852, 856, 29715, 2344330823, 55⟩,
    ⟨141, 887, 3, 1838, 1841, 846, 850, 29782, 2330306951, 54⟩,
    ⟨141, 907, 3, 1860, 1863, 822, 827, 30116, 2275045377, 48⟩,
    ⟨141, 911, 3, 1864, 1867, 818, 822, 30182, 2265963371, 46⟩,
    ⟨141, 919, 3, 1873, 1876, 808, 813, 30315, 2243416657, 44⟩,
    ⟨141, 929, 3, 1884, 1887, 797, 801, 30479, 2218874306, 41⟩,
    ⟨141, 937, 3, 1892, 1895, 788, 792, 30610, 2198994033, 39⟩,
    ⟨141, 941, 3, 1897, 1900, 783, 787, 30675, 2188026503, 38⟩,
    ⟨141, 947, 3, 1903, 1906, 776, 780, 30773, 2172763801, 36⟩,
    ⟨141, 953, 3, 1909, 1912, 770, 774, 30870, 2159766250, 35⟩,
    ⟨141, 961, 3, 1918, 1921, 760, 764, 31000, 2138276215, 33⟩,
    ⟨141, 967, 3, 1924, 1927, 753, 758, 31096, 2123360549, 32⟩,
    ⟨141, 971, 3, 1928, 1931, 749, 753, 31160, 2114884070, 31⟩,
    ⟨141, 977, 3, 1934, 1937, 743, 747, 31256, 2102232757, 30⟩,
    ⟨141, 983, 3, 1940, 1943, 736, 740, 31352, 2087568512, 29⟩,
    ⟨141, 991, 3, 1948, 1951, 727, 732, 31480, 2068864690, 27⟩,
    ⟨141, 997, 3, 1954, 1957, 721, 725, 31575, 2056488667, 26⟩,
    ⟨141, 1009, 3, 1966, 1969, 708, 712, 31764, 2029927335, 24⟩,
    ⟨141, 1013, 3, 1970, 1973, 704, 708, 31827, 2021823846, 24⟩,
    ⟨141, 1019, 3, 1976, 1979, 697, 701, 31921, 2007720497, 23⟩,
    ⟨141, 1021, 3, 1978, 1981, 695, 699, 31953, 2003709070, 22⟩,
    ⟨141, 1024, 3, 1981, 1984, 692, 696, 32000, 1997706949, 22⟩,
    ⟨141, 1031, 3, 1988, 1991, 684, 688, 32109, 1981789052, 21⟩,
    ⟨141, 1033, 3, 1990, 1993, 682, 686, 32140, 1977829433, 20⟩]

/-- The principal sum at 141 on (877, 1033] is at most the rational sum of
the checked logarithm and weight products. Only the left interval includes a shared endpoint. -/
public theorem quarter_segment141_7 :
    principalSegment 141 877 1033 ≤ ((56162675474483936801 / 10000000000000000000000 : ℚ) : ℝ) := by
  exact
    principalSegment_euler_le (by decide) (by decide) rows (by decide +kernel) (by decide +kernel)
      (by decide +kernel)

end PseudoPrime.PrimeTestBounds.MillerRabin
