/-
Copyright (c) 2026 Mizar. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mizar
-/

module

public import PseudoPrime.PrimeTestBounds.MillerRabin.QuarterPrincipalEulerUpper

/-! # Principal upper bound at 184 on (1217, 1399] -/

namespace PseudoPrime.PrimeTestBounds.MillerRabin

/-- Logarithm, coordinate, root and exponential inputs for the local weight check. -/
private noncomputable def rows : List (UpperRow 1000 1000000) :=
  [⟨184, 1223, 3, 1893, 1896, 787, 791, 34971, 2196796138, 34⟩,
    ⟨184, 1229, 3, 1898, 1901, 781, 786, 35057, 2183654825, 33⟩,
    ⟨184, 1231, 3, 1899, 1902, 780, 785, 35085, 2181472262, 33⟩,
    ⟨184, 1237, 3, 1904, 1907, 775, 779, 35171, 2170592123, 32⟩,
    ⟨184, 1249, 3, 1914, 1917, 764, 768, 35341, 2146846449, 30⟩,
    ⟨184, 1259, 3, 1922, 1925, 756, 760, 35482, 2129740196, 28⟩,
    ⟨184, 1277, 3, 1936, 1939, 740, 745, 35735, 2095935510, 26⟩,
    ⟨184, 1279, 3, 1937, 1940, 739, 744, 35763, 2093840623, 26⟩,
    ⟨184, 1283, 3, 1941, 1944, 735, 739, 35818, 2085481988, 25⟩,
    ⟨184, 1289, 3, 1945, 1948, 731, 735, 35902, 2077156720, 24⟩,
    ⟨184, 1291, 3, 1947, 1950, 729, 733, 35930, 2073006560, 24⟩,
    ⟨184, 1297, 3, 1951, 1954, 724, 728, 36013, 2062667395, 23⟩,
    ⟨184, 1301, 3, 1954, 1957, 721, 725, 36069, 2056488667, 23⟩,
    ⟨184, 1303, 3, 1956, 1959, 719, 723, 36097, 2052379799, 23⟩,
    ⟨184, 1307, 3, 1959, 1962, 716, 720, 36152, 2046231886, 22⟩,
    ⟨184, 1319, 3, 1968, 1971, 706, 710, 36318, 2025871540, 21⟩,
    ⟨184, 1321, 3, 1970, 1973, 704, 708, 36345, 2021823846, 21⟩,
    ⟨184, 1327, 3, 1974, 1977, 699, 704, 36428, 2011739956, 20⟩,
    ⟨184, 1331, 3, 1977, 1980, 696, 700, 36482, 2005713781, 20⟩,
    ⟨184, 1361, 3, 2000, 2003, 671, 675, 36891, 1956192530, 17⟩,
    ⟨184, 1367, 3, 2004, 2007, 667, 671, 36972, 1948383388, 16⟩,
    ⟨184, 1369, 3, 2005, 2008, 666, 670, 37000, 1946435979, 16⟩,
    ⟨184, 1373, 3, 2008, 2011, 663, 667, 37054, 1940605421, 16⟩,
    ⟨184, 1381, 3, 2014, 2017, 656, 660, 37161, 1927068618, 15⟩,
    ⟨184, 1399, 3, 2027, 2030, 642, 646, 37403, 1900277633, 14⟩]

/-- The principal sum at 184 on (1217, 1399] is at most the rational sum of
the checked logarithm and weight products. Only the left interval includes a shared endpoint. -/
public theorem quarter_segment184_9 :
    principalSegment 184 1217 1399 ≤ ((20075969600759602083 / 5000000000000000000000 : ℚ) : ℝ) := by
  exact
    principalSegment_euler_le (by decide) (by decide) rows (by decide +kernel) (by decide +kernel)
      (by decide +kernel)

end PseudoPrime.PrimeTestBounds.MillerRabin
