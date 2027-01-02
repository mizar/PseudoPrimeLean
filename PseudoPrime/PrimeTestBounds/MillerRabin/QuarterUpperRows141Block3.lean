/-
Copyright (c) 2026 Mizar. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mizar
-/

module

public import PseudoPrime.PrimeTestBounds.MillerRabin.QuarterPrincipalEulerUpper

/-! # Principal upper bound at 141 on (277, 419] -/

namespace PseudoPrime.PrimeTestBounds.MillerRabin

/-- Logarithm, coordinate, root and exponential inputs for the local weight check. -/
private noncomputable def rows : List (UpperRow 1000 1000000) :=
  [⟨141, 281, 1, 688, 691, 2088, 2092, 16763, 8068761482, 2469⟩,
    ⟨141, 283, 1, 695, 698, 2081, 2085, 16822, 8012477374, 2437⟩,
    ⟨141, 289, 1, 716, 719, 2058, 2062, 17000, 7830293542, 2334⟩,
    ⟨141, 293, 1, 730, 733, 2043, 2047, 17117, 7713715660, 2269⟩,
    ⟨141, 307, 1, 777, 780, 1992, 1996, 17521, 7330179462, 2056⟩,
    ⟨141, 311, 1, 790, 793, 1978, 1982, 17635, 7228271965, 2000⟩,
    ⟨141, 313, 1, 796, 799, 1972, 1976, 17691, 7185032183, 1976⟩,
    ⟨141, 317, 1, 809, 812, 1958, 1962, 17804, 7085142593, 1921⟩,
    ⟨141, 331, 1, 852, 855, 1911, 1915, 18193, 6759845258, 1746⟩,
    ⟨141, 337, 1, 870, 873, 1892, 1896, 18357, 6632620656, 1677⟩,
    ⟨141, 343, 1, 887, 890, 1873, 1878, 18520, 6507790509, 1616⟩,
    ⟨141, 347, 1, 899, 902, 1860, 1865, 18627, 6423736766, 1572⟩,
    ⟨141, 349, 1, 905, 908, 1854, 1858, 18681, 6385309739, 1547⟩,
    ⟨141, 353, 1, 916, 919, 1842, 1846, 18788, 6309143933, 1508⟩,
    ⟨141, 359, 1, 933, 936, 1824, 1828, 18947, 6196595319, 1449⟩,
    ⟨141, 361, 1, 939, 942, 1817, 1821, 19000, 6153370611, 1428⟩,
    ⟨141, 367, 1, 955, 958, 1800, 1804, 19157, 6049647458, 1374⟩,
    ⟨141, 373, 1, 971, 974, 1783, 1787, 19313, 5947672689, 1323⟩,
    ⟨141, 379, 1, 987, 990, 1765, 1770, 19467, 5841572347, 1274⟩,
    ⟨141, 383, 1, 998, 1001, 1753, 1758, 19570, 5771892396, 1239⟩,
    ⟨141, 389, 1, 1013, 1016, 1737, 1741, 19723, 5680276999, 1190⟩,
    ⟨141, 397, 1, 1034, 1037, 1715, 1719, 19924, 5556675503, 1130⟩,
    ⟨141, 401, 2, 1044, 1047, 1704, 1708, 20024, 5495887025, 1101⟩,
    ⟨141, 409, 2, 1063, 1066, 1683, 1687, 20223, 5381676801, 1047⟩,
    ⟨141, 419, 2, 1088, 1091, 1656, 1660, 20469, 5238315611, 980⟩]

/-- The principal sum at 141 on (277, 419] is at most the rational sum of
the checked logarithm and weight products. Only the left interval includes a shared endpoint. -/
public theorem quarter_segment141_3 :
    principalSegment 141 277 419 ≤
      ((2192695303825257293559 / 10000000000000000000000 : ℚ) : ℝ) := by
  exact
    principalSegment_euler_le (by decide) (by decide) rows (by decide +kernel) (by decide +kernel)
      (by decide +kernel)

end PseudoPrime.PrimeTestBounds.MillerRabin
