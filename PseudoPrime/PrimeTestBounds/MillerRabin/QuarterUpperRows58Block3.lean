/-
Copyright (c) 2026 Mizar. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mizar
-/

module

public import PseudoPrime.PrimeTestBounds.MillerRabin.UniformPrincipalUpperRows
import all PseudoPrime.PrimeTestBounds.MillerRabin.UniformPrincipalUpperRows

/-! # Principal upper bound at 58 on (277, 419] -/

namespace PseudoPrime.PrimeTestBounds.MillerRabin

/-- Logarithm, coordinate, root and exponential inputs for the local weight check. -/
private noncomputable def rows : List (UpperRow 1000 1000000) :=
  [⟨58, 281, 2, 1576, 1579, 1129, 1133, 16763, 3092562385, 301⟩,
    ⟨58, 283, 2, 1584, 1587, 1121, 1125, 16822, 3067920582, 291⟩,
    ⟨58, 289, 2, 1604, 1607, 1099, 1103, 17000, 3001163353, 267⟩,
    ⟨58, 293, 2, 1618, 1621, 1084, 1088, 17117, 2956481850, 252⟩,
    ⟨58, 307, 2, 1665, 1668, 1033, 1037, 17521, 2809481644, 204⟩,
    ⟨58, 311, 2, 1678, 1681, 1019, 1023, 17635, 2770422949, 192⟩,
    ⟨58, 313, 2, 1684, 1687, 1013, 1017, 17691, 2753850179, 187⟩,
    ⟨58, 317, 2, 1697, 1700, 999, 1003, 17804, 2715564897, 175⟩,
    ⟨58, 331, 3, 1740, 1743, 952, 956, 18193, 2590886247, 142⟩,
    ⟨58, 337, 3, 1758, 1761, 933, 937, 18357, 2542124116, 129⟩,
    ⟨58, 343, 3, 1776, 1779, 913, 917, 18520, 2491786687, 118⟩,
    ⟨58, 347, 3, 1787, 1790, 901, 906, 18627, 2462063939, 111⟩,
    ⟨58, 349, 3, 1793, 1796, 895, 899, 18681, 2447335783, 108⟩,
    ⟨58, 353, 3, 1805, 1808, 882, 886, 18788, 2415726327, 101⟩,
    ⟨58, 359, 3, 1821, 1824, 865, 869, 18947, 2375006082, 92⟩,
    ⟨58, 361, 3, 1827, 1830, 858, 862, 19000, 2358439091, 89⟩,
    ⟨58, 367, 3, 1843, 1846, 841, 845, 19157, 2318684497, 81⟩,
    ⟨58, 373, 3, 1860, 1863, 822, 827, 19313, 2275045377, 74⟩,
    ⟨58, 379, 3, 1876, 1879, 805, 809, 19467, 2236696495, 67⟩,
    ⟨58, 383, 3, 1886, 1889, 794, 799, 19570, 2212227658, 63⟩,
    ⟨58, 389, 3, 1902, 1905, 777, 781, 19723, 2174937651, 57⟩,
    ⟨58, 397, 3, 1922, 1925, 756, 760, 19924, 2129740196, 50⟩,
    ⟨58, 401, 3, 1932, 1935, 745, 749, 20024, 2106441431, 47⟩,
    ⟨58, 409, 3, 1952, 1955, 723, 727, 20223, 2060605758, 41⟩,
    ⟨58, 419, 3, 1976, 1979, 697, 701, 20469, 2007720497, 35⟩]

/-- The principal sum at 58 on (277, 419] is at most the rational sum of
the checked logarithm and weight products. Only the left interval includes a shared endpoint. -/
public theorem quarter_segment58_3 :
    principalSegment 58 277 419 ≤ ((3486013811893 / 200000000000000 : ℚ) : ℝ) := by
  exact
    principal_segment_of_keys (by decide) (by decide) rows (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel)

end PseudoPrime.PrimeTestBounds.MillerRabin
