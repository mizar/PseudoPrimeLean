/-
Copyright (c) 2026 Mizar. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mizar
-/

module

public import PseudoPrime.PrimeTestBounds.MillerRabin.UniformPrincipalUpperRows
import all PseudoPrime.PrimeTestBounds.MillerRabin.UniformPrincipalUpperRows

/-! # Principal upper bound at 59 on (277, 419] -/

namespace PseudoPrime.PrimeTestBounds.MillerRabin

/-- Logarithm, coordinate, root and exponential inputs for the local weight check. -/
private noncomputable def rows : List (UpperRow 1000 1000000) :=
  [⟨59, 281, 2, 1559, 1562, 1148, 1152, 16763, 3151882829, 321⟩,
    ⟨59, 283, 2, 1566, 1569, 1140, 1144, 16822, 3126768358, 311⟩,
    ⟨59, 289, 2, 1587, 1590, 1117, 1122, 17000, 3055673412, 286⟩,
    ⟨59, 293, 2, 1601, 1604, 1102, 1106, 17117, 3010180361, 268⟩,
    ⟨59, 307, 2, 1648, 1651, 1051, 1056, 17521, 2860510194, 219⟩,
    ⟨59, 311, 2, 1661, 1664, 1037, 1042, 17635, 2820742076, 206⟩,
    ⟨59, 313, 2, 1667, 1670, 1031, 1035, 17691, 2803868293, 200⟩,
    ⟨59, 317, 2, 1680, 1683, 1017, 1021, 17804, 2764887642, 188⟩,
    ⟨59, 331, 2, 1723, 1726, 970, 975, 18193, 2637944452, 153⟩,
    ⟨59, 337, 3, 1741, 1744, 951, 955, 18357, 2588296657, 140⟩,
    ⟨59, 343, 3, 1759, 1762, 932, 936, 18520, 2539583261, 128⟩,
    ⟨59, 347, 3, 1770, 1773, 920, 924, 18627, 2509290383, 121⟩,
    ⟨59, 349, 3, 1776, 1779, 913, 917, 18681, 2491786687, 117⟩,
    ⟨59, 353, 3, 1787, 1790, 901, 906, 18788, 2462063939, 110⟩,
    ⟨59, 359, 3, 1804, 1807, 883, 887, 18947, 2418143260, 100⟩,
    ⟨59, 361, 3, 1810, 1813, 876, 881, 19000, 2401275366, 97⟩,
    ⟨59, 367, 3, 1826, 1829, 859, 863, 19157, 2360798711, 89⟩,
    ⟨59, 373, 3, 1843, 1846, 841, 845, 19313, 2318684497, 81⟩,
    ⟨59, 379, 3, 1858, 1861, 825, 829, 19467, 2281880761, 74⟩,
    ⟨59, 383, 3, 1869, 1872, 813, 817, 19570, 2254661832, 69⟩,
    ⟨59, 389, 3, 1885, 1888, 795, 800, 19723, 2214440992, 63⟩,
    ⟨59, 397, 3, 1905, 1908, 774, 778, 19924, 2168422616, 55⟩,
    ⟨59, 401, 3, 1915, 1918, 763, 767, 20024, 2144700676, 52⟩,
    ⟨59, 409, 3, 1935, 1938, 741, 746, 20223, 2098032492, 46⟩,
    ⟨59, 419, 3, 1959, 1962, 716, 720, 20469, 2046231886, 39⟩]

/-- The principal sum at 59 on (277, 419] is at most the rational sum of
the checked logarithm and weight products. Only the left interval includes a shared endpoint. -/
public theorem quarter_segment59_3 :
    principalSegment 59 277 419 ≤ ((2351754191777 / 125000000000000 : ℚ) : ℝ) := by
  exact
    principal_segment_of_keys (by decide) (by decide) rows (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel)

end PseudoPrime.PrimeTestBounds.MillerRabin
