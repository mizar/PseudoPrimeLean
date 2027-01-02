/-
Copyright (c) 2026 Mizar. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mizar
-/

module

public import PseudoPrime.PrimeTestBounds.MillerRabin.QuarterPrincipalEulerUpper

/-! # Principal upper bound at 184 on (277, 419] -/

namespace PseudoPrime.PrimeTestBounds.MillerRabin

/-- Logarithm, coordinate, root and exponential inputs for the local weight check. -/
private noncomputable def rows : List (UpperRow 1000 1000000) :=
  [⟨184, 281, 1, 422, 425, 2376, 2380, 16763, 10761769569, 3528⟩,
    ⟨184, 283, 1, 429, 432, 2368, 2372, 16822, 10676018867, 3485⟩,
    ⟨184, 289, 1, 450, 453, 2345, 2349, 17000, 10433272714, 3361⟩,
    ⟨184, 293, 1, 464, 467, 2330, 2334, 17117, 10277941523, 3281⟩,
    ⟨184, 307, 1, 510, 513, 2280, 2285, 17521, 9776680401, 3031⟩,
    ⟨184, 311, 1, 523, 526, 2266, 2271, 17635, 9640760535, 2961⟩,
    ⟨184, 313, 1, 530, 533, 2259, 2263, 17691, 9573510856, 2921⟩,
    ⟨184, 317, 1, 542, 545, 2246, 2250, 17804, 9449860682, 2857⟩,
    ⟨184, 331, 1, 586, 589, 2198, 2203, 18193, 9006981501, 2639⟩,
    ⟨184, 337, 1, 604, 607, 2179, 2183, 18357, 8837464364, 2547⟩,
    ⟨184, 343, 1, 621, 624, 2161, 2165, 18520, 8679813122, 2466⟩,
    ⟨184, 347, 1, 633, 636, 2148, 2152, 18627, 8567705832, 2411⟩,
    ⟨184, 349, 1, 639, 642, 2141, 2145, 18681, 8507941309, 2381⟩,
    ⟨184, 353, 1, 650, 653, 2129, 2133, 18788, 8406456139, 2330⟩,
    ⟨184, 359, 1, 667, 670, 2111, 2115, 18947, 8256493641, 2255⟩,
    ⟨184, 361, 1, 672, 675, 2106, 2110, 19000, 8215314210, 2233⟩,
    ⟨184, 367, 1, 689, 692, 2087, 2091, 19157, 8060696755, 2158⟩,
    ⟨184, 373, 1, 705, 708, 2070, 2074, 19313, 7924823107, 2090⟩,
    ⟨184, 379, 1, 721, 724, 2053, 2057, 19467, 7791239789, 2024⟩,
    ⟨184, 383, 1, 732, 735, 2041, 2045, 19570, 7698303645, 1979⟩,
    ⟨184, 389, 1, 747, 750, 2025, 2029, 19723, 7576110935, 1918⟩,
    ⟨184, 397, 1, 768, 771, 2002, 2006, 19924, 7403848990, 1836⟩,
    ⟨184, 401, 1, 778, 781, 1991, 1995, 20024, 7322852945, 1796⟩,
    ⟨184, 409, 1, 797, 800, 1971, 1975, 20223, 7177850742, 1726⟩,
    ⟨184, 419, 1, 821, 824, 1945, 1949, 20469, 6993631848, 1638⟩]

/-- The principal sum at 184 on (277, 419] is at most the rational sum of
the checked logarithm and weight products. Only the left interval includes a shared endpoint. -/
public theorem quarter_segment184_3 :
    principalSegment 184 277 419 ≤ ((668347267407128467433 / 2000000000000000000000 : ℚ) : ℝ) := by
  exact
    principalSegment_euler_le (by decide) (by decide) rows (by decide +kernel) (by decide +kernel)
      (by decide +kernel)

end PseudoPrime.PrimeTestBounds.MillerRabin
