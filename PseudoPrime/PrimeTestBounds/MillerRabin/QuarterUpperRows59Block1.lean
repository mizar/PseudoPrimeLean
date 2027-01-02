/-
Copyright (c) 2026 Mizar. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mizar
-/

module

public import PseudoPrime.PrimeTestBounds.MillerRabin.UniformPrincipalUpperRows
import all PseudoPrime.PrimeTestBounds.MillerRabin.UniformPrincipalUpperRows

/-! # Principal upper bound at 59 on (59, 157] -/

namespace PseudoPrime.PrimeTestBounds.MillerRabin

/-- Logarithm, coordinate, root and exponential inputs for the local weight check. -/
private noncomputable def rows : List (UpperRow 1000 1000000) :=
  [⟨59, 61, 0, 32, 35, 2797, 2801, 7810, 16395386746, 11221⟩,
    ⟨59, 64, 0, 80, 83, 2745, 2749, 8000, 15564613920, 10507⟩,
    ⟨59, 67, 0, 126, 129, 2695, 2699, 8185, 14805518742, 9849⟩,
    ⟨59, 71, 0, 184, 187, 2633, 2637, 8426, 13915453690, 9063⟩,
    ⟨59, 73, 0, 211, 214, 2603, 2608, 8544, 13504189883, 8715⟩,
    ⟨59, 79, 0, 290, 293, 2518, 2522, 8888, 12403764300, 7713⟩,
    ⟨59, 81, 0, 315, 318, 2491, 2495, 9000, 12073343419, 7415⟩,
    ⟨59, 83, 0, 340, 343, 2464, 2468, 9110, 11751724540, 7128⟩,
    ⟨59, 89, 1, 410, 413, 2388, 2393, 9433, 10891688758, 6365⟩,
    ⟨59, 97, 1, 496, 499, 2296, 2300, 9848, 9934365400, 5483⟩,
    ⟨59, 101, 1, 536, 539, 2252, 2257, 10049, 9506730288, 5109⟩,
    ⟨59, 103, 1, 556, 559, 2231, 2235, 10148, 9309170587, 4920⟩,
    ⟨59, 107, 1, 594, 597, 2190, 2194, 10344, 8935213105, 4584⟩,
    ⟨59, 109, 1, 612, 615, 2170, 2175, 10440, 8758284032, 4437⟩,
    ⟨59, 113, 1, 648, 651, 2131, 2136, 10630, 8423285878, 4139⟩,
    ⟨59, 121, 1, 717, 720, 2057, 2061, 11000, 7822467163, 3602⟩,
    ⟨59, 125, 1, 749, 752, 2022, 2027, 11180, 7553416661, 3377⟩,
    ⟨59, 127, 1, 765, 768, 2005, 2009, 11269, 7426093885, 3259⟩,
    ⟨59, 128, 1, 773, 776, 1996, 2001, 11313, 7359558898, 3211⟩,
    ⟨59, 131, 1, 796, 799, 1972, 1976, 11445, 7185032183, 3053⟩,
    ⟨59, 137, 1, 841, 844, 1923, 1927, 11704, 6841452061, 2766⟩,
    ⟨59, 139, 1, 855, 858, 1908, 1912, 11789, 6739596111, 2681⟩,
    ⟨59, 149, 1, 925, 928, 1832, 1836, 12206, 6246366898, 2281⟩,
    ⟨59, 151, 1, 938, 941, 1818, 1822, 12288, 6159527059, 2211⟩,
    ⟨59, 157, 1, 977, 980, 1776, 1780, 12529, 5906184360, 2013⟩]

/-- The principal sum at 59 on (59, 157] is at most the rational sum of
the checked logarithm and weight products. Only the left interval includes a shared endpoint. -/
public theorem quarter_segment59_1 :
    principalSegment 59 59 157 ≤ ((512522146643553 / 1000000000000000 : ℚ) : ℝ) := by
  exact
    principal_segment_of_keys (by decide) (by decide) rows (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel)

end PseudoPrime.PrimeTestBounds.MillerRabin
