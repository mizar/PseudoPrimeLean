/-
Copyright (c) 2026 Mizar. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mizar
-/

module

public import PseudoPrime.PrimeTestBounds.MillerRabin.UniformPrincipalUpperRows
import all PseudoPrime.PrimeTestBounds.MillerRabin.UniformPrincipalUpperRows

/-! # Principal upper bound at 96 on (571, 691] -/

namespace PseudoPrime.PrimeTestBounds.MillerRabin

/-- Logarithm, coordinate, root and exponential inputs for the local weight check. -/
private def rows : List (UpperRow 1000000 100000000) :=
  [⟨96, 577, 3, 1793493, 1793496, 898024, 898028, 24020824, 2454747728, 8255⟩,
    ⟨96, 587, 3, 1810675, 1810678, 879467, 879471, 24228082, 2409615036, 7511⟩,
    ⟨96, 593, 3, 1820845, 1820848, 868484, 868488, 24351591, 2383295033, 7095⟩,
    ⟨96, 599, 3, 1830912, 1830915, 857611, 857616, 24474476, 2357521835, 6701⟩,
    ⟨96, 601, 3, 1834245, 1834248, 854012, 854016, 24515301, 2349052364, 6574⟩,
    ⟨96, 607, 3, 1844179, 1844182, 843283, 843287, 24637369, 2323984102, 6207⟩,
    ⟨96, 613, 3, 1854015, 1854018, 832660, 832664, 24758836, 2299427082, 5859⟩,
    ⟨96, 617, 3, 1860519, 1860522, 825636, 825640, 24839484, 2283332499, 5638⟩,
    ⟨96, 619, 3, 1863756, 1863759, 822140, 822144, 24879710, 2275363903, 5530⟩,
    ⟨96, 625, 3, 1873402, 1873405, 811722, 811726, 25000000, 2251782214, 5217⟩,
    ⟨96, 631, 3, 1882956, 1882959, 801404, 801408, 25119713, 2228667777, 4921⟩,
    ⟨96, 641, 3, 1898680, 1898683, 784422, 784426, 25317977, 2191140091, 4462⟩,
    ⟨96, 643, 3, 1901795, 1901798, 781058, 781062, 25357444, 2183781480, 4375⟩,
    ⟨96, 647, 3, 1907997, 1908000, 774360, 774364, 25436194, 2169203386, 4206⟩,
    ⟨96, 653, 3, 1917227, 1917230, 764391, 764395, 25553864, 2147686029, 3963⟩,
    ⟨96, 659, 3, 1926374, 1926377, 754512, 754517, 25670995, 2126573497, 3733⟩,
    ⟨96, 661, 3, 1929404, 1929407, 751240, 751244, 25709920, 2119626717, 3660⟩,
    ⟨96, 673, 3, 1947396, 1947399, 731809, 731813, 25942243, 2078837821, 3244⟩,
    ⟨96, 677, 3, 1953322, 1953325, 725409, 725413, 26019223, 2065575742, 3115⟩,
    ⟨96, 683, 3, 1962145, 1962148, 715880, 715884, 26134268, 2045986353, 2931⟩,
    ⟨96, 691, 3, 1973790, 1973793, 703303, 703307, 26286878, 2020415123, 2701⟩]

/-- The principal sum at 96 on (571, 691] is at most the rational sum of
the checked logarithm and weight products. Only the left interval includes a shared endpoint. -/
public theorem uniform_segment96_6 :
    principalSegment 96 571 691 ≤ ((328057548040471 / 50000000000000000 : ℚ) : ℝ) := by
  exact
    principal_segment_of_keys (by decide) (by decide) rows (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel)

end PseudoPrime.PrimeTestBounds.MillerRabin
