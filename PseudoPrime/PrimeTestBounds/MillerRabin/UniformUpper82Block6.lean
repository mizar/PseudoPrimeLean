/-
Copyright (c) 2026 Mizar. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mizar
-/

module

public import PseudoPrime.PrimeTestBounds.MillerRabin.UniformPrincipalUpperRows
import all PseudoPrime.PrimeTestBounds.MillerRabin.UniformPrincipalUpperRows

/-! # Principal upper bound at 82 on (571, 691] -/

namespace PseudoPrime.PrimeTestBounds.MillerRabin

/-- Logarithm, coordinate, root and exponential inputs for the local weight check. -/
private def rows : List (UpperRow 1000000 100000000) :=
  [⟨82, 577, 3, 1951122, 1951125, 727785, 727789, 24020824, 2070489385, 3422⟩,
    ⟨82, 587, 3, 1968304, 1968307, 709228, 709232, 24228082, 2032421617, 3037⟩,
    ⟨82, 593, 3, 1978474, 1978477, 698244, 698249, 24351591, 2010219654, 2826⟩,
    ⟨82, 599, 3, 1988541, 1988544, 687372, 687376, 24474476, 1988482923, 2628⟩,
    ⟨82, 601, 3, 1991874, 1991877, 683772, 683777, 24515301, 1981337253, 2565⟩,
    ⟨82, 607, 3, 2001808, 2001811, 673044, 673048, 24637369, 1960195077, 2384⟩,
    ⟨82, 613, 3, 2011644, 2011647, 662421, 662425, 24758836, 1939482136, 2214⟩,
    ⟨82, 617, 3, 2018148, 2018151, 655396, 655401, 24839484, 1925905020, 2107⟩,
    ⟨82, 619, 3, 2021385, 2021388, 651900, 651905, 24879710, 1919183811, 2055⟩,
    ⟨82, 625, 3, 2031031, 2031034, 641483, 641487, 25000000, 1899295442, 1907⟩,
    ⟨82, 631, 3, 2040585, 2040588, 631164, 631169, 25119713, 1879797385, 1768⟩,
    ⟨82, 641, 3, 2056309, 2056312, 614183, 614187, 25317977, 1848146044, 1557⟩,
    ⟨82, 643, 3, 2059424, 2059427, 610818, 610823, 25357444, 1841937481, 1518⟩,
    ⟨82, 647, 3, 2065626, 2065629, 604120, 604124, 25436194, 1829641409, 1441⟩,
    ⟨82, 653, 3, 2074856, 2074859, 594152, 594156, 25553864, 1811494142, 1333⟩,
    ⟨82, 659, 3, 2084003, 2084006, 584273, 584277, 25670995, 1793686495, 1233⟩,
    ⟨82, 661, 3, 2087033, 2087036, 581001, 581005, 25709920, 1787827148, 1201⟩,
    ⟨82, 673, 3, 2105025, 2105028, 561569, 561573, 25942243, 1753421456, 1024⟩,
    ⟨82, 677, 3, 2110951, 2110954, 555169, 555173, 26019223, 1742235392, 970⟩,
    ⟨82, 683, 3, 2119774, 2119777, 545640, 545645, 26134268, 1725712479, 894⟩,
    ⟨82, 691, 3, 2131419, 2131422, 533064, 533068, 26286878, 1704145815, 801⟩]

/-- The principal sum at 82 on (571, 691] is at most the rational sum of
the checked logarithm and weight products. Only the left interval includes a shared endpoint. -/
public theorem uniform_segment82_6 :
    principalSegment 82 571 691 ≤ ((240793475554821 / 100000000000000000 : ℚ) : ℝ) := by
  exact
    principal_segment_of_keys (by decide) (by decide) rows (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel)

end PseudoPrime.PrimeTestBounds.MillerRabin
