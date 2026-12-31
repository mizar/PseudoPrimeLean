/-
Copyright (c) 2026 Mizar. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mizar
-/

module

public import PseudoPrime.PrimeTestBounds.MillerRabin.UniformPrincipalUpperRows
import all PseudoPrime.PrimeTestBounds.MillerRabin.UniformPrincipalUpperRows

/-! # Principal upper bound at 97 on (691, 829] -/

namespace PseudoPrime.PrimeTestBounds.MillerRabin

/-- Logarithm, coordinate, root and exponential inputs for the local weight check. -/
private def rows : List (UpperRow 1000000 100000000) :=
  [⟨97, 701, 3, 1977795, 1977798, 698978, 698982, 26476404, 2011695699, 2611⟩,
    ⟨97, 709, 3, 1989143, 1989146, 686722, 686726, 26627053, 1987190829, 2406⟩,
    ⟨97, 719, 3, 2003149, 2003152, 671595, 671600, 26814175, 1957356812, 2170⟩,
    ⟨97, 727, 3, 2014214, 2014217, 659645, 659649, 26962937, 1934105602, 1996⟩,
    ⟨97, 729, 3, 2016961, 2016964, 656678, 656683, 27000000, 1928375613, 1955⟩,
    ⟨97, 733, 3, 2022433, 2022436, 650769, 650773, 27073972, 1917014440, 1875⟩,
    ⟨97, 739, 3, 2030585, 2030588, 641964, 641969, 27184554, 1900209223, 1759⟩,
    ⟨97, 743, 3, 2035984, 2035987, 636134, 636138, 27258026, 1889163230, 1686⟩,
    ⟨97, 751, 3, 2046693, 2046696, 624568, 624572, 27404379, 1867439044, 1548⟩,
    ⟨97, 757, 3, 2054651, 2054654, 615973, 615977, 27513632, 1851457187, 1451⟩,
    ⟨97, 761, 3, 2059921, 2059924, 610282, 610286, 27586228, 1840950467, 1390⟩,
    ⟨97, 769, 3, 2070378, 2070381, 598988, 598992, 27730849, 1820275744, 1273⟩,
    ⟨97, 773, 3, 2075567, 2075570, 593384, 593388, 27802877, 1810103449, 1219⟩,
    ⟨97, 787, 3, 2093516, 2093519, 573999, 574003, 28053520, 1775352505, 1043⟩,
    ⟨97, 797, 3, 2106142, 2106145, 560363, 560367, 28231188, 1751308105, 932⟩,
    ⟨97, 809, 3, 2121086, 2121089, 544223, 544228, 28442925, 1723268877, 812⟩,
    ⟨97, 811, 3, 2123556, 2123559, 541556, 541560, 28478061, 1718679044, 794⟩,
    ⟨97, 821, 3, 2135811, 2135814, 528320, 528325, 28653097, 1696080493, 706⟩,
    ⟨97, 823, 3, 2138244, 2138247, 525693, 525697, 28687976, 1691630738, 690⟩,
    ⟨97, 827, 3, 2143092, 2143095, 520457, 520461, 28757607, 1682796508, 658⟩,
    ⟨97, 829, 3, 2145508, 2145511, 517848, 517852, 28792360, 1678411814, 643⟩]

/-- The principal sum at 97 on (691, 829] is at most the rational sum of
the checked logarithm and weight products. Only the left interval includes a shared endpoint. -/
public theorem uniform_segment97_7 :
    principalSegment 97 691 829 ≤ ((185313570441219 / 100000000000000000 : ℚ) : ℝ) := by
  exact
    principal_segment_of_keys (by decide) (by decide) rows (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel)

end PseudoPrime.PrimeTestBounds.MillerRabin
