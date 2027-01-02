/-
Copyright (c) 2026 Mizar. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mizar
-/

module

public import PseudoPrime.PrimeTestBounds.MillerRabin.QuarterPrincipalEulerUpper

/-! # Principal upper bound at 109 on (719, 877] -/

namespace PseudoPrime.PrimeTestBounds.MillerRabin

/-- Logarithm, coordinate, root and exponential inputs for the local weight check. -/
private noncomputable def rows : List (UpperRow 1000 1000000) :=
  [⟨109, 727, 3, 1896, 1899, 784, 788, 26962, 2190215624, 43⟩,
    ⟨109, 729, 3, 1899, 1902, 780, 785, 27000, 2181472262, 43⟩,
    ⟨109, 733, 3, 1904, 1907, 775, 779, 27073, 2170592123, 41⟩,
    ⟨109, 739, 3, 1912, 1915, 766, 771, 27184, 2151144440, 39⟩,
    ⟨109, 743, 3, 1918, 1921, 760, 764, 27258, 2138276215, 38⟩,
    ⟨109, 751, 3, 1929, 1932, 748, 752, 27404, 2112770244, 35⟩,
    ⟨109, 757, 3, 1937, 1940, 739, 744, 27513, 2093840623, 33⟩,
    ⟨109, 761, 3, 1942, 1945, 734, 738, 27586, 2083397548, 32⟩,
    ⟨109, 769, 3, 1952, 1955, 723, 727, 27730, 2060605758, 30⟩,
    ⟨109, 773, 3, 1957, 1960, 718, 722, 27802, 2050328445, 29⟩,
    ⟨109, 787, 3, 1975, 1978, 698, 702, 28053, 2009729223, 26⟩,
    ⟨109, 797, 3, 1988, 1991, 684, 688, 28231, 1981789052, 23⟩,
    ⟨109, 809, 3, 2003, 2006, 668, 672, 28442, 1950332748, 21⟩,
    ⟨109, 811, 3, 2005, 2008, 666, 670, 28478, 1946435979, 21⟩,
    ⟨109, 821, 3, 2018, 2021, 652, 656, 28653, 1919375740, 19⟩,
    ⟨109, 823, 3, 2020, 2023, 650, 654, 28687, 1915540825, 19⟩,
    ⟨109, 827, 3, 2025, 2028, 644, 648, 28757, 1904081991, 18⟩,
    ⟨109, 829, 3, 2027, 2030, 642, 646, 28792, 1900277633, 18⟩,
    ⟨109, 839, 3, 2039, 2042, 629, 633, 28965, 1875733902, 16⟩,
    ⟨109, 841, 3, 2042, 2045, 626, 630, 29000, 1870115133, 16⟩,
    ⟨109, 853, 3, 2056, 2059, 611, 615, 29206, 1842272745, 14⟩,
    ⟨109, 857, 3, 2061, 2064, 605, 610, 29274, 1831252204, 14⟩,
    ⟨109, 859, 3, 2063, 2066, 603, 607, 29308, 1827593360, 13⟩,
    ⟨109, 863, 3, 2068, 2071, 598, 602, 29376, 1818478199, 13⟩,
    ⟨109, 877, 3, 2084, 2087, 581, 585, 29614, 1787825359, 11⟩]

/-- The principal sum at 109 on (719, 877] is at most the rational sum of
the checked logarithm and weight products. Only the left interval includes a shared endpoint. -/
public theorem quarter_segment109_6 :
    principalSegment 109 719 877 ≤ ((38710118705152820037 / 10000000000000000000000 : ℚ) : ℝ) := by
  exact
    principalSegment_euler_le (by decide) (by decide) rows (by decide +kernel) (by decide +kernel)
      (by decide +kernel)

end PseudoPrime.PrimeTestBounds.MillerRabin
