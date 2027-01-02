/-
Copyright (c) 2026 Mizar. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mizar
-/

module

public import PseudoPrime.PrimeTestBounds.MillerRabin.QuarterPrincipalEulerUpper

/-! # Principal upper bound at 141 on (1033, 1217] -/

namespace PseudoPrime.PrimeTestBounds.MillerRabin

/-- Logarithm, coordinate, root and exponential inputs for the local weight check. -/
private noncomputable def rows : List (UpperRow 1000 1000000) :=
  [⟨141, 1039, 3, 1996, 1999, 676, 680, 32233, 1965997987, 20⟩,
    ⟨141, 1049, 3, 2005, 2008, 666, 670, 32388, 1946435979, 18⟩,
    ⟨141, 1051, 3, 2007, 2010, 664, 668, 32419, 1942546999, 18⟩,
    ⟨141, 1061, 3, 2017, 2020, 653, 657, 32572, 1921296074, 17⟩,
    ⟨141, 1063, 3, 2019, 2022, 651, 655, 32603, 1917457322, 17⟩,
    ⟨141, 1069, 3, 2024, 2027, 645, 650, 32695, 1905987024, 16⟩,
    ⟨141, 1087, 3, 2041, 2044, 627, 631, 32969, 1871986184, 14⟩,
    ⟨141, 1091, 3, 2045, 2048, 623, 627, 33030, 1864513195, 14⟩,
    ⟨141, 1093, 3, 2046, 2049, 622, 626, 33060, 1862649614, 14⟩,
    ⟨141, 1097, 3, 2050, 2053, 617, 621, 33120, 1853359610, 13⟩,
    ⟨141, 1103, 3, 2056, 2059, 611, 615, 33211, 1842272745, 12⟩,
    ⟨141, 1109, 3, 2061, 2064, 605, 610, 33301, 1831252204, 12⟩,
    ⟨141, 1117, 3, 2068, 2071, 598, 602, 33421, 1818478199, 11⟩,
    ⟨141, 1123, 3, 2073, 2076, 592, 597, 33511, 1807599998, 11⟩,
    ⟨141, 1129, 3, 2079, 2082, 586, 590, 33600, 1796786870, 10⟩,
    ⟨141, 1151, 3, 2098, 2101, 565, 570, 33926, 1759447779, 9⟩,
    ⟨141, 1153, 3, 2100, 2103, 563, 567, 33955, 1755932399, 9⟩,
    ⟨141, 1163, 3, 2108, 2111, 555, 559, 34102, 1741940981, 8⟩,
    ⟨141, 1171, 3, 2115, 2118, 547, 551, 34219, 1728061048, 8⟩,
    ⟨141, 1181, 3, 2124, 2127, 537, 542, 34365, 1710866552, 7⟩,
    ⟨141, 1187, 3, 2129, 2132, 532, 536, 34452, 1702333570, 7⟩,
    ⟨141, 1193, 3, 2134, 2137, 527, 531, 34539, 1693843145, 7⟩,
    ⟨141, 1201, 3, 2141, 2144, 519, 523, 34655, 1680346458, 6⟩,
    ⟨141, 1213, 3, 2151, 2154, 508, 512, 34828, 1661963937, 6⟩,
    ⟨141, 1217, 3, 2154, 2157, 505, 509, 34885, 1656985516, 5⟩]

/-- The principal sum at 141 on (1033, 1217] is at most the rational sum of
the checked logarithm and weight products. Only the left interval includes a shared endpoint. -/
public theorem quarter_segment141_8 :
    principalSegment 141 1033 1217 ≤
      ((20247929424115639827 / 10000000000000000000000 : ℚ) : ℝ) := by
  exact
    principalSegment_euler_le (by decide) (by decide) rows (by decide +kernel) (by decide +kernel)
      (by decide +kernel)

end PseudoPrime.PrimeTestBounds.MillerRabin
