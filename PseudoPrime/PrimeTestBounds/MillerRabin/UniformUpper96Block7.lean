/-
Copyright (c) 2026 Mizar. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mizar
-/

module

public import PseudoPrime.PrimeTestBounds.MillerRabin.UniformPrincipalUpperRows
import all PseudoPrime.PrimeTestBounds.MillerRabin.UniformPrincipalUpperRows

/-! # Principal upper bound at 96 on (691, 829] -/

namespace PseudoPrime.PrimeTestBounds.MillerRabin

/-- Logarithm, coordinate, root and exponential inputs for the local weight check. -/
private def rows : List (UpperRow 1000000 100000000) :=
  [⟨96, 701, 3, 1988158, 1988161, 687786, 687790, 26476404, 1989306323, 2436⟩,
    ⟨96, 709, 3, 1999506, 1999509, 675530, 675534, 26627053, 1965074184, 2241⟩,
    ⟨96, 719, 3, 2013512, 2013515, 660403, 660408, 26814175, 1935572208, 2018⟩,
    ⟨96, 727, 3, 2024577, 2024580, 648453, 648457, 26962937, 1912579773, 1853⟩,
    ⟨96, 729, 3, 2027324, 2027327, 645486, 645491, 27000000, 1906913559, 1814⟩,
    ⟨96, 733, 3, 2032796, 2032799, 639577, 639581, 27073972, 1895678832, 1738⟩,
    ⟨96, 739, 3, 2040948, 2040951, 630772, 630777, 27184554, 1879060649, 1630⟩,
    ⟨96, 743, 3, 2046346, 2046349, 624943, 624947, 27258026, 1868139464, 1561⟩,
    ⟨96, 751, 3, 2057056, 2057059, 613376, 613380, 27404379, 1846655190, 1430⟩,
    ⟨96, 757, 3, 2065014, 2065017, 604781, 604785, 27513632, 1830851203, 1339⟩,
    ⟨96, 761, 3, 2070284, 2070287, 599090, 599094, 27586228, 1820461422, 1281⟩,
    ⟨96, 769, 3, 2080741, 2080744, 587796, 587800, 27730849, 1800016800, 1172⟩,
    ⟨96, 773, 3, 2085929, 2085932, 582193, 582197, 27802877, 1789959506, 1121⟩,
    ⟨96, 787, 3, 2103879, 2103882, 562807, 562811, 28053520, 1755593536, 956⟩,
    ⟨96, 797, 3, 2116505, 2116508, 549171, 549175, 28231188, 1731816741, 852⟩,
    ⟨96, 809, 3, 2131449, 2131452, 533031, 533036, 28442925, 1704089579, 740⟩,
    ⟨96, 811, 3, 2133918, 2133921, 530365, 530369, 28478061, 1699552528, 723⟩,
    ⟨96, 821, 3, 2146173, 2146176, 517129, 517134, 28653097, 1677205469, 642⟩,
    ⟨96, 823, 3, 2148607, 2148610, 514501, 514505, 28687976, 1672803560, 627⟩,
    ⟨96, 827, 3, 2153455, 2153458, 509265, 509269, 28757607, 1664067651, 597⟩,
    ⟨96, 829, 3, 2155870, 2155873, 506657, 506661, 28792360, 1659733417, 583⟩]

/-- The principal sum at 96 on (691, 829] is at most the rational sum of
the checked logarithm and weight products. Only the left interval includes a shared endpoint. -/
public theorem uniform_segment96_7 :
    principalSegment 96 691 829 ≤ ((85548560662879 / 50000000000000000 : ℚ) : ℝ) := by
  exact
    principal_segment_of_keys (by decide) (by decide) rows (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel)

end PseudoPrime.PrimeTestBounds.MillerRabin
