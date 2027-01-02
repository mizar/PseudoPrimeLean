/-
Copyright (c) 2026 Mizar. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mizar
-/

module

public import PseudoPrime.PrimeTestBounds.MillerRabin.QuarterPrincipalEulerUpper

/-! # Principal upper bound at 184 on (1399, 1567] -/

namespace PseudoPrime.PrimeTestBounds.MillerRabin

/-- Logarithm, coordinate, root and exponential inputs for the local weight check. -/
private noncomputable def rows : List (UpperRow 1000 1000000) :=
  [⟨184, 1409, 3, 2034, 2037, 635, 639, 37536, 1887022137, 13⟩,
    ⟨184, 1423, 3, 2044, 2047, 624, 628, 37722, 1866378643, 12⟩,
    ⟨184, 1427, 3, 2047, 2050, 621, 625, 37775, 1860787895, 12⟩,
    ⟨184, 1429, 3, 2048, 2051, 619, 624, 37802, 1857070039, 12⟩,
    ⟨184, 1433, 3, 2051, 2054, 616, 620, 37854, 1851507178, 11⟩,
    ⟨184, 1439, 3, 2055, 2058, 612, 616, 37934, 1844115943, 11⟩,
    ⟨184, 1447, 3, 2061, 2064, 605, 610, 38039, 1831252204, 11⟩,
    ⟨184, 1451, 3, 2064, 2067, 602, 606, 38091, 1825766680, 10⟩,
    ⟨184, 1453, 3, 2065, 2068, 601, 605, 38118, 1823941828, 10⟩,
    ⟨184, 1459, 3, 2069, 2072, 597, 601, 38196, 1816660632, 10⟩,
    ⟨184, 1471, 3, 2077, 2080, 588, 592, 38353, 1800384041, 9⟩,
    ⟨184, 1481, 3, 2084, 2087, 581, 585, 38483, 1787825359, 9⟩,
    ⟨184, 1483, 3, 2085, 2088, 579, 584, 38509, 1784253281, 9⟩,
    ⟨184, 1487, 3, 2088, 2091, 576, 580, 38561, 1778908543, 8⟩,
    ⟨184, 1489, 3, 2089, 2092, 575, 579, 38587, 1777130522, 8⟩,
    ⟨184, 1493, 3, 2092, 2095, 572, 576, 38639, 1771807121, 8⟩,
    ⟨184, 1499, 3, 2096, 2099, 568, 572, 38716, 1764734045, 8⟩,
    ⟨184, 1511, 3, 2104, 2107, 559, 563, 38871, 1748922698, 7⟩,
    ⟨184, 1523, 3, 2112, 2115, 550, 555, 39025, 1733253013, 7⟩,
    ⟨184, 1531, 3, 2117, 2120, 545, 549, 39127, 1724608377, 7⟩,
    ⟨184, 1543, 3, 2125, 2128, 536, 540, 39281, 1709156540, 6⟩,
    ⟨184, 1549, 3, 2129, 2132, 532, 536, 39357, 1702333570, 6⟩,
    ⟨184, 1553, 3, 2132, 2135, 529, 533, 39408, 1697234221, 6⟩,
    ⟨184, 1559, 3, 2135, 2138, 525, 530, 39484, 1690458844, 6⟩,
    ⟨184, 1567, 3, 2140, 2143, 520, 524, 39585, 1682027645, 5⟩]

/-- The principal sum at 184 on (1399, 1567] is at most the rational sum of
the checked logarithm and weight products. Only the left interval includes a shared endpoint. -/
public theorem quarter_segment184_10 :
    principalSegment 184 1399 1567 ≤
      ((16120698456736345973 / 10000000000000000000000 : ℚ) : ℝ) := by
  exact
    principalSegment_euler_le (by decide) (by decide) rows (by decide +kernel) (by decide +kernel)
      (by decide +kernel)

end PseudoPrime.PrimeTestBounds.MillerRabin
