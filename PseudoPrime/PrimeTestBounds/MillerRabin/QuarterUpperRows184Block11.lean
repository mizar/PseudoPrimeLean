/-
Copyright (c) 2026 Mizar. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mizar
-/

module

public import PseudoPrime.PrimeTestBounds.MillerRabin.QuarterPrincipalEulerUpper

/-! # Principal upper bound at 184 on (1567, 1741] -/

namespace PseudoPrime.PrimeTestBounds.MillerRabin

/-- Logarithm, coordinate, root and exponential inputs for the local weight check. -/
private noncomputable def rows : List (UpperRow 1000 1000000) :=
  [⟨184, 1571, 3, 2143, 2146, 517, 521, 39635, 1676989124, 5⟩,
    ⟨184, 1579, 3, 2148, 2151, 511, 516, 39736, 1666957316, 5⟩,
    ⟨184, 1583, 3, 2151, 2154, 508, 512, 39786, 1661963937, 5⟩,
    ⟨184, 1597, 3, 2159, 2162, 500, 504, 39962, 1648721267, 5⟩,
    ⟨184, 1601, 3, 2162, 2165, 496, 501, 40012, 1642139553, 5⟩,
    ⟨184, 1607, 3, 2166, 2169, 492, 496, 40087, 1635584116, 4⟩,
    ⟨184, 1609, 3, 2167, 2170, 491, 495, 40112, 1633949347, 4⟩,
    ⟨184, 1613, 3, 2169, 2172, 489, 493, 40162, 1630684716, 4⟩,
    ⟨184, 1619, 3, 2173, 2176, 484, 489, 40236, 1622551641, 4⟩,
    ⟨184, 1621, 3, 2174, 2177, 483, 488, 40261, 1620929900, 4⟩,
    ⟨184, 1627, 3, 2178, 2181, 479, 483, 40336, 1614459130, 4⟩,
    ⟨184, 1637, 3, 2184, 2187, 473, 477, 40459, 1604801378, 4⟩,
    ⟨184, 1657, 3, 2196, 2199, 460, 464, 40706, 1584073980, 3⟩,
    ⟨184, 1663, 3, 2200, 2203, 455, 459, 40779, 1576173379, 3⟩,
    ⟨184, 1667, 3, 2202, 2205, 453, 457, 40828, 1573024182, 3⟩,
    ⟨184, 1669, 3, 2204, 2207, 451, 455, 40853, 1569881278, 3⟩,
    ⟨184, 1681, 3, 2211, 2214, 443, 448, 41000, 1557372330, 3⟩,
    ⟨184, 1693, 3, 2218, 2221, 436, 440, 41146, 1546508790, 3⟩,
    ⟨184, 1697, 3, 2220, 2223, 434, 438, 41194, 1543418866, 3⟩,
    ⟨184, 1699, 3, 2221, 2224, 433, 437, 41218, 1541876217, 3⟩,
    ⟨184, 1709, 3, 2227, 2230, 426, 430, 41340, 1531120771, 2⟩,
    ⟨184, 1721, 3, 2234, 2237, 419, 423, 41484, 1520440350, 2⟩,
    ⟨184, 1723, 3, 2235, 2238, 417, 422, 41509, 1517402508, 2⟩,
    ⟨184, 1733, 3, 2241, 2244, 411, 415, 41629, 1508325353, 2⟩,
    ⟨184, 1741, 3, 2246, 2249, 406, 410, 41725, 1500802549, 2⟩]

/-- The principal sum at 184 on (1567, 1741] is at most the rational sum of
the checked logarithm and weight products. Only the left interval includes a shared endpoint. -/
public theorem quarter_segment184_11 :
    principalSegment 184 1567 1741 ≤ ((6327364444045907733 / 10000000000000000000000 : ℚ) : ℝ) := by
  exact
    principalSegment_euler_le (by decide) (by decide) rows (by decide +kernel) (by decide +kernel)
      (by decide +kernel)

end PseudoPrime.PrimeTestBounds.MillerRabin
