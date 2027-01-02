/-
Copyright (c) 2026 Mizar. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mizar
-/

module

public import PseudoPrime.PrimeTestBounds.MillerRabin.QuarterPrincipalEulerUpper

/-! # Principal upper bound at 109 on (569, 719] -/

namespace PseudoPrime.PrimeTestBounds.MillerRabin

/-- Logarithm, coordinate, root and exponential inputs for the local weight check. -/
private noncomputable def rows : List (UpperRow 1000 1000000) :=
  [⟨109, 571, 2, 1655, 1658, 1044, 1048, 23895, 2840556542, 156⟩,
    ⟨109, 577, 2, 1665, 1668, 1033, 1037, 24020, 2809481644, 149⟩,
    ⟨109, 587, 2, 1682, 1685, 1015, 1019, 24228, 2759363392, 137⟩,
    ⟨109, 593, 2, 1692, 1695, 1004, 1008, 24351, 2729176726, 131⟩,
    ⟨109, 599, 2, 1702, 1705, 993, 997, 24474, 2699320292, 125⟩,
    ⟨109, 601, 2, 1706, 1709, 989, 993, 24515, 2688544576, 123⟩,
    ⟨109, 607, 2, 1716, 1719, 978, 982, 24637, 2659132650, 117⟩,
    ⟨109, 613, 2, 1726, 1729, 967, 971, 24758, 2630042480, 111⟩,
    ⟨109, 617, 3, 1732, 1735, 961, 965, 24839, 2614309472, 108⟩,
    ⟨109, 619, 3, 1735, 1738, 957, 962, 24879, 2603873120, 106⟩,
    ⟨109, 625, 3, 1745, 1748, 947, 951, 25000, 2577964148, 101⟩,
    ⟨109, 631, 3, 1754, 1757, 937, 941, 25119, 2552312978, 96⟩,
    ⟨109, 641, 3, 1770, 1773, 920, 924, 25317, 2509290383, 89⟩,
    ⟨109, 643, 3, 1773, 1776, 916, 921, 25357, 2499273269, 88⟩,
    ⟨109, 647, 3, 1779, 1782, 910, 914, 25436, 2484322527, 85⟩,
    ⟨109, 653, 3, 1789, 1792, 899, 903, 25553, 2457144731, 80⟩,
    ⟨109, 659, 3, 1798, 1801, 889, 894, 25670, 2432695732, 77⟩,
    ⟨109, 661, 3, 1801, 1804, 886, 890, 25709, 2425408583, 75⟩,
    ⟨109, 673, 3, 1819, 1822, 867, 871, 25942, 2379760846, 68⟩,
    ⟨109, 677, 3, 1825, 1828, 860, 864, 26019, 2363160689, 66⟩,
    ⟨109, 683, 3, 1834, 1837, 851, 855, 26134, 2341987665, 63⟩,
    ⟨109, 691, 3, 1845, 1848, 839, 843, 26286, 2314051763, 59⟩,
    ⟨109, 701, 3, 1860, 1863, 822, 827, 26476, 2275045377, 54⟩,
    ⟨109, 709, 3, 1871, 1874, 811, 815, 26627, 2250157015, 51⟩,
    ⟨109, 719, 3, 1885, 1888, 795, 800, 26814, 2214440992, 46⟩]

/-- The principal sum at 109 on (569, 719] is at most the rational sum of
the checked logarithm and weight products. Only the left interval includes a shared endpoint. -/
public theorem quarter_segment109_5 :
    principalSegment 109 569 719 ≤ ((14713562250412416997 / 1000000000000000000000 : ℚ) : ℝ) := by
  exact
    principalSegment_euler_le (by decide) (by decide) rows (by decide +kernel) (by decide +kernel)
      (by decide +kernel)

end PseudoPrime.PrimeTestBounds.MillerRabin
