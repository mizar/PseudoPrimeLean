/-
Copyright (c) 2026 Mizar. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mizar
-/

module

public import PseudoPrime.PrimeTestBounds.MillerRabin.QuarterPrincipalEulerUpper

/-! # Principal upper bound at 141 on (719, 877] -/

namespace PseudoPrime.PrimeTestBounds.MillerRabin

/-- Logarithm, coordinate, root and exponential inputs for the local weight check. -/
private noncomputable def rows : List (UpperRow 1000 1000000) :=
  [⟨141, 727, 2, 1639, 1642, 1061, 1065, 26962, 2889258799, 147⟩,
    ⟨141, 729, 2, 1641, 1644, 1059, 1063, 27000, 2883486054, 146⟩,
    ⟨141, 733, 2, 1647, 1650, 1053, 1057, 27073, 2866236938, 142⟩,
    ⟨141, 739, 2, 1655, 1658, 1044, 1048, 27184, 2840556542, 137⟩,
    ⟨141, 743, 2, 1660, 1663, 1038, 1043, 27258, 2823564230, 134⟩,
    ⟨141, 751, 2, 1671, 1674, 1027, 1031, 27404, 2792675224, 127⟩,
    ⟨141, 757, 2, 1679, 1682, 1018, 1022, 27513, 2767653910, 123⟩,
    ⟨141, 761, 2, 1684, 1687, 1013, 1017, 27586, 2753850179, 120⟩,
    ⟨141, 769, 2, 1695, 1698, 1001, 1005, 27730, 2721001465, 114⟩,
    ⟨141, 773, 2, 1700, 1703, 995, 999, 27802, 2704724335, 111⟩,
    ⟨141, 787, 2, 1718, 1721, 976, 980, 28053, 2653819698, 102⟩,
    ⟨141, 797, 2, 1731, 1734, 962, 966, 28231, 2616925087, 95⟩,
    ⟨141, 809, 3, 1746, 1749, 946, 950, 28442, 2575387474, 89⟩,
    ⟨141, 811, 3, 1748, 1751, 943, 948, 28478, 2567672890, 88⟩,
    ⟨141, 821, 3, 1760, 1763, 930, 935, 28653, 2534509173, 82⟩,
    ⟨141, 823, 3, 1763, 1766, 927, 931, 28687, 2526917037, 81⟩,
    ⟨141, 827, 3, 1768, 1771, 922, 926, 28757, 2514313987, 79⟩,
    ⟨141, 829, 3, 1770, 1773, 920, 924, 28792, 2509290383, 78⟩,
    ⟨141, 839, 3, 1782, 1785, 907, 911, 28965, 2476880729, 73⟩,
    ⟨141, 841, 3, 1784, 1787, 905, 909, 29000, 2471931918, 73⟩,
    ⟨141, 853, 3, 1798, 1801, 889, 894, 29206, 2432695732, 67⟩,
    ⟨141, 857, 3, 1803, 1806, 884, 888, 29274, 2420562612, 65⟩,
    ⟨141, 859, 3, 1806, 1809, 881, 885, 29308, 2413311805, 64⟩,
    ⟨141, 863, 3, 1810, 1813, 876, 881, 29376, 2401275366, 63⟩,
    ⟨141, 877, 3, 1826, 1829, 859, 863, 29614, 2360798711, 58⟩]

/-- The principal sum at 141 on (719, 877] is at most the rational sum of
the checked logarithm and weight products. Only the left interval includes a shared endpoint. -/
public theorem quarter_segment141_6 :
    principalSegment 141 719 877 ≤ ((153335582446087264623 / 10000000000000000000000 : ℚ) : ℝ) := by
  exact
    principalSegment_euler_le (by decide) (by decide) rows (by decide +kernel) (by decide +kernel)
      (by decide +kernel)

end PseudoPrime.PrimeTestBounds.MillerRabin
