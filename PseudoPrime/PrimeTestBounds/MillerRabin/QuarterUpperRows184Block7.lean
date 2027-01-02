/-
Copyright (c) 2026 Mizar. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mizar
-/

module

public import PseudoPrime.PrimeTestBounds.MillerRabin.QuarterPrincipalEulerUpper

/-! # Principal upper bound at 184 on (877, 1033] -/

namespace PseudoPrime.PrimeTestBounds.MillerRabin

/-- Logarithm, coordinate, root and exponential inputs for the local weight check. -/
private noncomputable def rows : List (UpperRow 1000 1000000) :=
  [⟨184, 881, 2, 1565, 1568, 1141, 1145, 29681, 3129896692, 177⟩,
    ⟨184, 883, 2, 1567, 1570, 1139, 1143, 29715, 3123643152, 176⟩,
    ⟨184, 887, 2, 1571, 1574, 1135, 1139, 29782, 3111173534, 173⟩,
    ⟨184, 907, 2, 1594, 1597, 1110, 1114, 30116, 3034358389, 157⟩,
    ⟨184, 911, 2, 1598, 1601, 1105, 1110, 30182, 3019224461, 155⟩,
    ⟨184, 919, 2, 1607, 1610, 1096, 1100, 30315, 2992173356, 148⟩,
    ⟨184, 929, 2, 1618, 1621, 1084, 1088, 30479, 2956481850, 141⟩,
    ⟨184, 937, 2, 1626, 1629, 1075, 1079, 30610, 2929992895, 136⟩,
    ⟨184, 941, 2, 1631, 1634, 1070, 1074, 30675, 2915379495, 134⟩,
    ⟨184, 947, 2, 1637, 1640, 1063, 1068, 30773, 2895043098, 130⟩,
    ⟨184, 953, 2, 1643, 1646, 1057, 1061, 30870, 2877724846, 127⟩,
    ⟨184, 961, 2, 1652, 1655, 1047, 1051, 31000, 2849091006, 121⟩,
    ⟨184, 967, 2, 1658, 1661, 1041, 1045, 31096, 2832047640, 118⟩,
    ⟨184, 971, 2, 1662, 1665, 1036, 1041, 31160, 2817922744, 117⟩,
    ⟨184, 977, 2, 1668, 1671, 1030, 1034, 31256, 2801065828, 113⟩,
    ⟨184, 983, 2, 1674, 1677, 1023, 1028, 31352, 2781526834, 110⟩,
    ⟨184, 991, 2, 1682, 1685, 1015, 1019, 31480, 2759363392, 106⟩,
    ⟨184, 997, 2, 1688, 1691, 1008, 1012, 31575, 2740115297, 103⟩,
    ⟨184, 1009, 2, 1700, 1703, 995, 999, 31764, 2704724335, 97⟩,
    ⟨184, 1013, 2, 1704, 1707, 991, 995, 31827, 2693927048, 95⟩,
    ⟨184, 1019, 2, 1710, 1713, 984, 989, 31921, 2675135407, 93⟩,
    ⟨184, 1021, 2, 1712, 1715, 982, 987, 31953, 2669790480, 92⟩,
    ⟨184, 1024, 2, 1715, 1718, 979, 983, 32000, 2661793112, 90⟩,
    ⟨184, 1031, 2, 1722, 1725, 972, 976, 32109, 2643225623, 87⟩,
    ⟨184, 1033, 2, 1724, 1727, 969, 974, 32140, 2635307828, 87⟩]

/-- The principal sum at 184 on (877, 1033] is at most the rational sum of
the checked logarithm and weight products. Only the left interval includes a shared endpoint. -/
public theorem quarter_segment184_7 :
    principalSegment 184 877 1033 ≤ ((100835509392069084651 / 5000000000000000000000 : ℚ) : ℝ) := by
  exact
    principalSegment_euler_le (by decide) (by decide) rows (by decide +kernel) (by decide +kernel)
      (by decide +kernel)

end PseudoPrime.PrimeTestBounds.MillerRabin
