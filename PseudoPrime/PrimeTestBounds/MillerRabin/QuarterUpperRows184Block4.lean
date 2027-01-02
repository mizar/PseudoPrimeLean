/-
Copyright (c) 2026 Mizar. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mizar
-/

module

public import PseudoPrime.PrimeTestBounds.MillerRabin.QuarterPrincipalEulerUpper

/-! # Principal upper bound at 184 on (419, 569] -/

namespace PseudoPrime.PrimeTestBounds.MillerRabin

/-- Logarithm, coordinate, root and exponential inputs for the local weight check. -/
private noncomputable def rows : List (UpperRow 1000 1000000) :=
  [⟨184, 421, 1, 826, 829, 1939, 1943, 20518, 6951795688, 1618⟩,
    ⟨184, 431, 1, 850, 853, 1913, 1917, 20760, 6773378473, 1535⟩,
    ⟨184, 433, 1, 854, 857, 1909, 1913, 20808, 6746339077, 1521⟩,
    ⟨184, 439, 1, 868, 871, 1894, 1898, 20952, 6645899173, 1475⟩,
    ⟨184, 443, 1, 877, 880, 1884, 1888, 21047, 6579771370, 1444⟩,
    ⟨184, 449, 1, 891, 894, 1869, 1873, 21189, 6481811335, 1399⟩,
    ⟨184, 457, 1, 908, 911, 1851, 1855, 21377, 6366182511, 1345⟩,
    ⟨184, 461, 1, 917, 920, 1841, 1845, 21470, 6302837939, 1317⟩,
    ⟨184, 463, 1, 921, 924, 1837, 1841, 21517, 6277676943, 1305⟩,
    ⟨184, 467, 1, 930, 933, 1827, 1831, 21610, 6215213014, 1277⟩,
    ⟨184, 479, 1, 955, 958, 1800, 1804, 21886, 6049647458, 1203⟩,
    ⟨184, 487, 1, 972, 975, 1782, 1786, 22068, 5941727991, 1155⟩,
    ⟨184, 491, 1, 980, 983, 1773, 1777, 22158, 5888492359, 1132⟩,
    ⟨184, 499, 1, 996, 999, 1756, 1760, 22338, 5789234074, 1089⟩,
    ⟨184, 503, 1, 1004, 1007, 1747, 1751, 22427, 5737364732, 1067⟩,
    ⟨184, 509, 1, 1016, 1019, 1734, 1738, 22561, 5663261701, 1035⟩,
    ⟨184, 512, 1, 1022, 1025, 1728, 1732, 22627, 5629383866, 1020⟩,
    ⟨184, 521, 2, 1039, 1042, 1709, 1713, 22825, 5523435271, 975⟩,
    ⟨184, 523, 2, 1043, 1046, 1705, 1709, 22869, 5501385661, 966⟩,
    ⟨184, 529, 2, 1055, 1058, 1692, 1696, 23000, 5430330507, 937⟩,
    ⟨184, 541, 2, 1077, 1080, 1668, 1672, 23259, 5301554072, 884⟩,
    ⟨184, 547, 2, 1088, 1091, 1656, 1660, 23388, 5238315611, 858⟩,
    ⟨184, 557, 2, 1106, 1109, 1637, 1641, 23600, 5139727172, 818⟩,
    ⟨184, 563, 2, 1117, 1120, 1625, 1629, 23727, 5078419029, 794⟩,
    ⟨184, 569, 2, 1127, 1130, 1614, 1618, 23853, 5022862542, 772⟩]

/-- The principal sum at 184 on (419, 569] is at most the rational sum of
the checked logarithm and weight products. Only the left interval includes a shared endpoint. -/
public theorem quarter_segment184_4 :
    principalSegment 184 419 569 ≤ ((212643750141430354137 / 1250000000000000000000 : ℚ) : ℝ) := by
  exact
    principalSegment_euler_le (by decide) (by decide) rows (by decide +kernel) (by decide +kernel)
      (by decide +kernel)

end PseudoPrime.PrimeTestBounds.MillerRabin
