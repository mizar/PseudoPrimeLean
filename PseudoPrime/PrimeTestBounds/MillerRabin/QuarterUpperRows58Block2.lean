/-
Copyright (c) 2026 Mizar. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mizar
-/

module

public import PseudoPrime.PrimeTestBounds.MillerRabin.UniformPrincipalUpperRows
import all PseudoPrime.PrimeTestBounds.MillerRabin.UniformPrincipalUpperRows

/-! # Principal upper bound at 58 on (157, 277] -/

namespace PseudoPrime.PrimeTestBounds.MillerRabin

/-- Logarithm, coordinate, root and exponential inputs for the local weight check. -/
private noncomputable def rows : List (UpperRow 1000 1000000) :=
  [⟨58, 163, 1, 1032, 1035, 1717, 1721, 12767, 5567799976, 1770⟩,
    ⟨58, 167, 2, 1056, 1059, 1691, 1695, 12922, 5424902888, 1664⟩,
    ⟨58, 169, 2, 1068, 1071, 1678, 1682, 13000, 5354835575, 1612⟩,
    ⟨58, 173, 2, 1091, 1094, 1653, 1657, 13152, 5222624213, 1516⟩,
    ⟨58, 179, 2, 1125, 1128, 1616, 1620, 13379, 5032918319, 1381⟩,
    ⟨58, 181, 2, 1137, 1140, 1603, 1608, 13453, 4967913823, 1341⟩,
    ⟨58, 191, 2, 1190, 1193, 1546, 1550, 13820, 4692661936, 1150⟩,
    ⟨58, 193, 2, 1201, 1204, 1534, 1538, 13892, 4636686516, 1114⟩,
    ⟨58, 197, 2, 1221, 1224, 1513, 1517, 14035, 4540331371, 1051⟩,
    ⟨58, 199, 2, 1231, 1234, 1502, 1506, 14106, 4490661410, 1020⟩,
    ⟨58, 211, 2, 1290, 1293, 1438, 1442, 14525, 4212262854, 850⟩,
    ⟨58, 223, 2, 1345, 1348, 1379, 1383, 14933, 3970928704, 712⟩,
    ⟨58, 227, 2, 1363, 1366, 1359, 1363, 15066, 3892299049, 669⟩,
    ⟨58, 229, 2, 1372, 1375, 1350, 1354, 15132, 3857425524, 650⟩,
    ⟨58, 233, 2, 1389, 1392, 1331, 1335, 15264, 3784826314, 612⟩,
    ⟨58, 239, 2, 1415, 1418, 1303, 1307, 15459, 3680321078, 559⟩,
    ⟨58, 241, 2, 1423, 1426, 1294, 1299, 15524, 3647346795, 545⟩,
    ⟨58, 243, 2, 1431, 1434, 1286, 1290, 15588, 3618284426, 528⟩,
    ⟨58, 251, 2, 1464, 1467, 1250, 1254, 15842, 3490342951, 468⟩,
    ⟨58, 256, 2, 1483, 1486, 1230, 1234, 16000, 3421229532, 436⟩,
    ⟨58, 257, 2, 1487, 1490, 1225, 1230, 16031, 3404166077, 430⟩,
    ⟨58, 263, 2, 1510, 1513, 1200, 1205, 16217, 3320116919, 394⟩,
    ⟨58, 269, 2, 1533, 1536, 1176, 1180, 16401, 3241382702, 359⟩,
    ⟨58, 271, 2, 1540, 1543, 1168, 1172, 16462, 3215555086, 349⟩,
    ⟨58, 277, 2, 1562, 1565, 1144, 1149, 16643, 3139300480, 320⟩]

/-- The principal sum at 58 on (157, 277] is at most the rational sum of
the checked logarithm and weight products. Only the left interval includes a shared endpoint. -/
public theorem quarter_segment58_2 :
    principalSegment 58 157 277 ≤ ((105228740636403 / 1000000000000000 : ℚ) : ℝ) := by
  exact
    principal_segment_of_keys (by decide) (by decide) rows (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel)

end PseudoPrime.PrimeTestBounds.MillerRabin
