/-
Copyright (c) 2026 Mizar. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mizar
-/

module

public import PseudoPrime.PrimeTestBounds.MillerRabin.QuarterPrincipalEulerUpper

/-! # Principal upper bound at 141 on (569, 719] -/

namespace PseudoPrime.PrimeTestBounds.MillerRabin

/-- Logarithm, coordinate, root and exponential inputs for the local weight check. -/
private noncomputable def rows : List (UpperRow 1000 1000000) :=
  [⟨141, 571, 2, 1397, 1400, 1323, 1327, 23895, 3754668497, 383⟩,
    ⟨141, 577, 2, 1408, 1411, 1311, 1315, 24020, 3709881732, 368⟩,
    ⟨141, 587, 2, 1425, 1428, 1292, 1296, 24228, 3640059392, 346⟩,
    ⟨141, 593, 2, 1435, 1438, 1281, 1286, 24351, 3600238156, 335⟩,
    ⟨141, 599, 2, 1445, 1448, 1271, 1275, 24474, 3564415189, 322⟩,
    ⟨141, 601, 2, 1448, 1451, 1267, 1272, 24515, 3550186006, 319⟩,
    ⟨141, 607, 2, 1458, 1461, 1257, 1261, 24637, 3514861064, 307⟩,
    ⟨141, 613, 2, 1468, 1471, 1246, 1250, 24758, 3476409463, 296⟩,
    ⟨141, 617, 2, 1475, 1478, 1238, 1242, 24839, 3448709139, 288⟩,
    ⟨141, 619, 2, 1478, 1481, 1235, 1239, 24879, 3438378515, 285⟩,
    ⟨141, 625, 2, 1487, 1490, 1225, 1230, 25000, 3404166077, 276⟩,
    ⟨141, 631, 2, 1497, 1500, 1215, 1219, 25119, 3370294056, 265⟩,
    ⟨141, 641, 2, 1513, 1516, 1197, 1201, 25317, 3310171492, 249⟩,
    ⟨141, 643, 2, 1516, 1519, 1194, 1198, 25357, 3300255857, 246⟩,
    ⟨141, 647, 2, 1522, 1525, 1188, 1192, 25436, 3280513610, 241⟩,
    ⟨141, 653, 2, 1531, 1534, 1178, 1182, 25553, 3247871951, 232⟩,
    ⟨141, 659, 2, 1540, 1543, 1168, 1172, 25670, 3215555086, 224⟩,
    ⟨141, 661, 2, 1543, 1546, 1165, 1169, 25709, 3205922879, 221⟩,
    ⟨141, 673, 2, 1561, 1564, 1145, 1150, 25942, 3142441351, 206⟩,
    ⟨141, 677, 2, 1567, 1570, 1139, 1143, 26019, 3123643152, 201⟩,
    ⟨141, 683, 2, 1576, 1579, 1129, 1133, 26134, 3092562385, 193⟩,
    ⟨141, 691, 2, 1588, 1591, 1116, 1120, 26286, 3052619266, 184⟩,
    ⟨141, 701, 2, 1602, 1605, 1101, 1105, 26476, 3007171687, 173⟩,
    ⟨141, 709, 2, 1614, 1617, 1088, 1092, 26627, 2968331463, 164⟩,
    ⟨141, 719, 2, 1628, 1631, 1073, 1077, 26814, 2924138764, 155⟩]

/-- The principal sum at 141 on (569, 719] is at most the rational sum of
the checked logarithm and weight products. Only the left interval includes a shared endpoint. -/
public theorem quarter_segment141_5 :
    principalSegment 141 569 719 ≤ ((40414624664124090567 / 1000000000000000000000 : ℚ) : ℝ) := by
  exact
    principalSegment_euler_le (by decide) (by decide) rows (by decide +kernel) (by decide +kernel)
      (by decide +kernel)

end PseudoPrime.PrimeTestBounds.MillerRabin
