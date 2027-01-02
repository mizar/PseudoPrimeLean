/-
Copyright (c) 2026 Mizar. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mizar
-/

module

public import PseudoPrime.PrimeTestBounds.MillerRabin.UniformPrincipalUpperRows
import all PseudoPrime.PrimeTestBounds.MillerRabin.UniformPrincipalUpperRows

/-! # Principal upper bound at 59 on (157, 277] -/

namespace PseudoPrime.PrimeTestBounds.MillerRabin

/-- Logarithm, coordinate, root and exponential inputs for the local weight check. -/
private noncomputable def rows : List (UpperRow 1000 1000000) :=
  [⟨59, 163, 1, 1015, 1018, 1735, 1739, 12767, 5668927797, 1832⟩,
    ⟨59, 167, 2, 1039, 1042, 1709, 1713, 12922, 5523435271, 1723⟩,
    ⟨59, 169, 2, 1051, 1054, 1696, 1700, 13000, 5452095326, 1670⟩,
    ⟨59, 173, 2, 1074, 1077, 1671, 1676, 13152, 5317482614, 1576⟩,
    ⟨59, 179, 2, 1108, 1111, 1635, 1639, 13379, 5129457988, 1437⟩,
    ⟨59, 181, 2, 1119, 1122, 1623, 1627, 13453, 5068272342, 1394⟩,
    ⟨59, 191, 2, 1173, 1176, 1564, 1569, 13820, 4777894644, 1201⟩,
    ⟨59, 193, 2, 1184, 1187, 1553, 1557, 13892, 4725625806, 1162⟩,
    ⟨59, 197, 2, 1204, 1207, 1531, 1535, 14035, 4622797302, 1095⟩,
    ⟨59, 199, 2, 1214, 1217, 1520, 1524, 14106, 4572225188, 1063⟩,
    ⟨59, 211, 2, 1273, 1276, 1456, 1461, 14525, 4288770085, 891⟩,
    ⟨59, 223, 2, 1328, 1331, 1397, 1401, 14933, 4043052591, 745⟩,
    ⟨59, 227, 2, 1346, 1349, 1378, 1382, 15066, 3966959759, 703⟩,
    ⟨59, 229, 2, 1355, 1358, 1368, 1372, 15132, 3927487853, 682⟩,
    ⟨59, 233, 2, 1372, 1375, 1350, 1354, 15264, 3857425524, 645⟩,
    ⟨59, 239, 2, 1397, 1400, 1323, 1327, 15459, 3754668497, 591⟩,
    ⟨59, 241, 2, 1406, 1409, 1313, 1317, 15524, 3717308920, 573⟩,
    ⟨59, 243, 2, 1414, 1417, 1304, 1308, 15588, 3684003243, 556⟩,
    ⟨59, 251, 2, 1446, 1449, 1270, 1274, 15842, 3560852556, 496⟩,
    ⟨59, 256, 2, 1466, 1469, 1248, 1252, 16000, 3483369240, 460⟩,
    ⟨59, 257, 2, 1470, 1473, 1244, 1248, 16031, 3469463592, 454⟩,
    ⟨59, 263, 2, 1493, 1496, 1219, 1223, 16217, 3383802234, 416⟩,
    ⟨59, 269, 2, 1516, 1519, 1194, 1198, 16401, 3300255857, 380⟩,
    ⟨59, 271, 2, 1523, 1526, 1186, 1191, 16462, 3273959137, 371⟩,
    ⟨59, 277, 2, 1545, 1548, 1163, 1167, 16643, 3199517438, 339⟩]

/-- The principal sum at 59 on (157, 277] is at most the rational sum of
the checked logarithm and weight products. Only the left interval includes a shared endpoint. -/
public theorem quarter_segment59_2 :
    principalSegment 59 157 277 ≤ ((109921403574307 / 1000000000000000 : ℚ) : ℝ) := by
  exact
    principal_segment_of_keys (by decide) (by decide) rows (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel)

end PseudoPrime.PrimeTestBounds.MillerRabin
