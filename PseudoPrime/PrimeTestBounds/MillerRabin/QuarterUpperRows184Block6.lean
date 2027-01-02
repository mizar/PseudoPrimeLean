/-
Copyright (c) 2026 Mizar. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mizar
-/

module

public import PseudoPrime.PrimeTestBounds.MillerRabin.QuarterPrincipalEulerUpper

/-! # Principal upper bound at 184 on (719, 877] -/

namespace PseudoPrime.PrimeTestBounds.MillerRabin

/-- Logarithm, coordinate, root and exponential inputs for the local weight check. -/
private noncomputable def rows : List (UpperRow 1000 1000000) :=
  [⟨184, 727, 2, 1372, 1375, 1350, 1354, 26962, 3857425524, 365⟩,
    ⟨184, 729, 2, 1375, 1378, 1346, 1350, 27000, 3842026640, 361⟩,
    ⟨184, 733, 2, 1381, 1384, 1340, 1344, 27073, 3819043499, 354⟩,
    ⟨184, 739, 2, 1389, 1392, 1331, 1335, 27184, 3784826314, 344⟩,
    ⟨184, 743, 2, 1394, 1397, 1326, 1330, 27258, 3765949417, 338⟩,
    ⟨184, 751, 2, 1405, 1408, 1314, 1318, 27404, 3721028090, 326⟩,
    ⟨184, 757, 2, 1413, 1416, 1305, 1309, 27513, 3687689086, 316⟩,
    ⟨184, 761, 2, 1418, 1421, 1300, 1304, 27586, 3669296661, 311⟩,
    ⟨184, 769, 2, 1429, 1432, 1288, 1292, 27730, 3625528235, 299⟩,
    ⟨184, 773, 2, 1434, 1437, 1283, 1287, 27802, 3607445838, 294⟩,
    ⟨184, 787, 2, 1452, 1455, 1263, 1267, 28053, 3536013626, 275⟩,
    ⟨184, 797, 2, 1464, 1467, 1250, 1254, 28231, 3490342951, 263⟩,
    ⟨184, 809, 2, 1479, 1482, 1234, 1238, 28442, 3434941857, 249⟩,
    ⟨184, 811, 2, 1482, 1485, 1231, 1235, 28478, 3424652471, 246⟩,
    ⟨184, 821, 2, 1494, 1497, 1218, 1222, 28653, 3380420122, 235⟩,
    ⟨184, 823, 2, 1497, 1500, 1215, 1219, 28687, 3370294056, 232⟩,
    ⟨184, 827, 2, 1501, 1504, 1210, 1214, 28757, 3353484645, 228⟩,
    ⟨184, 829, 2, 1504, 1507, 1207, 1211, 28792, 3343439268, 226⟩,
    ⟨184, 839, 2, 1516, 1519, 1194, 1198, 28965, 3300255857, 216⟩,
    ⟨184, 841, 2, 1518, 1521, 1192, 1196, 29000, 3293661942, 214⟩,
    ⟨184, 853, 2, 1532, 1535, 1177, 1181, 29206, 3244625705, 203⟩,
    ⟨184, 857, 2, 1537, 1540, 1171, 1176, 29274, 3225216236, 199⟩,
    ⟨184, 859, 2, 1539, 1542, 1169, 1173, 29308, 3218772249, 197⟩,
    ⟨184, 863, 2, 1544, 1547, 1164, 1168, 29376, 3202718558, 193⟩,
    ⟨184, 877, 2, 1560, 1563, 1146, 1151, 29614, 3145585363, 181⟩]

/-- The principal sum at 184 on (719, 877] is at most the rational sum of
the checked logarithm and weight products. Only the left interval includes a shared endpoint. -/
public theorem quarter_segment184_6 :
    principalSegment 184 719 877 ≤ ((417440256350564089689 / 10000000000000000000000 : ℚ) : ℝ) := by
  exact
    principalSegment_euler_le (by decide) (by decide) rows (by decide +kernel) (by decide +kernel)
      (by decide +kernel)

end PseudoPrime.PrimeTestBounds.MillerRabin
