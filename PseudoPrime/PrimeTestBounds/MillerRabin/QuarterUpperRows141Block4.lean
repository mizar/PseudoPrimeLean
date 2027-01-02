/-
Copyright (c) 2026 Mizar. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mizar
-/

module

public import PseudoPrime.PrimeTestBounds.MillerRabin.QuarterPrincipalEulerUpper

/-! # Principal upper bound at 141 on (419, 569] -/

namespace PseudoPrime.PrimeTestBounds.MillerRabin

/-- Logarithm, coordinate, root and exponential inputs for the local weight check. -/
private noncomputable def rows : List (UpperRow 1000 1000000) :=
  [⟨141, 421, 2, 1092, 1095, 1652, 1656, 20518, 5217404201, 970⟩,
    ⟨141, 431, 2, 1116, 1119, 1626, 1630, 20760, 5083499991, 909⟩,
    ⟨141, 433, 2, 1120, 1123, 1622, 1626, 20808, 5063206602, 900⟩,
    ⟨141, 439, 2, 1134, 1137, 1607, 1611, 20952, 4987825275, 866⟩,
    ⟨141, 443, 2, 1143, 1146, 1597, 1601, 21047, 4938195587, 844⟩,
    ⟨141, 449, 2, 1157, 1160, 1582, 1586, 21189, 4864675431, 812⟩,
    ⟨141, 457, 2, 1174, 1177, 1563, 1568, 21377, 4773119137, 775⟩,
    ⟨141, 461, 2, 1183, 1186, 1554, 1558, 21470, 4730353800, 754⟩,
    ⟨141, 463, 2, 1187, 1190, 1549, 1554, 21517, 4706761061, 746⟩,
    ⟨141, 467, 2, 1196, 1199, 1540, 1544, 21610, 4664590262, 726⟩,
    ⟨141, 479, 2, 1221, 1224, 1513, 1517, 21886, 4540331371, 674⟩,
    ⟨141, 487, 2, 1238, 1241, 1494, 1498, 22068, 4454879440, 640⟩,
    ⟨141, 491, 2, 1246, 1249, 1486, 1490, 22158, 4419382578, 625⟩,
    ⟨141, 499, 2, 1262, 1265, 1468, 1473, 22338, 4340545358, 596⟩,
    ⟨141, 503, 2, 1270, 1273, 1460, 1464, 22427, 4305959520, 581⟩,
    ⟨141, 509, 2, 1282, 1285, 1447, 1451, 22561, 4250344327, 559⟩,
    ⟨141, 512, 2, 1288, 1291, 1440, 1444, 22627, 4220695810, 548⟩,
    ⟨141, 521, 2, 1305, 1308, 1422, 1426, 22825, 4145402953, 520⟩,
    ⟨141, 523, 2, 1309, 1312, 1418, 1422, 22869, 4128854461, 514⟩,
    ⟨141, 529, 2, 1321, 1324, 1405, 1409, 23000, 4075526735, 494⟩,
    ⟨141, 541, 2, 1343, 1346, 1381, 1385, 23259, 3978878508, 459⟩,
    ⟨141, 547, 2, 1354, 1357, 1369, 1373, 23388, 3931417304, 443⟩,
    ⟨141, 557, 2, 1372, 1375, 1350, 1354, 23600, 3857425524, 417⟩,
    ⟨141, 563, 2, 1383, 1386, 1338, 1342, 23727, 3811413045, 402⟩,
    ⟨141, 569, 2, 1394, 1397, 1326, 1330, 23853, 3765949417, 387⟩]

/-- The principal sum at 141 on (419, 569] is at most the rational sum of
the checked logarithm and weight products. Only the left interval includes a shared endpoint. -/
public theorem quarter_segment141_4 :
    principalSegment 141 419 569 ≤ ((14864761627919524783 / 156250000000000000000 : ℚ) : ℝ) := by
  exact
    principalSegment_euler_le (by decide) (by decide) rows (by decide +kernel) (by decide +kernel)
      (by decide +kernel)

end PseudoPrime.PrimeTestBounds.MillerRabin
