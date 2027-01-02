/-
Copyright (c) 2026 Mizar. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mizar
-/

module

public import PseudoPrime.PrimeTestBounds.MillerRabin.QuarterPrincipalEulerUpper

/-! # Principal upper bound at 184 on (569, 719] -/

namespace PseudoPrime.PrimeTestBounds.MillerRabin

/-- Logarithm, coordinate, root and exponential inputs for the local weight check. -/
private noncomputable def rows : List (UpperRow 1000 1000000) :=
  [⟨184, 571, 2, 1131, 1134, 1610, 1614, 23895, 5002811219, 764⟩,
    ⟨184, 577, 2, 1141, 1144, 1599, 1603, 24020, 4948081859, 743⟩,
    ⟨184, 587, 2, 1159, 1162, 1580, 1584, 24228, 4854955804, 707⟩,
    ⟨184, 593, 2, 1169, 1172, 1569, 1573, 24351, 4801843941, 687⟩,
    ⟨184, 599, 2, 1179, 1182, 1558, 1562, 24474, 4749313108, 667⟩,
    ⟨184, 601, 2, 1182, 1185, 1555, 1559, 24515, 4735086519, 662⟩,
    ⟨184, 607, 2, 1192, 1195, 1544, 1548, 24637, 4683285991, 643⟩,
    ⟨184, 613, 2, 1202, 1205, 1533, 1537, 24758, 4632052148, 624⟩,
    ⟨184, 617, 2, 1208, 1211, 1527, 1531, 24839, 4604343046, 613⟩,
    ⟨184, 619, 2, 1212, 1215, 1522, 1527, 24879, 4581378787, 607⟩,
    ⟨184, 625, 2, 1221, 1224, 1513, 1517, 25000, 4540331371, 590⟩,
    ⟨184, 631, 2, 1231, 1234, 1502, 1506, 25119, 4490661410, 573⟩,
    ⟨184, 641, 2, 1247, 1250, 1485, 1489, 25317, 4414965405, 546⟩,
    ⟨184, 643, 2, 1250, 1253, 1481, 1485, 25357, 4397340814, 540⟩,
    ⟨184, 647, 2, 1256, 1259, 1475, 1479, 25436, 4371035767, 531⟩,
    ⟨184, 653, 2, 1265, 1268, 1465, 1469, 25553, 4327543233, 516⟩,
    ⟨184, 659, 2, 1274, 1277, 1455, 1460, 25670, 4284483457, 503⟩,
    ⟨184, 661, 2, 1277, 1280, 1452, 1456, 25709, 4271649271, 497⟩,
    ⟨184, 673, 2, 1295, 1298, 1433, 1437, 25942, 4191254105, 470⟩,
    ⟨184, 677, 2, 1301, 1304, 1426, 1430, 26019, 4162017776, 461⟩,
    ⟨184, 683, 2, 1310, 1313, 1416, 1421, 26134, 4120605004, 449⟩,
    ⟨184, 691, 2, 1322, 1325, 1404, 1408, 26286, 4071453245, 431⟩,
    ⟨184, 701, 2, 1336, 1339, 1388, 1393, 26476, 4006828370, 413⟩,
    ⟨184, 709, 2, 1347, 1350, 1377, 1381, 26627, 3962994783, 397⟩,
    ⟨184, 719, 2, 1361, 1364, 1361, 1366, 26814, 3900091436, 379⟩]

/-- The principal sum at 184 on (569, 719] is at most the rational sum of
the checked logarithm and weight products. Only the left interval includes a shared endpoint. -/
public theorem quarter_segment184_5 :
    principalSegment 184 569 719 ≤ ((218727760458024293889 / 2500000000000000000000 : ℚ) : ℝ) := by
  exact
    principalSegment_euler_le (by decide) (by decide) rows (by decide +kernel) (by decide +kernel)
      (by decide +kernel)

end PseudoPrime.PrimeTestBounds.MillerRabin
