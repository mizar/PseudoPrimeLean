/-
Copyright (c) 2026 Mizar. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mizar
-/

module

public import PseudoPrime.PrimeTestBounds.MillerRabin.QuarterPrincipalEulerUpper

/-! # Principal upper bound at 109 on (277, 419] -/

namespace PseudoPrime.PrimeTestBounds.MillerRabin

/-- Logarithm, coordinate, root and exponential inputs for the local weight check. -/
private noncomputable def rows : List (UpperRow 1000 1000000) :=
  [⟨109, 281, 1, 946, 949, 1810, 1814, 16763, 6110447425, 1599⟩,
    ⟨109, 283, 1, 953, 956, 1802, 1806, 16822, 6061758861, 1571⟩,
    ⟨109, 289, 1, 974, 977, 1779, 1784, 17000, 5923929518, 1496⟩,
    ⟨109, 293, 1, 987, 990, 1765, 1770, 17117, 5841572347, 1448⟩,
    ⟨109, 307, 1, 1034, 1037, 1715, 1719, 17521, 5556675503, 1285⟩,
    ⟨109, 311, 2, 1047, 1050, 1701, 1705, 17635, 5479424068, 1243⟩,
    ⟨109, 313, 2, 1053, 1056, 1694, 1698, 17691, 5441202034, 1222⟩,
    ⟨109, 317, 2, 1066, 1069, 1680, 1684, 17804, 5365555963, 1182⟩,
    ⟨109, 331, 2, 1109, 1112, 1634, 1638, 18193, 5124331097, 1055⟩,
    ⟨109, 337, 2, 1127, 1130, 1614, 1618, 18357, 5022862542, 1003⟩,
    ⟨109, 343, 2, 1145, 1148, 1595, 1599, 18520, 4928329062, 955⟩,
    ⟨109, 347, 2, 1156, 1159, 1583, 1587, 18627, 4869542538, 925⟩,
    ⟨109, 349, 2, 1162, 1165, 1576, 1581, 18681, 4835574767, 912⟩,
    ⟨109, 353, 2, 1174, 1177, 1563, 1568, 18788, 4773119137, 881⟩,
    ⟨109, 359, 2, 1190, 1193, 1546, 1550, 18947, 4692661936, 839⟩,
    ⟨109, 361, 2, 1196, 1199, 1540, 1544, 19000, 4664590262, 826⟩,
    ⟨109, 367, 2, 1213, 1216, 1521, 1525, 19157, 4576799700, 784⟩,
    ⟨109, 373, 2, 1229, 1232, 1504, 1508, 19313, 4499651719, 748⟩,
    ⟨109, 379, 2, 1245, 1248, 1487, 1491, 19467, 4423804171, 714⟩,
    ⟨109, 383, 2, 1255, 1258, 1476, 1480, 19570, 4375408987, 692⟩,
    ⟨109, 389, 2, 1271, 1274, 1459, 1463, 19723, 4301655715, 659⟩,
    ⟨109, 397, 2, 1291, 1294, 1437, 1441, 19924, 4208052695, 618⟩,
    ⟨109, 401, 2, 1301, 1304, 1426, 1430, 20024, 4162017776, 598⟩,
    ⟨109, 409, 2, 1321, 1324, 1405, 1409, 20223, 4075526735, 562⟩,
    ⟨109, 419, 2, 1345, 1348, 1379, 1383, 20469, 3970928704, 519⟩]

/-- The principal sum at 109 on (277, 419] is at most the rational sum of
the checked logarithm and weight products. Only the left interval includes a shared endpoint. -/
public theorem quarter_segment109_3 :
    principalSegment 109 277 419 ≤ ((654575509356515101341 / 5000000000000000000000 : ℚ) : ℝ) := by
  exact
    principalSegment_euler_le (by decide) (by decide) rows (by decide +kernel) (by decide +kernel)
      (by decide +kernel)

end PseudoPrime.PrimeTestBounds.MillerRabin
