/-
Copyright (c) 2026 Mizar. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mizar
-/

module

public import PseudoPrime.PrimeTestBounds.MillerRabin.QuarterPrincipalEulerUpper

/-! # Principal upper bound at 109 on (419, 569] -/

namespace PseudoPrime.PrimeTestBounds.MillerRabin

/-- Logarithm, coordinate, root and exponential inputs for the local weight check. -/
private noncomputable def rows : List (UpperRow 1000 1000000) :=
  [⟨109, 421, 2, 1350, 1353, 1373, 1377, 20518, 3947174465, 510⟩,
    ⟨109, 431, 2, 1373, 1376, 1348, 1353, 20760, 3849718381, 473⟩,
    ⟨109, 433, 2, 1378, 1381, 1343, 1347, 20808, 3830517831, 464⟩,
    ⟨109, 439, 2, 1392, 1395, 1328, 1332, 20952, 3773488852, 442⟩,
    ⟨109, 443, 2, 1401, 1404, 1318, 1322, 21047, 3735942011, 428⟩,
    ⟨109, 449, 2, 1414, 1417, 1304, 1308, 21189, 3684003243, 409⟩,
    ⟨109, 457, 2, 1432, 1435, 1285, 1289, 21377, 3614667950, 384⟩,
    ⟨109, 461, 2, 1441, 1444, 1275, 1279, 21470, 3578701404, 372⟩,
    ⟨109, 463, 2, 1445, 1448, 1271, 1275, 21517, 3564415189, 367⟩,
    ⟨109, 467, 2, 1453, 1456, 1262, 1266, 21610, 3532479379, 356⟩,
    ⟨109, 479, 2, 1479, 1482, 1234, 1238, 21886, 3434941857, 323⟩,
    ⟨109, 487, 2, 1495, 1498, 1217, 1221, 22068, 3377041389, 304⟩,
    ⟨109, 491, 2, 1504, 1507, 1207, 1211, 22158, 3343439268, 293⟩,
    ⟨109, 499, 2, 1520, 1523, 1190, 1194, 22338, 3287081202, 276⟩,
    ⟨109, 503, 2, 1528, 1531, 1181, 1185, 22427, 3257630199, 267⟩,
    ⟨109, 509, 2, 1540, 1543, 1168, 1172, 22561, 3215555086, 255⟩,
    ⟨109, 512, 2, 1545, 1548, 1163, 1167, 22627, 3199517438, 250⟩,
    ⟨109, 521, 2, 1563, 1566, 1143, 1147, 22825, 3136162748, 232⟩,
    ⟨109, 523, 2, 1567, 1570, 1139, 1143, 22869, 3123643152, 228⟩,
    ⟨109, 529, 2, 1578, 1581, 1127, 1131, 23000, 3086383440, 218⟩,
    ⟨109, 541, 2, 1601, 1604, 1102, 1106, 23259, 3010180361, 197⟩,
    ⟨109, 547, 2, 1612, 1615, 1090, 1095, 23388, 2974274067, 189⟩,
    ⟨109, 557, 2, 1630, 1633, 1071, 1075, 23600, 2918296332, 174⟩,
    ⟨109, 563, 2, 1640, 1643, 1060, 1064, 23727, 2886370983, 166⟩,
    ⟨109, 569, 2, 1651, 1654, 1048, 1052, 23853, 2851941521, 158⟩]

/-- The principal sum at 109 on (419, 569] is at most the rational sum of
the checked logarithm and weight products. Only the left interval includes a shared endpoint. -/
public theorem quarter_segment109_4 :
    principalSegment 109 419 569 ≤ ((7126987020582019821 / 156250000000000000000 : ℚ) : ℝ) := by
  exact
    principalSegment_euler_le (by decide) (by decide) rows (by decide +kernel) (by decide +kernel)
      (by decide +kernel)

end PseudoPrime.PrimeTestBounds.MillerRabin
