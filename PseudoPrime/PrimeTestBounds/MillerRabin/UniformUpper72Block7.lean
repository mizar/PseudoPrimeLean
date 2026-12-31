/-
Copyright (c) 2026 Mizar. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mizar
-/

module

public import PseudoPrime.PrimeTestBounds.MillerRabin.UniformPrincipalUpperRows
import all PseudoPrime.PrimeTestBounds.MillerRabin.UniformPrincipalUpperRows

/-! # Principal upper bound at 72 on (691, 829] -/

namespace PseudoPrime.PrimeTestBounds.MillerRabin

/-- Logarithm, coordinate, root and exponential inputs for the local weight check. -/
private def rows : List (UpperRow 1000000 100000000) :=
  [⟨72, 701, 3, 2275840, 2275843, 377089, 377093, 26476404, 1458034064, 165⟩,
    ⟨72, 709, 3, 2287188, 2287191, 364833, 364837, 26627053, 1440273457, 141⟩,
    ⟨72, 719, 3, 2301194, 2301197, 349707, 349711, 26814175, 1418651818, 115⟩,
    ⟨72, 727, 3, 2312259, 2312262, 337757, 337761, 26962937, 1401799822, 97⟩,
    ⟨72, 729, 3, 2315006, 2315009, 334790, 334794, 27000000, 1397646845, 93⟩,
    ⟨72, 733, 3, 2320478, 2320481, 328880, 328884, 27073972, 1389411113, 86⟩,
    ⟨72, 739, 3, 2328630, 2328633, 320076, 320080, 27184554, 1377232426, 75⟩,
    ⟨72, 743, 3, 2334028, 2334031, 314246, 314250, 27258026, 1369226522, 69⟩,
    ⟨72, 751, 3, 2344738, 2344741, 302679, 302683, 27404379, 1353479923, 58⟩,
    ⟨72, 757, 3, 2352696, 2352699, 294085, 294089, 27513632, 1341897956, 50⟩,
    ⟨72, 761, 3, 2357966, 2357969, 288393, 288397, 27586228, 1334281571, 46⟩,
    ⟨72, 769, 3, 2368423, 2368426, 277099, 277104, 27730849, 1319296970, 38⟩,
    ⟨72, 773, 3, 2373611, 2373614, 271496, 271501, 27802877, 1311925621, 34⟩,
    ⟨72, 787, 3, 2391561, 2391564, 252110, 252115, 28053520, 1286737568, 24⟩,
    ⟨72, 797, 3, 2404187, 2404190, 238474, 238479, 28231188, 1269310701, 18⟩,
    ⟨72, 809, 3, 2419131, 2419134, 222335, 222339, 28442925, 1248989716, 13⟩,
    ⟨72, 811, 3, 2421600, 2421603, 219668, 219672, 28478061, 1245663099, 13⟩,
    ⟨72, 821, 4, 2433855, 2433858, 206433, 206437, 28653097, 1229285366, 9⟩,
    ⟨72, 823, 4, 2436289, 2436292, 203804, 203808, 28687976, 1226057820, 9⟩,
    ⟨72, 827, 4, 2441137, 2441140, 198568, 198573, 28757607, 1219654958, 8⟩,
    ⟨72, 829, 4, 2443553, 2443556, 195959, 195963, 28792360, 1216477025, 7⟩]

/-- The principal sum at 72 on (691, 829] is at most the rational sum of
the checked logarithm and weight products. Only the left interval includes a shared endpoint. -/
public theorem uniform_segment72_7 :
    principalSegment 72 691 829 ≤ ((7198644997327 / 100000000000000000 : ℚ) : ℝ) := by
  exact
    principal_segment_of_keys (by decide) (by decide) rows (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel)

end PseudoPrime.PrimeTestBounds.MillerRabin
