/-
Copyright (c) 2026 Mizar. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mizar
-/

module

public import PseudoPrime.PrimeTestBounds.MillerRabin.QuarterPrincipalEulerUpper

/-! # Principal upper bound at 141 on (1399, 1567] -/

namespace PseudoPrime.PrimeTestBounds.MillerRabin

/-- Logarithm, coordinate, root and exponential inputs for the local weight check. -/
private noncomputable def rows : List (UpperRow 1000 1000000) :=
  [⟨141, 1409, 3, 2300, 2303, 347, 351, 37536, 1414816722, 1⟩,
    ⟨141, 1423, 3, 2310, 2313, 336, 341, 37722, 1399339021, 1⟩,
    ⟨141, 1427, 3, 2313, 2316, 333, 337, 37775, 1395147295, 1⟩,
    ⟨141, 1429, 3, 2314, 2317, 332, 336, 37802, 1393752846, 1⟩,
    ⟨141, 1433, 3, 2317, 2320, 329, 333, 37854, 1389577852, 1⟩,
    ⟨141, 1439, 3, 2321, 2324, 325, 329, 37934, 1384030643, 1⟩,
    ⟨141, 1447, 3, 2327, 2330, 318, 322, 38039, 1374376259, 1⟩,
    ⟨141, 1451, 3, 2330, 2333, 315, 319, 38091, 1370259308, 1⟩,
    ⟨141, 1453, 3, 2331, 2334, 314, 318, 38118, 1368889734, 1⟩,
    ⟨141, 1459, 3, 2335, 2338, 309, 314, 38196, 1362062368, 1⟩,
    ⟨141, 1471, 3, 2343, 2346, 301, 305, 38353, 1351209338, 1⟩,
    ⟨141, 1481, 3, 2350, 2353, 293, 297, 38483, 1340442787, 1⟩,
    ⟨141, 1483, 3, 2352, 2355, 291, 295, 38509, 1337764582, 1⟩,
    ⟨141, 1487, 3, 2354, 2357, 289, 293, 38561, 1335091726, 1⟩,
    ⟨141, 1489, 3, 2356, 2359, 287, 291, 38587, 1332424210, 1⟩,
    ⟨141, 1493, 3, 2358, 2361, 285, 289, 38639, 1329762026, 1⟩,
    ⟨141, 1499, 3, 2362, 2365, 280, 285, 38716, 1323129808, 1⟩,
    ⟨141, 1511, 3, 2370, 2373, 272, 276, 38871, 1312586997, 1⟩,
    ⟨141, 1523, 3, 2378, 2381, 263, 267, 39025, 1300826715, 1⟩,
    ⟨141, 1531, 3, 2383, 2386, 258, 262, 39127, 1294338817, 1⟩,
    ⟨141, 1543, 3, 2391, 2394, 249, 253, 39281, 1282742030, 1⟩,
    ⟨141, 1549, 3, 2395, 2398, 245, 249, 39357, 1277621310, 1⟩,
    ⟨141, 1553, 3, 2398, 2401, 241, 246, 39408, 1272521033, 1⟩,
    ⟨141, 1559, 3, 2402, 2405, 237, 241, 39484, 1267441116, 1⟩,
    ⟨141, 1567, 3, 2407, 2410, 232, 236, 39585, 1261119726, 1⟩]

/-- The principal sum at 141 on (1399, 1567] is at most the rational sum of
the checked logarithm and weight products. Only the left interval includes a shared endpoint. -/
public theorem quarter_segment141_10 :
    principalSegment 141 1399 1567 ≤ ((1825562117876957773 / 10000000000000000000000 : ℚ) : ℝ) := by
  exact
    principalSegment_euler_le (by decide) (by decide) rows (by decide +kernel) (by decide +kernel)
      (by decide +kernel)

end PseudoPrime.PrimeTestBounds.MillerRabin
