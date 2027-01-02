/-
Copyright (c) 2026 Mizar. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mizar
-/

module

public import PseudoPrime.PrimeTestBounds.MillerRabin.QuarterPrincipalEulerUpper

/-! # Principal upper bound at 141 on (1217, 1399] -/

namespace PseudoPrime.PrimeTestBounds.MillerRabin

/-- Logarithm, coordinate, root and exponential inputs for the local weight check. -/
private noncomputable def rows : List (UpperRow 1000 1000000) :=
  [⟨141, 1223, 3, 2159, 2162, 500, 504, 34971, 1648721267, 5⟩,
    ⟨141, 1229, 3, 2164, 2167, 494, 498, 35057, 1638858557, 5⟩,
    ⟨141, 1231, 3, 2165, 2168, 493, 497, 35085, 1637220518, 5⟩,
    ⟨141, 1237, 3, 2170, 2173, 488, 492, 35171, 1629054846, 5⟩,
    ⟨141, 1249, 3, 2180, 2183, 477, 481, 35341, 1611233440, 4⟩,
    ⟨141, 1259, 3, 2188, 2191, 468, 472, 35482, 1596797399, 4⟩,
    ⟨141, 1277, 3, 2202, 2205, 453, 457, 35735, 1573024182, 3⟩,
    ⟨141, 1279, 3, 2204, 2207, 451, 455, 35763, 1569881278, 3⟩,
    ⟨141, 1283, 3, 2207, 2210, 448, 452, 35818, 1565178691, 3⟩,
    ⟨141, 1289, 3, 2211, 2214, 443, 448, 35902, 1557372330, 3⟩,
    ⟨141, 1291, 3, 2213, 2216, 441, 445, 35930, 1554260698, 3⟩,
    ⟨141, 1297, 3, 2218, 2221, 436, 440, 36013, 1546508790, 3⟩,
    ⟨141, 1301, 3, 2221, 2224, 433, 437, 36069, 1541876217, 3⟩,
    ⟨141, 1303, 3, 2222, 2225, 432, 436, 36097, 1540335113, 3⟩,
    ⟨141, 1307, 3, 2225, 2228, 428, 432, 36152, 1534186077, 3⟩,
    ⟨141, 1319, 3, 2234, 2237, 419, 423, 36318, 1520440350, 3⟩,
    ⟨141, 1321, 3, 2236, 2239, 416, 421, 36345, 1515885867, 3⟩,
    ⟨141, 1327, 3, 2240, 2243, 412, 416, 36428, 1509834431, 2⟩,
    ⟨141, 1331, 3, 2243, 2246, 409, 413, 36482, 1505311717, 2⟩,
    ⟨141, 1361, 3, 2266, 2269, 384, 388, 36891, 1468145438, 2⟩,
    ⟨141, 1367, 3, 2270, 2273, 380, 384, 36972, 1462284585, 2⟩,
    ⟨141, 1369, 3, 2272, 2275, 378, 382, 37000, 1459362939, 2⟩,
    ⟨141, 1373, 3, 2274, 2277, 375, 380, 37054, 1454991411, 2⟩,
    ⟨141, 1381, 3, 2280, 2283, 369, 373, 37161, 1446287600, 2⟩,
    ⟨141, 1399, 3, 2293, 2296, 355, 359, 37403, 1426180651, 1⟩]

/-- The principal sum at 141 on (1217, 1399] is at most the rational sum of
the checked logarithm and weight products. Only the left interval includes a shared endpoint. -/
public theorem quarter_segment141_9 :
    principalSegment 141 1217 1399 ≤ ((1318323621956428581 / 2500000000000000000000 : ℚ) : ℝ) := by
  exact
    principalSegment_euler_le (by decide) (by decide) rows (by decide +kernel) (by decide +kernel)
      (by decide +kernel)

end PseudoPrime.PrimeTestBounds.MillerRabin
