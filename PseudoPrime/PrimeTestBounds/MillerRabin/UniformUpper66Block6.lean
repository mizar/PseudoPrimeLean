/-
Copyright (c) 2026 Mizar. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mizar
-/

module

public import PseudoPrime.PrimeTestBounds.MillerRabin.UniformPrincipalUpperRows
import all PseudoPrime.PrimeTestBounds.MillerRabin.UniformPrincipalUpperRows

/-! # Principal upper bound at 66 on (571, 691] -/

namespace PseudoPrime.PrimeTestBounds.MillerRabin

/-- Logarithm, coordinate, root and exponential inputs for the local weight check. -/
private def rows : List (UpperRow 1000000 100000000) :=
  [⟨66, 577, 3, 2168186, 2168189, 493355, 493360, 24020824, 1637801834, 620⟩,
    ⟨66, 587, 3, 2185369, 2185372, 474798, 474802, 24228082, 1607689408, 517⟩,
    ⟨66, 593, 3, 2195538, 2195541, 463815, 463819, 24351591, 1590128767, 462⟩,
    ⟨66, 599, 3, 2205605, 2205608, 452943, 452947, 24474476, 1572934520, 413⟩,
    ⟨66, 601, 3, 2208939, 2208942, 449342, 449346, 24515301, 1567280572, 398⟩,
    ⟨66, 607, 3, 2218873, 2218876, 438613, 438618, 24637369, 1550555101, 355⟩,
    ⟨66, 613, 3, 2228709, 2228712, 427991, 427995, 24758836, 1534172269, 316⟩,
    ⟨66, 617, 3, 2235213, 2235216, 420966, 420970, 24839484, 1523432477, 292⟩,
    ⟨66, 619, 3, 2238449, 2238452, 417471, 417476, 24879710, 1518117373, 280⟩,
    ⟨66, 625, 3, 2248095, 2248098, 407054, 407058, 25000000, 1502385227, 248⟩,
    ⟨66, 631, 3, 2257650, 2257653, 396734, 396738, 25119713, 1486960341, 220⟩,
    ⟨66, 641, 3, 2273373, 2273376, 379753, 379758, 25317977, 1461923444, 178⟩,
    ⟨66, 643, 3, 2276488, 2276491, 376389, 376393, 25357444, 1457013798, 171⟩,
    ⟨66, 647, 3, 2282690, 2282693, 369691, 369695, 25436194, 1447287330, 157⟩,
    ⟨66, 653, 3, 2291921, 2291924, 359722, 359726, 25553864, 1432931000, 138⟩,
    ⟨66, 659, 3, 2301067, 2301070, 349844, 349848, 25670995, 1418846188, 120⟩,
    ⟨66, 661, 3, 2304098, 2304101, 346570, 346575, 25709920, 1414208482, 115⟩,
    ⟨66, 673, 3, 2322089, 2322092, 327140, 327144, 25942243, 1386995639, 87⟩,
    ⟨66, 677, 3, 2328015, 2328018, 320740, 320744, 26019223, 1378147212, 79⟩,
    ⟨66, 683, 3, 2336839, 2336842, 311210, 311214, 26134268, 1365075854, 69⟩,
    ⟨66, 691, 3, 2348484, 2348487, 298634, 298638, 26286878, 1348016156, 56⟩]

/-- The principal sum at 66 on (571, 691] is at most the rational sum of
the checked logarithm and weight products. Only the left interval includes a shared endpoint. -/
public theorem uniform_segment66_6 :
    principalSegment 66 571 691 ≤ ((16381300112053 / 50000000000000000 : ℚ) : ℝ) := by
  exact
    principal_segment_of_keys (by decide) (by decide) rows (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel)

end PseudoPrime.PrimeTestBounds.MillerRabin
