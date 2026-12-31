/-
Copyright (c) 2026 Mizar. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mizar
-/

module

public import PseudoPrime.PrimeTestBounds.MillerRabin.UniformPrincipalUpperRows
import all PseudoPrime.PrimeTestBounds.MillerRabin.UniformPrincipalUpperRows

/-! # Principal upper bound at 72 on (571, 691] -/

namespace PseudoPrime.PrimeTestBounds.MillerRabin

/-- Logarithm, coordinate, root and exponential inputs for the local weight check. -/
private def rows : List (UpperRow 1000000 100000000) :=
  [⟨72, 577, 3, 2081175, 2081178, 587327, 587331, 24020824, 1799172789, 1348⟩,
    ⟨72, 587, 3, 2098357, 2098360, 568771, 568775, 24228082, 1766095181, 1160⟩,
    ⟨72, 593, 3, 2108527, 2108530, 557787, 557791, 24351591, 1746802542, 1058⟩,
    ⟨72, 599, 3, 2118594, 2118597, 546915, 546919, 24474476, 1727914167, 965⟩,
    ⟨72, 601, 3, 2121927, 2121930, 543315, 543319, 24515301, 1721704860, 935⟩,
    ⟨72, 607, 3, 2131861, 2131864, 532586, 532591, 24637369, 1703331428, 851⟩,
    ⟨72, 613, 3, 2141697, 2141700, 521964, 521968, 24758836, 1685334393, 774⟩,
    ⟨72, 617, 3, 2148201, 2148204, 514939, 514943, 24839484, 1673536408, 726⟩,
    ⟨72, 619, 3, 2151438, 2151441, 511443, 511447, 24879710, 1667695941, 703⟩,
    ⟨72, 625, 3, 2161084, 2161087, 501026, 501030, 25000000, 1650413722, 638⟩,
    ⟨72, 631, 3, 2170638, 2170641, 490707, 490711, 25119713, 1633470672, 578⟩,
    ⟨72, 641, 3, 2186362, 2186365, 473725, 473730, 25317977, 1605965281, 489⟩,
    ⟨72, 643, 3, 2189477, 2189480, 470361, 470365, 25357444, 1600571892, 473⟩,
    ⟨72, 647, 3, 2195679, 2195682, 463663, 463667, 25436194, 1589887084, 442⟩,
    ⟨72, 653, 3, 2204910, 2204913, 453693, 453698, 25553864, 1574114667, 399⟩,
    ⟨72, 659, 3, 2214056, 2214059, 443816, 443820, 25670995, 1558643663, 359⟩,
    ⟨72, 661, 3, 2217086, 2217089, 440543, 440548, 25709920, 1553550564, 347⟩,
    ⟨72, 673, 3, 2235078, 2235081, 421112, 421116, 25942243, 1523654914, 280⟩,
    ⟨72, 677, 3, 2241004, 2241007, 414712, 414716, 26019223, 1513934659, 260⟩,
    ⟨72, 683, 3, 2249827, 2249830, 405183, 405187, 26134268, 1499576891, 233⟩,
    ⟨72, 691, 3, 2261472, 2261475, 392607, 392611, 26286878, 1480836302, 200⟩]

/-- The principal sum at 72 on (571, 691] is at most the rational sum of
the checked logarithm and weight products. Only the left interval includes a shared endpoint. -/
public theorem uniform_segment72_6 :
    principalSegment 72 571 691 ≤ ((3273152806583 / 4000000000000000 : ℚ) : ℝ) := by
  exact
    principal_segment_of_keys (by decide) (by decide) rows (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel)

end PseudoPrime.PrimeTestBounds.MillerRabin
