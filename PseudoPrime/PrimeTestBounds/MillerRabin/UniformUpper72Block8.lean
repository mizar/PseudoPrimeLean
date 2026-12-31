/-
Copyright (c) 2026 Mizar. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mizar
-/

module

public import PseudoPrime.PrimeTestBounds.MillerRabin.UniformPrincipalUpperRows
import all PseudoPrime.PrimeTestBounds.MillerRabin.UniformPrincipalUpperRows

/-! # Principal upper bound at 72 on (829, 971] -/

namespace PseudoPrime.PrimeTestBounds.MillerRabin

/-- Logarithm, coordinate, root and exponential inputs for the local weight check. -/
private def rows : List (UpperRow 1000000 100000000) :=
  [⟨72, 839, 4, 2455543, 2455546, 183010, 183014, 28965496, 1200826413, 5⟩,
    ⟨72, 841, 4, 2457924, 2457927, 180438, 180443, 29000000, 1197741855, 5⟩,
    ⟨72, 853, 4, 2472092, 2472095, 165137, 165141, 29206163, 1179554704, 3⟩,
    ⟨72, 857, 4, 2476770, 2476773, 160085, 160089, 29274562, 1173610621, 3⟩,
    ⟨72, 859, 4, 2479101, 2479104, 157567, 157571, 29308701, 1170659187, 3⟩,
    ⟨72, 863, 4, 2483747, 2483750, 152550, 152554, 29376861, 1164800698, 3⟩,
    ⟨72, 877, 4, 2499839, 2499842, 135170, 135174, 29614185, 1144731370, 2⟩,
    ⟨72, 881, 4, 2504390, 2504393, 130255, 130259, 29681644, 1139118819, 1⟩,
    ⟨72, 883, 4, 2506658, 2506661, 127806, 127810, 29715315, 1136332531, 1⟩,
    ⟨72, 887, 4, 2511177, 2511180, 122925, 122929, 29782545, 1130799604, 1⟩,
    ⟨72, 907, 4, 2533475, 2533478, 98843, 98847, 30116440, 1103892973, 1⟩,
    ⟨72, 911, 4, 2537875, 2537878, 94091, 94095, 30182776, 1098659717, 1⟩,
    ⟨72, 919, 4, 2546619, 2546622, 84648, 84652, 30315012, 1088333903, 1⟩,
    ⟨72, 929, 4, 2557441, 2557444, 72960, 72964, 30479501, 1075687506, 1⟩,
    ⟨72, 937, 4, 2566016, 2566019, 63699, 63703, 30610455, 1065771551, 1⟩,
    ⟨72, 941, 4, 2570276, 2570279, 59098, 59102, 30675723, 1060879200, 1⟩,
    ⟨72, 947, 4, 2576631, 2576634, 52235, 52239, 30773365, 1053623313, 1⟩,
    ⟨72, 953, 4, 2582947, 2582950, 45414, 45418, 30870698, 1046461003, 1⟩,
    ⟨72, 961, 4, 2591307, 2591310, 36385, 36389, 31000000, 1037055035, 1⟩,
    ⟨72, 967, 4, 2597531, 2597534, 29663, 29667, 31096623, 1030107328, 1⟩,
    ⟨72, 971, 4, 2601659, 2601662, 25205, 25209, 31160872, 1025525330, 1⟩]

/-- The principal sum at 72 on (829, 971] is at most the rational sum of
the checked logarithm and weight products. Only the left interval includes a shared endpoint. -/
public theorem uniform_segment72_8 :
    principalSegment 72 829 971 ≤ ((14833065663 / 6250000000000000 : ℚ) : ℝ) := by
  exact
    principal_segment_of_keys (by decide) (by decide) rows (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel)

end PseudoPrime.PrimeTestBounds.MillerRabin
