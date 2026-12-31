/-
Copyright (c) 2026 Mizar. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mizar
-/

module

public import PseudoPrime.PrimeTestBounds.MillerRabin.UniformPrincipalUpperRows
import all PseudoPrime.PrimeTestBounds.MillerRabin.UniformPrincipalUpperRows

/-! # Principal upper bound at 66 on (691, 829] -/

namespace PseudoPrime.PrimeTestBounds.MillerRabin

/-- Logarithm, coordinate, root and exponential inputs for the local weight check. -/
private def rows : List (UpperRow 1000000 100000000) :=
  [⟨66, 701, 3, 2362852, 2362855, 283116, 283120, 26476404, 1327259110, 44⟩,
    ⟨66, 709, 3, 2374199, 2374202, 270861, 270866, 26627053, 1311092812, 35⟩,
    ⟨66, 719, 3, 2388205, 2388208, 255735, 255739, 26814175, 1291410457, 27⟩,
    ⟨66, 727, 3, 2399270, 2399273, 243785, 243789, 26962937, 1276069944, 21⟩,
    ⟨66, 729, 3, 2402017, 2402020, 240818, 240822, 27000000, 1272289454, 20⟩,
    ⟨66, 733, 3, 2407489, 2407492, 234908, 234912, 27073972, 1264792399, 18⟩,
    ⟨66, 739, 3, 2415642, 2415645, 226103, 226107, 27184554, 1253704787, 15⟩,
    ⟨66, 743, 3, 2421040, 2421043, 220273, 220277, 27258026, 1246416953, 13⟩,
    ⟨66, 751, 4, 2431749, 2431752, 208707, 208712, 27404379, 1232083941, 10⟩,
    ⟨66, 757, 4, 2439707, 2439710, 200113, 200117, 27513632, 1221540782, 8⟩,
    ⟨66, 761, 4, 2444977, 2444980, 194421, 194425, 27586228, 1214607521, 7⟩,
    ⟨66, 769, 4, 2455435, 2455438, 183126, 183131, 27730849, 1200965717, 6⟩,
    ⟨66, 773, 4, 2460623, 2460626, 177523, 177528, 27802877, 1194255523, 5⟩,
    ⟨66, 787, 4, 2478572, 2478575, 158139, 158143, 28053520, 1171328995, 3⟩,
    ⟨66, 797, 4, 2491198, 2491201, 144502, 144507, 28231188, 1155464004, 2⟩,
    ⟨66, 809, 4, 2506143, 2506146, 128362, 128366, 28442925, 1136964507, 1⟩,
    ⟨66, 811, 4, 2508612, 2508615, 125695, 125700, 28478061, 1133936262, 1⟩,
    ⟨66, 821, 4, 2520867, 2520870, 112460, 112464, 28653097, 1119027491, 1⟩,
    ⟨66, 823, 4, 2523300, 2523303, 109832, 109836, 28687976, 1116090550, 1⟩,
    ⟨66, 827, 4, 2528148, 2528151, 104596, 104601, 28757607, 1110261971, 1⟩,
    ⟨66, 829, 4, 2530564, 2530567, 101987, 101991, 28792360, 1107369073, 1⟩]

/-- The principal sum at 66 on (691, 829] is at most the rational sum of
the checked logarithm and weight products. Only the left interval includes a shared endpoint. -/
public theorem uniform_segment66_7 :
    principalSegment 66 691 829 ≤ ((736094845977 / 50000000000000000 : ℚ) : ℝ) := by
  exact
    principal_segment_of_keys (by decide) (by decide) rows (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel)

end PseudoPrime.PrimeTestBounds.MillerRabin
