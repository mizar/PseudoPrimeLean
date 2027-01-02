/-
Copyright (c) 2026 Mizar. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mizar
-/

module

public import PseudoPrime.PrimeTestBounds.MillerRabin.QuarterPrincipalEulerUpper

/-! # Principal upper bound at 109 on (59, 157] -/

namespace PseudoPrime.PrimeTestBounds.MillerRabin

/-- Logarithm, coordinate, root and exponential inputs for the local weight check. -/
private noncomputable def rows : List (UpperRow 1000 1000000) :=
  [⟨109, 61, 1, 579, 582, 3460, 3464, 7810, 31816976498, 16727⟩,
    ⟨109, 64, 1, 531, 534, 3408, 3412, 8000, 30204774246, 15948⟩,
    ⟨109, 67, 1, 485, 488, 3358, 3363, 8185, 28731670023, 15244⟩,
    ⟨109, 71, 1, 427, 430, 3296, 3300, 8426, 27004404961, 14333⟩,
    ⟨109, 73, 1, 399, 402, 3265, 3270, 8544, 26180110976, 13930⟩,
    ⟨109, 79, 0, 320, 323, 3180, 3184, 8888, 24046753539, 12760⟩,
    ⟨109, 81, 0, 295, 298, 3153, 3157, 9000, 23406177879, 12406⟩,
    ⟨109, 83, 0, 271, 274, 3127, 3131, 9110, 22805460423, 12070⟩,
    ⟨109, 89, 0, 201, 204, 3052, 3056, 9433, 21157617359, 11130⟩,
    ⟨109, 97, 0, 115, 118, 2959, 2963, 9848, 19278683422, 10025⟩,
    ⟨109, 101, 0, 75, 78, 2916, 2920, 10049, 18467270431, 9533⟩,
    ⟨109, 103, 0, 55, 58, 2894, 2898, 10148, 18065426966, 9292⟩,
    ⟨109, 107, 0, 17, 20, 2853, 2857, 10344, 17339723046, 8844⟩,
    ⟨109, 109, 0, (-1), 1, 2833, 2837, 10440, 16996373528, 8631⟩,
    ⟨109, 113, 0, 35, 38, 2793, 2798, 10630, 16329936187, 8233⟩,
    ⟨109, 121, 0, 103, 106, 2720, 2724, 11000, 15180322234, 7485⟩,
    ⟨109, 125, 0, 135, 138, 2685, 2690, 11180, 14658201368, 7163⟩,
    ⟨109, 127, 0, 151, 154, 2668, 2672, 11269, 14411118101, 6990⟩,
    ⟨109, 128, 0, 159, 162, 2660, 2664, 11313, 14296289086, 6914⟩,
    ⟨109, 131, 0, 182, 185, 2635, 2639, 11445, 13943312450, 6684⟩,
    ⟨109, 137, 0, 227, 230, 2586, 2590, 11704, 13276559006, 6251⟩,
    ⟨109, 139, 0, 242, 245, 2570, 2574, 11789, 13065824430, 6113⟩,
    ⟨109, 149, 0, 311, 314, 2495, 2500, 12206, 12121733508, 5501⟩,
    ⟨109, 151, 0, 324, 327, 2481, 2486, 12288, 11953211644, 5388⟩,
    ⟨109, 157, 1, 363, 366, 2439, 2443, 12529, 11461573424, 5050⟩]

/-- The principal sum at 109 on (59, 157] is at most the rational sum of
the checked logarithm and weight products. Only the left interval includes a shared endpoint. -/
public theorem quarter_segment109_1 :
    principalSegment 109 59 157 ≤ ((583027543712660184451 / 625000000000000000000 : ℚ) : ℝ) := by
  exact
    principalSegment_euler_le (by decide) (by decide) rows (by decide +kernel) (by decide +kernel)
      (by decide +kernel)

end PseudoPrime.PrimeTestBounds.MillerRabin
