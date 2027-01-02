/-
Copyright (c) 2026 Mizar. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mizar
-/

module

public import PseudoPrime.PrimeTestBounds.MillerRabin.QuarterPrincipalEulerUpper

/-! # Principal upper bound at 141 on (59, 157] -/

namespace PseudoPrime.PrimeTestBounds.MillerRabin

/-- Logarithm, coordinate, root and exponential inputs for the local weight check. -/
private noncomputable def rows : List (UpperRow 1000 1000000) :=
  [⟨141, 61, 1, 836, 839, 3737, 3742, 7810, 41971885431, 18653⟩,
    ⟨141, 64, 1, 788, 791, 3686, 3690, 8000, 39884987485, 17867⟩,
    ⟨141, 67, 1, 743, 746, 3637, 3641, 8185, 37977732443, 17155⟩,
    ⟨141, 71, 1, 685, 688, 3574, 3579, 8426, 35658944017, 16287⟩,
    ⟨141, 73, 1, 657, 660, 3544, 3548, 8544, 34605062955, 15847⟩,
    ⟨141, 79, 1, 578, 581, 3459, 3463, 8888, 31785175422, 14692⟩,
    ⟨141, 81, 1, 553, 556, 3432, 3436, 9000, 30938457818, 14334⟩,
    ⟨141, 83, 1, 528, 531, 3405, 3409, 9110, 30114295708, 13986⟩,
    ⟨141, 89, 1, 459, 462, 3330, 3334, 9433, 27938341688, 13026⟩,
    ⟨141, 97, 1, 373, 376, 3237, 3242, 9848, 25457235355, 11905⟩,
    ⟨141, 101, 0, 332, 335, 3193, 3197, 10049, 24361402117, 11369⟩,
    ⟨141, 103, 0, 313, 316, 3173, 3177, 10148, 23879014036, 11131⟩,
    ⟨141, 107, 0, 274, 277, 3130, 3135, 10344, 22873979527, 10666⟩,
    ⟨141, 109, 0, 256, 259, 3111, 3115, 10440, 22443476647, 10431⟩,
    ⟨141, 113, 0, 220, 223, 3072, 3076, 10630, 21585029576, 10002⟩,
    ⟨141, 121, 0, 151, 154, 2998, 3002, 11000, 20045405982, 9215⟩,
    ⟨141, 125, 0, 119, 122, 2963, 2967, 11180, 19355952584, 8855⟩,
    ⟨141, 127, 0, 103, 106, 2946, 2950, 11269, 19029682546, 8682⟩,
    ⟨141, 128, 0, 95, 98, 2937, 2941, 11313, 18859183800, 8594⟩,
    ⟨141, 131, 0, 72, 75, 2912, 2916, 11445, 18393548890, 8346⟩,
    ⟨141, 137, 0, 27, 30, 2864, 2868, 11704, 17531512911, 7881⟩,
    ⟨141, 139, 0, 13, 16, 2849, 2853, 11789, 17270502687, 7737⟩,
    ⟨141, 149, 0, 54, 57, 2773, 2777, 12206, 16006581787, 7045⟩,
    ⟨141, 151, 0, 67, 70, 2759, 2763, 12288, 15784050990, 6919⟩,
    ⟨141, 157, 0, 106, 109, 2717, 2721, 12529, 15134849509, 6555⟩]

/-- The principal sum at 141 on (59, 157] is at most the rational sum of
the checked logarithm and weight products. Only the left interval includes a shared endpoint. -/
public theorem quarter_segment141_1 :
    principalSegment 141 59 157 ≤
      ((11085213327061416751633 / 10000000000000000000000 : ℚ) : ℝ) := by
  exact
    principalSegment_euler_le (by decide) (by decide) rows (by decide +kernel) (by decide +kernel)
      (by decide +kernel)

end PseudoPrime.PrimeTestBounds.MillerRabin
