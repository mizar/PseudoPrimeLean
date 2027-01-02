/-
Copyright (c) 2026 Mizar. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mizar
-/

module

public import PseudoPrime.PrimeTestBounds.MillerRabin.QuarterPrincipalEulerUpper

/-! # Principal upper bound at 184 on (59, 157] -/

namespace PseudoPrime.PrimeTestBounds.MillerRabin

/-- Logarithm, coordinate, root and exponential inputs for the local weight check. -/
private noncomputable def rows : List (UpperRow 1000 1000000) :=
  [⟨184, 61, 2, 1103, 1106, 4026, 4030, 7810, 56036317074, 20241⟩,
    ⟨184, 64, 2, 1055, 1058, 3974, 3978, 8000, 53196893387, 19506⟩,
    ⟨184, 67, 1, 1009, 1012, 3924, 3928, 8185, 50602450282, 18815⟩,
    ⟨184, 71, 1, 951, 954, 3862, 3866, 8426, 47560377051, 17959⟩,
    ⟨184, 73, 1, 923, 926, 3831, 3836, 8544, 46108623792, 17570⟩,
    ⟨184, 79, 1, 844, 847, 3746, 3750, 8888, 42351337374, 16418⟩,
    ⟨184, 81, 1, 819, 822, 3719, 3723, 9000, 41223150322, 16066⟩,
    ⟨184, 83, 1, 795, 798, 3693, 3697, 9110, 40165161866, 15729⟩,
    ⟨184, 89, 1, 725, 728, 3618, 3622, 9433, 37262967295, 14779⟩,
    ⟨184, 97, 1, 639, 642, 3525, 3529, 9848, 33953773597, 13641⟩,
    ⟨184, 101, 1, 598, 601, 3480, 3485, 10049, 32459722062, 13134⟩,
    ⟨184, 103, 1, 579, 582, 3460, 3464, 10148, 31816976498, 12873⟩,
    ⟨184, 107, 1, 541, 544, 3419, 3423, 10344, 30538860871, 12397⟩,
    ⟨184, 109, 1, 522, 525, 3398, 3402, 10440, 29904231723, 12164⟩,
    ⟨184, 113, 1, 486, 489, 3359, 3364, 10630, 28760416063, 11743⟩,
    ⟨184, 121, 1, 418, 421, 3286, 3290, 11000, 26735706639, 10923⟩,
    ⟨184, 125, 1, 385, 388, 3250, 3255, 11180, 25790339902, 10561⟩,
    ⟨184, 127, 1, 369, 372, 3233, 3237, 11269, 25355609797, 10366⟩,
    ⟨184, 128, 1, 361, 364, 3224, 3229, 11313, 25128433140, 10291⟩,
    ⟨184, 131, 0, 338, 341, 3200, 3204, 11445, 24532530189, 10022⟩,
    ⟨184, 137, 0, 293, 296, 3151, 3155, 11704, 23359412304, 9529⟩,
    ⟨184, 139, 0, 279, 282, 3136, 3140, 11789, 23011635963, 9377⟩,
    ⟨184, 149, 0, 209, 212, 3060, 3064, 12206, 21327557150, 8645⟩,
    ⟨184, 151, 0, 196, 199, 3046, 3050, 12288, 21031051729, 8511⟩,
    ⟨184, 157, 0, 157, 160, 3004, 3008, 12529, 20166039957, 8123⟩]

/-- The principal sum at 184 on (59, 157] is at most the rational sum of
the checked logarithm and weight products. Only the left interval includes a shared endpoint. -/
public theorem quarter_segment184_1 :
    principalSegment 184 59 157 ≤ ((1594723679057970981069 / 1250000000000000000000 : ℚ) : ℝ) := by
  exact
    principalSegment_euler_le (by decide) (by decide) rows (by decide +kernel) (by decide +kernel)
      (by decide +kernel)

end PseudoPrime.PrimeTestBounds.MillerRabin
