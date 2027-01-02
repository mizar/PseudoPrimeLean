/-
Copyright (c) 2026 Mizar. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mizar
-/

module

public import PseudoPrime.PrimeTestBounds.MillerRabin.UniformPrincipalUpperRows
import all PseudoPrime.PrimeTestBounds.MillerRabin.UniformPrincipalUpperRows

/-! # Principal upper bound at 58 on (0, 59] -/

namespace PseudoPrime.PrimeTestBounds.MillerRabin

/-- Logarithm, coordinate, root and exponential inputs for the local weight check. -/
private noncomputable def rows : List (UpperRow 1000 1000000) :=
  [⟨58, 2, 5, 3366, 3369, 6470, 6474, 1414, 645483726930, 103836⟩,
    ⟨58, 3, 4, 2960, 2963, 6031, 6036, 1732, 416130952307, 92638⟩,
    ⟨58, 4, 4, 2673, 2676, 5721, 5726, 2000, 305209980349, 84033⟩,
    ⟨58, 5, 4, 2450, 2453, 5481, 5485, 2236, 240086674010, 77066⟩,
    ⟨58, 7, 3, 2113, 2116, 5117, 5121, 2645, 166834115743, 66510⟩,
    ⟨58, 8, 3, 1980, 1983, 4973, 4977, 2828, 144459616776, 62292⟩,
    ⟨58, 9, 3, 1862, 1865, 4845, 4850, 3000, 127103281974, 58648⟩,
    ⟨58, 11, 2, 1661, 1664, 4628, 4633, 3316, 102309240855, 52433⟩,
    ⟨58, 13, 2, 1494, 1497, 4448, 4452, 3605, 85455861236, 47310⟩,
    ⟨58, 16, 2, 1286, 1289, 4223, 4228, 4000, 68237891178, 41249⟩,
    ⟨58, 17, 2, 1226, 1229, 4159, 4163, 4123, 64007483081, 39483⟩,
    ⟨58, 19, 2, 1115, 1118, 4039, 4043, 4358, 56769544846, 36387⟩,
    ⟨58, 23, 1, 923, 926, 3831, 3836, 4795, 46108623792, 31307⟩,
    ⟨58, 25, 1, 840, 843, 3742, 3746, 5000, 42182270380, 29145⟩,
    ⟨58, 27, 1, 763, 766, 3659, 3663, 5196, 38822500932, 27243⟩,
    ⟨58, 29, 1, 692, 695, 3582, 3586, 5385, 35945359711, 25530⟩,
    ⟨58, 31, 1, 625, 628, 3510, 3514, 5567, 33448267768, 23980⟩,
    ⟨58, 32, 1, 593, 596, 3475, 3479, 5656, 32297828521, 23250⟩,
    ⟨58, 37, 1, 448, 451, 3318, 3323, 6082, 27605085128, 20112⟩,
    ⟨58, 41, 1, 345, 348, 3207, 3211, 6403, 24704860343, 17983⟩,
    ⟨58, 43, 0, 298, 301, 3156, 3161, 6557, 23476501846, 17085⟩,
    ⟨58, 47, 0, 209, 212, 3060, 3064, 6855, 21327557150, 15393⟩,
    ⟨58, 49, 0, 167, 170, 3015, 3019, 7000, 20389090927, 14644⟩,
    ⟨58, 53, 0, 89, 92, 2931, 2935, 7280, 18746367480, 13299⟩,
    ⟨58, 59, 0, 16, 19, 2814, 2818, 7681, 16676490939, 11562⟩]

/-- The principal sum at 58 on (0, 59] is at most the rational sum of
the checked logarithm and weight products. Only the left interval includes a shared endpoint. -/
public theorem quarter_segment58_0 :
    principalSegment 58 0 59 ≤ ((919264847981233 / 500000000000000 : ℚ) : ℝ) := by
  exact
    principal_segment_of_keys (by decide) (by decide) rows (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel)

end PseudoPrime.PrimeTestBounds.MillerRabin
