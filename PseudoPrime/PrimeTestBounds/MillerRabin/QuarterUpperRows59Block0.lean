/-
Copyright (c) 2026 Mizar. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mizar
-/

module

public import PseudoPrime.PrimeTestBounds.MillerRabin.UniformPrincipalUpperRows
import all PseudoPrime.PrimeTestBounds.MillerRabin.UniformPrincipalUpperRows

/-! # Principal upper bound at 59 on (0, 59] -/

namespace PseudoPrime.PrimeTestBounds.MillerRabin

/-- Logarithm, coordinate, root and exponential inputs for the local weight check. -/
private noncomputable def rows : List (UpperRow 1000 1000000) :=
  [⟨59, 2, 5, 3383, 3386, 6488, 6492, 1414, 657207632618, 103410⟩,
    ⟨59, 3, 4, 2977, 2980, 6050, 6054, 1732, 424113030016, 92258⟩,
    ⟨59, 4, 4, 2690, 2693, 5740, 5744, 2000, 311064410943, 83755⟩,
    ⟨59, 5, 4, 2467, 2470, 5499, 5503, 2236, 244447362608, 76942⟩,
    ⟨59, 7, 3, 2130, 2133, 5135, 5139, 2645, 169864319843, 66479⟩,
    ⟨59, 8, 3, 1997, 2000, 4991, 4995, 2828, 147083433382, 62295⟩,
    ⟨59, 9, 3, 1879, 1882, 4864, 4868, 3000, 129541332465, 58620⟩,
    ⟨59, 11, 2, 1678, 1681, 4647, 4651, 3316, 104271700760, 52453⟩,
    ⟨59, 13, 2, 1511, 1514, 4466, 4471, 3605, 87007994030, 47466⟩,
    ⟨59, 16, 2, 1303, 1306, 4242, 4246, 4000, 69546806434, 41342⟩,
    ⟨59, 17, 2, 1243, 1246, 4177, 4181, 4123, 65170049493, 39624⟩,
    ⟨59, 19, 2, 1132, 1135, 4057, 4061, 4358, 57800648751, 36540⟩,
    ⟨59, 23, 1, 941, 944, 3851, 3855, 4795, 47040079782, 31455⟩,
    ⟨59, 25, 1, 857, 860, 3760, 3764, 5000, 42948425964, 29320⟩,
    ⟨59, 27, 1, 780, 783, 3677, 3681, 5196, 39527633103, 27421⟩,
    ⟨59, 29, 1, 709, 712, 3600, 3604, 5385, 36598234435, 25710⟩,
    ⟨59, 31, 1, 642, 645, 3528, 3532, 5567, 34055787866, 24161⟩,
    ⟨59, 32, 1, 610, 613, 3493, 3498, 5656, 32884453217, 23465⟩,
    ⟨59, 37, 1, 465, 468, 3337, 3341, 6082, 28134596171, 20273⟩,
    ⟨59, 41, 1, 362, 365, 3225, 3230, 6403, 25153574142, 18191⟩,
    ⟨59, 43, 0, 315, 318, 3175, 3179, 6557, 23926819856, 17246⟩,
    ⟨59, 47, 0, 226, 229, 3079, 3083, 6855, 21736654858, 15578⟩,
    ⟨59, 49, 0, 184, 187, 3033, 3037, 7000, 20759417501, 14816⟩,
    ⟨59, 53, 0, 106, 109, 2949, 2953, 7280, 19086857311, 13467⟩,
    ⟨59, 59, 0, (-1), 1, 2833, 2837, 7681, 16996373528, 11732⟩]

/-- The principal sum at 59 on (0, 59] is at most the rational sum of
the checked logarithm and weight products. Only the left interval includes a shared endpoint. -/
public theorem quarter_segment59_0 :
    principalSegment 59 0 59 ≤ ((4613456637433 / 2500000000000 : ℚ) : ℝ) := by
  exact
    principal_segment_of_keys (by decide) (by decide) rows (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel)

end PseudoPrime.PrimeTestBounds.MillerRabin
