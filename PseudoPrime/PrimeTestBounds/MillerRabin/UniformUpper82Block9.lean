/-
Copyright (c) 2026 Mizar. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mizar
-/

module

public import PseudoPrime.PrimeTestBounds.MillerRabin.UniformPrincipalUpperRows
import all PseudoPrime.PrimeTestBounds.MillerRabin.UniformPrincipalUpperRows

/-! # Principal upper bound at 82 on (971, 1097] -/

namespace PseudoPrime.PrimeTestBounds.MillerRabin

/-- Logarithm, coordinate, root and exponential inputs for the local weight check. -/
private def rows : List (UpperRow 1000000 100000000) :=
  [⟨82, 977, 4, 2477766, 2477769, 159009, 159013, 31256999, 1172348496, 3⟩,
    ⟨82, 983, 4, 2483888, 2483891, 152397, 152401, 31352830, 1164622496, 2⟩,
    ⟨82, 991, 4, 2491994, 2491997, 143643, 143647, 31480152, 1154471885, 2⟩,
    ⟨82, 997, 4, 2498030, 2498033, 137124, 137128, 31575306, 1146970361, 2⟩,
    ⟨82, 1009, 4, 2509994, 2509997, 124203, 124207, 31764760, 1132245691, 1⟩,
    ⟨82, 1013, 4, 2513951, 2513954, 119929, 119933, 31827660, 1127416800, 1⟩,
    ⟨82, 1019, 4, 2519856, 2519859, 113552, 113556, 31921779, 1120250138, 1⟩,
    ⟨82, 1021, 4, 2521817, 2521820, 111434, 111438, 31953090, 1117879959, 1⟩,
    ⟨82, 1024, 4, 2524751, 2524754, 108265, 108269, 32000000, 1114343005, 1⟩,
    ⟨82, 1031, 4, 2531564, 2531567, 100907, 100911, 32109188, 1106173760, 1⟩,
    ⟨82, 1033, 4, 2533502, 2533505, 98814, 98818, 32140317, 1103860960, 1⟩,
    ⟨82, 1039, 4, 2539293, 2539296, 92560, 92564, 32233522, 1096978955, 1⟩,
    ⟨82, 1049, 4, 2548872, 2548875, 82215, 82219, 32388269, 1085689206, 1⟩,
    ⟨82, 1051, 4, 2550777, 2550780, 80157, 80161, 32419130, 1083457155, 1⟩,
    ⟨82, 1061, 4, 2560246, 2560249, 69931, 69935, 32572994, 1072434178, 1⟩,
    ⟨82, 1063, 4, 2562130, 2562133, 67896, 67900, 32603680, 1070253995, 1⟩,
    ⟨82, 1069, 4, 2567758, 2567761, 61818, 61822, 32695565, 1063768719, 1⟩,
    ⟨82, 1087, 4, 2584456, 2584459, 43784, 43788, 32969683, 1044756662, 1⟩,
    ⟨82, 1091, 4, 2588129, 2588132, 39817, 39821, 33030289, 1040620320, 1⟩,
    ⟨82, 1093, 4, 2589961, 2589964, 37838, 37843, 33060550, 1038562970, 1⟩,
    ⟨82, 1097, 4, 2593614, 2593617, 33893, 33897, 33120990, 1034473910, 1⟩]

/-- The principal sum at 82 on (971, 1097] is at most the rational sum of
the checked logarithm and weight products. Only the left interval includes a shared endpoint. -/
public theorem uniform_segment82_9 :
    principalSegment 82 971 1097 ≤ ((174058232831 / 100000000000000000 : ℚ) : ℝ) := by
  exact
    principal_segment_of_keys (by decide) (by decide) rows (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel)

end PseudoPrime.PrimeTestBounds.MillerRabin
