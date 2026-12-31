/-
Copyright (c) 2026 Mizar. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mizar
-/

module

public import PseudoPrime.PrimeTestBounds.MillerRabin.UniformPrincipalUpperRows
import all PseudoPrime.PrimeTestBounds.MillerRabin.UniformPrincipalUpperRows

/-! # Principal upper bound at 97 on (1097, 1259] -/

namespace PseudoPrime.PrimeTestBounds.MillerRabin

/-- Logarithm, coordinate, root and exponential inputs for the local weight check. -/
private def rows : List (UpperRow 1000000 100000000) :=
  [⟨97, 1103, 4, 2431077, 2431080, 209433, 209437, 33211443, 1232978760, 9⟩,
    ⟨97, 1109, 4, 2436502, 2436505, 203574, 203578, 33301651, 1225775858, 8⟩,
    ⟨97, 1117, 4, 2443689, 2443692, 195812, 195816, 33421549, 1216298216, 6⟩,
    ⟨97, 1123, 4, 2449046, 2449049, 190027, 190031, 33511192, 1209282245, 6⟩,
    ⟨97, 1129, 4, 2454375, 2454378, 184271, 184275, 33600595, 1202341610, 5⟩,
    ⟨97, 1151, 4, 2473674, 2473677, 163428, 163433, 33926390, 1177540566, 3⟩,
    ⟨97, 1153, 4, 2475410, 2475413, 161553, 161558, 33955853, 1175334746, 3⟩,
    ⟨97, 1163, 4, 2484046, 2484049, 152227, 152231, 34102785, 1164424528, 2⟩,
    ⟨97, 1171, 4, 2490901, 2490904, 144823, 144827, 34219877, 1155834965, 2⟩,
    ⟨97, 1181, 4, 2499404, 2499407, 135640, 135644, 34365680, 1145269519, 1⟩,
    ⟨97, 1187, 4, 2504472, 2504475, 130167, 130171, 34452866, 1139018580, 1⟩,
    ⟨97, 1193, 4, 2509514, 2509517, 124721, 124725, 34539832, 1132832345, 1⟩,
    ⟨97, 1201, 4, 2516197, 2516200, 117504, 117508, 34655446, 1124686127, 1⟩,
    ⟨97, 1213, 4, 2526139, 2526142, 106766, 106770, 34828149, 1112673857, 1⟩,
    ⟨97, 1217, 4, 2529432, 2529435, 103210, 103214, 34885527, 1108724214, 1⟩,
    ⟨97, 1223, 4, 2534350, 2534353, 97898, 97902, 34971416, 1102850287, 1⟩,
    ⟨97, 1229, 4, 2539244, 2539247, 92613, 92617, 35057096, 1097037096, 1⟩,
    ⟨97, 1231, 4, 2540870, 2540873, 90857, 90861, 35085609, 1095112390, 1⟩,
    ⟨97, 1237, 4, 2545732, 2545735, 85606, 85610, 35171010, 1089377026, 1⟩,
    ⟨97, 1249, 4, 2555386, 2555389, 75179, 75184, 35341194, 1078077107, 1⟩,
    ⟨97, 1259, 4, 2563361, 2563364, 66566, 66571, 35482389, 1068831503, 1⟩]

/-- The principal sum at 97 on (1097, 1259] is at most the rational sum of
the checked logarithm and weight products. Only the left interval includes a shared endpoint. -/
public theorem uniform_segment97_10 :
    principalSegment 97 1097 1259 ≤ ((394345217 / 100000000000000 : ℚ) : ℝ) := by
  exact
    principal_segment_of_keys (by decide) (by decide) rows (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel)

end PseudoPrime.PrimeTestBounds.MillerRabin
