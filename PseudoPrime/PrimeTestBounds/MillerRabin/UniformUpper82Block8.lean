/-
Copyright (c) 2026 Mizar. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mizar
-/

module

public import PseudoPrime.PrimeTestBounds.MillerRabin.UniformPrincipalUpperRows
import all PseudoPrime.PrimeTestBounds.MillerRabin.UniformPrincipalUpperRows

/-! # Principal upper bound at 82 on (829, 971] -/

namespace PseudoPrime.PrimeTestBounds.MillerRabin

/-- Logarithm, coordinate, root and exponential inputs for the local weight check. -/
private def rows : List (UpperRow 1000000 100000000) :=
  [⟨82, 839, 3, 2325490, 2325493, 323467, 323471, 28965496, 1381910547, 74⟩,
    ⟨82, 841, 3, 2327871, 2327874, 320896, 320900, 29000000, 1378362220, 71⟩,
    ⟨82, 853, 3, 2342039, 2342042, 305594, 305598, 29206163, 1357431074, 57⟩,
    ⟨82, 857, 3, 2346717, 2346720, 300542, 300546, 29274562, 1350590625, 52⟩,
    ⟨82, 859, 3, 2349048, 2349051, 298024, 298029, 29308701, 1347194117, 50⟩,
    ⟨82, 863, 3, 2353694, 2353697, 293007, 293011, 29376861, 1340452170, 46⟩,
    ⟨82, 877, 3, 2369786, 2369789, 275627, 275632, 29614185, 1317356394, 34⟩,
    ⟨82, 881, 3, 2374337, 2374340, 270712, 270717, 29681644, 1310897473, 32⟩,
    ⟨82, 883, 3, 2376604, 2376607, 268264, 268268, 29715315, 1307692320, 30⟩,
    ⟨82, 887, 3, 2381124, 2381127, 263382, 263387, 29782545, 1301323726, 28⟩,
    ⟨82, 907, 3, 2403422, 2403425, 239301, 239305, 30116440, 1270360854, 18⟩,
    ⟨82, 911, 3, 2407822, 2407825, 234549, 234553, 30182776, 1264338420, 16⟩,
    ⟨82, 919, 3, 2416565, 2416568, 225106, 225110, 30315012, 1252455465, 13⟩,
    ⟨82, 929, 4, 2427388, 2427391, 213417, 213421, 30479501, 1237900744, 10⟩,
    ⟨82, 937, 4, 2435963, 2435966, 204156, 204160, 30610455, 1226489468, 8⟩,
    ⟨82, 941, 4, 2440222, 2440225, 199557, 199561, 30675723, 1220861793, 8⟩,
    ⟨82, 947, 4, 2446578, 2446581, 192692, 192696, 30773365, 1212509279, 6⟩,
    ⟨82, 953, 4, 2452894, 2452897, 185871, 185875, 30870698, 1204266897, 5⟩,
    ⟨82, 961, 4, 2461254, 2461257, 176842, 176846, 31000000, 1193442512, 4⟩,
    ⟨82, 967, 4, 2467478, 2467481, 170120, 170124, 31096623, 1185447093, 4⟩,
    ⟨82, 971, 4, 2471606, 2471609, 165662, 165666, 31160872, 1180174132, 3⟩]

/-- The principal sum at 82 on (829, 971] is at most the rational sum of
the checked logarithm and weight products. Only the left interval includes a shared endpoint. -/
public theorem uniform_segment82_8 :
    principalSegment 82 829 971 ≤ ((3598303342967 / 100000000000000000 : ℚ) : ℝ) := by
  exact
    principal_segment_of_keys (by decide) (by decide) rows (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel)

end PseudoPrime.PrimeTestBounds.MillerRabin
