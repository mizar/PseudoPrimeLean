/-
Copyright (c) 2026 Mizar. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mizar
-/

module

public import PseudoPrime.PrimeTestBounds.MillerRabin.UniformPrincipalUpperRows
import all PseudoPrime.PrimeTestBounds.MillerRabin.UniformPrincipalUpperRows

/-! # Principal upper bound at 97 on (971, 1097] -/

namespace PseudoPrime.PrimeTestBounds.MillerRabin

/-- Logarithm, coordinate, root and exponential inputs for the local weight check. -/
private def rows : List (UpperRow 1000000 100000000) :=
  [⟨97, 977, 3, 2309774, 2309777, 340440, 340445, 31256999, 1405565900, 87⟩,
    ⟨97, 983, 3, 2315897, 2315900, 333828, 333832, 31352830, 1396302954, 79⟩,
    ⟨97, 991, 3, 2324002, 2324005, 325074, 325078, 31480152, 1384133065, 70⟩,
    ⟨97, 997, 3, 2330038, 2330041, 318555, 318559, 31575306, 1375139249, 63⟩,
    ⟨97, 1009, 3, 2342003, 2342006, 305633, 305637, 31764760, 1357484015, 52⟩,
    ⟨97, 1013, 3, 2345959, 2345962, 301361, 301365, 31827660, 1351697213, 49⟩,
    ⟨97, 1019, 3, 2351865, 2351868, 294982, 294986, 31921779, 1343102180, 44⟩,
    ⟨97, 1021, 3, 2353825, 2353828, 292865, 292869, 31953090, 1340261839, 42⟩,
    ⟨97, 1024, 3, 2356759, 2356762, 289697, 289701, 32000000, 1336022607, 40⟩,
    ⟨97, 1031, 3, 2363572, 2363575, 282339, 282343, 32109188, 1326228232, 36⟩,
    ⟨97, 1033, 3, 2365510, 2365513, 280245, 280250, 32140317, 1323454015, 34⟩,
    ⟨97, 1039, 3, 2371302, 2371305, 273990, 273994, 32233522, 1315201646, 31⟩,
    ⟨97, 1049, 3, 2380880, 2380883, 263646, 263650, 32388269, 1301667321, 26⟩,
    ⟨97, 1051, 3, 2382785, 2382788, 261588, 261593, 32419130, 1298991245, 25⟩,
    ⟨97, 1061, 3, 2392255, 2392258, 251361, 251365, 32572994, 1285774161, 20⟩,
    ⟨97, 1063, 3, 2394138, 2394141, 249327, 249331, 32603680, 1283161554, 20⟩,
    ⟨97, 1069, 3, 2399766, 2399769, 243249, 243253, 32695565, 1275386152, 18⟩,
    ⟨97, 1087, 3, 2416464, 2416467, 225215, 225219, 32969683, 1252591991, 12⟩,
    ⟨97, 1091, 3, 2420138, 2420141, 221247, 221251, 33030289, 1247631554, 11⟩,
    ⟨97, 1093, 3, 2421969, 2421972, 219270, 219274, 33060550, 1245167423, 11⟩,
    ⟨97, 1097, 3, 2425622, 2425625, 215325, 215329, 33120990, 1240264914, 10⟩]

/-- The principal sum at 97 on (971, 1097] is at most the rational sum of
the checked logarithm and weight products. Only the left interval includes a shared endpoint. -/
public theorem uniform_segment97_9 :
    principalSegment 97 971 1097 ≤ ((5151410836991 / 100000000000000000 : ℚ) : ℝ) := by
  exact
    principal_segment_of_keys (by decide) (by decide) rows (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel)

end PseudoPrime.PrimeTestBounds.MillerRabin
