/-
Copyright (c) 2026 Mizar. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mizar
-/

module

public import PseudoPrime.PrimeTestBounds.MillerRabin.UniformPrincipalUpperRows
import all PseudoPrime.PrimeTestBounds.MillerRabin.UniformPrincipalUpperRows

/-! # Principal upper bound at 96 on (971, 1097] -/

namespace PseudoPrime.PrimeTestBounds.MillerRabin

/-- Logarithm, coordinate, root and exponential inputs for the local weight check. -/
private def rows : List (UpperRow 1000000 100000000) :=
  [⟨96, 977, 3, 2320137, 2320140, 329248, 329253, 31256999, 1389922509, 75⟩,
    ⟨96, 983, 3, 2326259, 2326262, 322637, 322641, 31352830, 1380764039, 68⟩,
    ⟨96, 991, 3, 2334365, 2334368, 313882, 313886, 31480152, 1368728214, 59⟩,
    ⟨96, 997, 3, 2340401, 2340404, 307363, 307367, 31575306, 1359834495, 54⟩,
    ⟨96, 1009, 3, 2352365, 2352368, 294442, 294446, 31764760, 1342377101, 44⟩,
    ⟨96, 1013, 3, 2356322, 2356325, 290169, 290173, 31827660, 1336653360, 41⟩,
    ⟨96, 1019, 3, 2362227, 2362230, 283791, 283795, 31921779, 1328155313, 37⟩,
    ⟨96, 1021, 3, 2364188, 2364191, 281673, 281677, 31953090, 1325345256, 35⟩,
    ⟨96, 1024, 3, 2367122, 2367125, 278505, 278509, 32000000, 1321153207, 34⟩,
    ⟨96, 1031, 3, 2373935, 2373938, 271146, 271151, 32109188, 1311466527, 30⟩,
    ⟨96, 1033, 3, 2375873, 2375876, 269053, 269058, 32140317, 1308724498, 28⟩,
    ⟨96, 1039, 3, 2381664, 2381667, 262799, 262803, 32233522, 1300565276, 25⟩,
    ⟨96, 1049, 3, 2391243, 2391246, 252454, 252458, 32388269, 1287180281, 21⟩,
    ⟨96, 1051, 3, 2393148, 2393151, 250396, 250401, 32419130, 1284533989, 20⟩,
    ⟨96, 1061, 3, 2402617, 2402620, 240170, 240174, 32572994, 1271465279, 17⟩,
    ⟨96, 1063, 3, 2404501, 2404504, 238135, 238139, 32603680, 1268880477, 16⟩,
    ⟨96, 1069, 3, 2410129, 2410132, 232057, 232061, 32695565, 1261191610, 14⟩,
    ⟨96, 1087, 4, 2426827, 2426830, 214023, 214027, 32969683, 1238651141, 10⟩,
    ⟨96, 1091, 4, 2430500, 2430503, 210056, 210060, 33030289, 1233747145, 9⟩,
    ⟨96, 1093, 4, 2432332, 2432335, 208078, 208082, 33060550, 1231309205, 8⟩,
    ⟨96, 1097, 4, 2435985, 2435988, 204132, 204137, 33120990, 1226460032, 8⟩]

/-- The principal sum at 96 on (971, 1097] is at most the rational sum of
the checked logarithm and weight products. Only the left interval includes a shared endpoint. -/
public theorem uniform_segment96_9 :
    principalSegment 96 971 1097 ≤ ((2154489105457 / 50000000000000000 : ℚ) : ℝ) := by
  exact
    principal_segment_of_keys (by decide) (by decide) rows (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel)

end PseudoPrime.PrimeTestBounds.MillerRabin
