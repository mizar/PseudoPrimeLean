/-
Copyright (c) 2026 Mizar. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mizar
-/

module

public import PseudoPrime.PrimeTestBounds.MillerRabin.UniformPrincipalUpperRows
import all PseudoPrime.PrimeTestBounds.MillerRabin.UniformPrincipalUpperRows

/-! # Principal upper bound at 96 on (1097, 1259] -/

namespace PseudoPrime.PrimeTestBounds.MillerRabin

/-- Logarithm, coordinate, root and exponential inputs for the local weight check. -/
private def rows : List (UpperRow 1000000 100000000) :=
  [⟨96, 1103, 4, 2441439, 2441442, 198242, 198246, 33211443, 1219257416, 7⟩,
    ⟨96, 1109, 4, 2446864, 2446867, 192383, 192387, 33301651, 1212134673, 6⟩,
    ⟨96, 1117, 4, 2454052, 2454055, 184620, 184624, 33421549, 1202761301, 5⟩,
    ⟨96, 1123, 4, 2459409, 2459412, 178835, 178839, 33511192, 1195823414, 4⟩,
    ⟨96, 1129, 4, 2464738, 2464741, 173079, 173083, 33600595, 1188960026, 4⟩,
    ⟨96, 1151, 4, 2484037, 2484040, 152236, 152241, 33926390, 1164435007, 2⟩,
    ⟨96, 1153, 4, 2485773, 2485776, 150361, 150366, 33955853, 1162253739, 2⟩,
    ⟨96, 1163, 4, 2494408, 2494411, 141036, 141040, 34102785, 1151466096, 2⟩,
    ⟨96, 1171, 4, 2501264, 2501267, 133631, 133635, 34219877, 1142970983, 1⟩,
    ⟨96, 1181, 4, 2509767, 2509770, 124448, 124452, 34365680, 1132523126, 1⟩,
    ⟨96, 1187, 4, 2514835, 2514838, 118974, 118979, 34452866, 1126340630, 1⟩,
    ⟨96, 1193, 4, 2519877, 2519880, 113529, 113533, 34539832, 1120224372, 1⟩,
    ⟨96, 1201, 4, 2526560, 2526563, 106311, 106316, 34655446, 1112167705, 1⟩,
    ⟨96, 1213, 4, 2536502, 2536505, 95574, 95578, 34828149, 1100290238, 1⟩,
    ⟨96, 1217, 4, 2539794, 2539797, 92019, 92023, 34885527, 1096385650, 1⟩,
    ⟨96, 1223, 4, 2544712, 2544715, 86707, 86712, 34971416, 1090577091, 1⟩,
    ⟨96, 1229, 4, 2549606, 2549609, 81422, 81426, 35057096, 1084828596, 1⟩,
    ⟨96, 1231, 4, 2551232, 2551235, 79666, 79670, 35085609, 1082925307, 1⟩,
    ⟨96, 1237, 4, 2556095, 2556098, 74414, 74418, 35171010, 1077252694, 1⟩,
    ⟨96, 1249, 4, 2565749, 2565752, 63987, 63992, 35341194, 1066078538, 1⟩,
    ⟨96, 1259, 4, 2573723, 2573726, 55375, 55380, 35482389, 1056936890, 1⟩]

/-- The principal sum at 96 on (1097, 1259] is at most the rational sum of
the checked logarithm and weight products. Only the left interval includes a shared endpoint. -/
public theorem uniform_segment96_10 :
    principalSegment 96 1097 1259 ≤ ((158526033 / 50000000000000 : ℚ) : ℝ) := by
  exact
    principal_segment_of_keys (by decide) (by decide) rows (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel)

end PseudoPrime.PrimeTestBounds.MillerRabin
