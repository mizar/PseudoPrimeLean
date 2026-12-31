/-
Copyright (c) 2026 Mizar. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mizar
-/

module

public import PseudoPrime.PrimeTestBounds.MillerRabin.UniformPrincipalUpperRows
import all PseudoPrime.PrimeTestBounds.MillerRabin.UniformPrincipalUpperRows

/-! # Principal upper bound at 46 on (443, 571] -/

namespace PseudoPrime.PrimeTestBounds.MillerRabin

/-- Logarithm, coordinate, root and exponential inputs for the local weight check. -/
private def rows : List (UpperRow 1000000 100000000) :=
  [⟨46, 449, 3, 2278380, 2278383, 374346, 374350, 21189620, 1454040158, 199⟩,
    ⟨46, 457, 3, 2296040, 2296043, 355273, 355277, 21377558, 1426570051, 155⟩,
    ⟨46, 461, 3, 2304755, 2304758, 345861, 345865, 21470910, 1413206163, 136⟩,
    ⟨46, 463, 3, 2309084, 2309087, 341186, 341190, 21517434, 1406614842, 128⟩,
    ⟨46, 467, 3, 2317686, 2317689, 331895, 331900, 21610182, 1393606507, 112⟩,
    ⟨46, 479, 3, 2343058, 2343061, 304494, 304498, 21886068, 1355938720, 74⟩,
    ⟨46, 487, 3, 2359621, 2359624, 286606, 286610, 22068076, 1331899338, 55⟩,
    ⟨46, 491, 3, 2367801, 2367804, 277771, 277775, 22158519, 1320183837, 48⟩,
    ⟨46, 499, 3, 2383963, 2383966, 260316, 260320, 22338307, 1297339979, 35⟩,
    ⟨46, 503, 3, 2391947, 2391950, 251694, 251698, 22427661, 1286202395, 30⟩,
    ⟨46, 509, 3, 2403805, 2403808, 238887, 238891, 22561028, 1269835034, 23⟩,
    ⟨46, 512, 3, 2409682, 2409685, 232540, 232544, 22627416, 1261800914, 20⟩,
    ⟨46, 521, 4, 2427107, 2427110, 213721, 213725, 22825424, 1238277124, 14⟩,
    ⟨46, 523, 4, 2430939, 2430942, 209582, 209586, 22869193, 1233162487, 12⟩,
    ⟨46, 529, 4, 2442346, 2442349, 197263, 197267, 23000000, 1218064346, 9⟩,
    ⟨46, 541, 4, 2464776, 2464779, 173038, 173042, 23259406, 1188911279, 5⟩,
    ⟨46, 547, 4, 2475806, 2475809, 161126, 161130, 23388031, 1174832985, 4⟩,
    ⟨46, 557, 4, 2493922, 2493925, 141561, 141565, 23600847, 1152070776, 2⟩,
    ⟨46, 563, 4, 2504637, 2504640, 129988, 129993, 23727621, 1138814716, 2⟩,
    ⟨46, 569, 4, 2515238, 2515241, 118539, 118543, 23853720, 1125850779, 1⟩,
    ⟨46, 571, 4, 2518746, 2518749, 114751, 114755, 23895606, 1121594124, 1⟩]

/-- The principal sum at 46 on (443, 571] is at most the rational sum of
the checked logarithm and weight products. Only the left interval includes a shared endpoint. -/
public theorem uniform_segment46_5 :
    principalSegment 46 443 571 ≤ ((6414144191659 / 100000000000000000 : ℚ) : ℝ) := by
  exact
    principal_segment_of_keys (by decide) (by decide) rows (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel)

end PseudoPrime.PrimeTestBounds.MillerRabin
