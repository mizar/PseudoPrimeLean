/-
Copyright (c) 2026 Mizar. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mizar
-/

module

public import PseudoPrime.PrimeTestBounds.MillerRabin.UniformPrincipalUpperRows
import all PseudoPrime.PrimeTestBounds.MillerRabin.UniformPrincipalUpperRows

/-! # Principal upper bound at 40 on (443, 560] -/

namespace PseudoPrime.PrimeTestBounds.MillerRabin

/-- Logarithm, coordinate, root and exponential inputs for the local weight check. -/
private def rows : List (UpperRow 1000000 100000000) :=
  [⟨40, 449, 3, 2418142, 2418145, 223403, 223407, 21189620, 1250324350, 18⟩,
    ⟨40, 457, 4, 2435802, 2435805, 204330, 204334, 21377558, 1226702896, 12⟩,
    ⟨40, 461, 4, 2444517, 2444520, 194918, 194922, 21470910, 1215211333, 9⟩,
    ⟨40, 463, 4, 2448846, 2448849, 190243, 190247, 21517434, 1209543477, 8⟩,
    ⟨40, 467, 4, 2457448, 2457451, 180952, 180957, 21610182, 1198357654, 7⟩,
    ⟨40, 479, 4, 2482820, 2482823, 153551, 153555, 21886068, 1165967247, 3⟩,
    ⟨40, 487, 4, 2499383, 2499386, 135663, 135667, 22068076, 1145295860, 2⟩,
    ⟨40, 491, 4, 2507563, 2507566, 126828, 126832, 22158519, 1135221739, 2⟩,
    ⟨40, 499, 4, 2523725, 2523728, 109373, 109377, 22338307, 1115578381, 1⟩,
    ⟨40, 503, 4, 2531709, 2531712, 100751, 100755, 22427661, 1106001211, 1⟩,
    ⟨40, 509, 4, 2543567, 2543570, 87944, 87948, 22561028, 1091926969, 1⟩,
    ⟨40, 512, 4, 2549444, 2549447, 81597, 81601, 22627416, 1085018458, 1⟩,
    ⟨40, 521, 4, 2566869, 2566872, 62778, 62782, 22825424, 1064790428, 1⟩,
    ⟨40, 523, 4, 2570701, 2570704, 58639, 58643, 22869193, 1060392368, 1⟩,
    ⟨40, 529, 4, 2582107, 2582110, 46321, 46325, 23000000, 1047410573, 1⟩,
    ⟨40, 541, 4, 2604538, 2604541, 22095, 22099, 23259406, 1022340900, 1⟩,
    ⟨40, 547, 4, 2615568, 2615571, 10183, 10187, 23388031, 1010235021, 1⟩,
    ⟨40, 557, 4, 2633684, 2633687, (-9382), 0, 23600847, 990661844, 0⟩]

/-- The principal sum at 40 on (443, 560] is at most the rational sum of
the checked logarithm and weight products. Only the left interval includes a shared endpoint. -/
public theorem uniform_segment40_5 :
    principalSegment 40 443 560 ≤ ((421641320197 / 100000000000000000 : ℚ) : ℝ) := by
  exact
    principal_segment_of_keys (by decide) (by decide) rows (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel)

end PseudoPrime.PrimeTestBounds.MillerRabin
