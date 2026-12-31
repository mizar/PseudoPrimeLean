/-
Copyright (c) 2026 Mizar. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mizar
-/

module

public import PseudoPrime.PrimeTestBounds.MillerRabin.UniformPrincipalUpperRows
import all PseudoPrime.PrimeTestBounds.MillerRabin.UniformPrincipalUpperRows

/-! # Principal upper bound at 82 on (443, 571] -/

namespace PseudoPrime.PrimeTestBounds.MillerRabin

/-- Logarithm, coordinate, root and exponential inputs for the local weight check. -/
private def rows : List (UpperRow 1000000 100000000) :=
  [⟨82, 449, 2, 1700302, 1700305, 998670, 998674, 21189620, 2714668908, 14392⟩,
    ⟨82, 457, 2, 1717963, 1717966, 979596, 979600, 21377558, 2663380012, 13203⟩,
    ⟨82, 461, 2, 1726677, 1726680, 970185, 970189, 21470910, 2638432518, 12645⟩,
    ⟨82, 463, 2, 1731006, 1731009, 965510, 965514, 21517434, 2626126634, 12374⟩,
    ⟨82, 467, 3, 1739609, 1739612, 956219, 956223, 21610182, 2601840287, 11849⟩,
    ⟨82, 479, 3, 1764980, 1764983, 928818, 928822, 21886068, 2531515150, 10398⟩,
    ⟨82, 487, 3, 1781543, 1781546, 910930, 910934, 22068076, 2486634020, 9526⟩,
    ⟨82, 491, 3, 1789723, 1789726, 902095, 902100, 22158519, 2464761376, 9116⟩,
    ⟨82, 499, 3, 1805885, 1805888, 884640, 884645, 22338307, 2422112268, 8345⟩,
    ⟨82, 503, 3, 1813869, 1813872, 876018, 876022, 22427661, 2401318586, 7983⟩,
    ⟨82, 509, 3, 1825727, 1825730, 863211, 863215, 22561028, 2370760992, 7468⟩,
    ⟨82, 512, 3, 1831604, 1831607, 856864, 856868, 22627416, 2355761425, 7222⟩,
    ⟨82, 521, 3, 1849029, 1849032, 838045, 838049, 22825424, 2311842900, 6529⟩,
    ⟨82, 523, 3, 1852861, 1852864, 833906, 833911, 22869193, 2302293955, 6383⟩,
    ⟨82, 529, 3, 1864268, 1864271, 821587, 821591, 23000000, 2274105976, 5965⟩,
    ⟨82, 541, 3, 1886699, 1886702, 797361, 797366, 23259406, 2219675462, 5203⟩,
    ⟨82, 547, 3, 1897728, 1897731, 785450, 785454, 23388031, 2193393739, 4857⟩,
    ⟨82, 557, 3, 1915844, 1915847, 765885, 765889, 23600847, 2150897071, 4327⟩,
    ⟨82, 563, 3, 1926559, 1926562, 754313, 754317, 23727621, 2126150350, 4035⟩,
    ⟨82, 569, 3, 1937160, 1937163, 742863, 742868, 23853720, 2101944772, 3761⟩,
    ⟨82, 571, 3, 1940668, 1940671, 739075, 739079, 23895606, 2093997664, 3673⟩]

/-- The principal sum at 82 on (443, 571] is at most the rational sum of
the checked logarithm and weight products. Only the left interval includes a shared endpoint. -/
public theorem uniform_segment82_5 :
    principalSegment 82 443 571 ≤ ((15479765925157 / 1562500000000000 : ℚ) : ℝ) := by
  exact
    principal_segment_of_keys (by decide) (by decide) rows (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel)

end PseudoPrime.PrimeTestBounds.MillerRabin
