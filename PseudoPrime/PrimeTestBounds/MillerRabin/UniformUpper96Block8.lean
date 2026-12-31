/-
Copyright (c) 2026 Mizar. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mizar
-/

module

public import PseudoPrime.PrimeTestBounds.MillerRabin.UniformPrincipalUpperRows
import all PseudoPrime.PrimeTestBounds.MillerRabin.UniformPrincipalUpperRows

/-! # Principal upper bound at 96 on (829, 971] -/

namespace PseudoPrime.PrimeTestBounds.MillerRabin

/-- Logarithm, coordinate, root and exponential inputs for the local weight check. -/
private def rows : List (UpperRow 1000000 100000000) :=
  [⟨96, 839, 3, 2167861, 2167864, 493706, 493711, 28965496, 1638376803, 516⟩,
    ⟨96, 841, 3, 2170242, 2170245, 491135, 491139, 29000000, 1634169946, 503⟩,
    ⟨96, 853, 3, 2184410, 2184413, 475833, 475838, 29206163, 1609354227, 433⟩,
    ⟨96, 857, 3, 2189088, 2189091, 470781, 470785, 29274562, 1601244273, 412⟩,
    ⟨96, 859, 3, 2191419, 2191422, 468264, 468268, 29308701, 1597219008, 401⟩,
    ⟨96, 863, 3, 2196065, 2196068, 463246, 463250, 29376861, 1589224239, 381⟩,
    ⟨96, 877, 3, 2212157, 2212160, 445867, 445871, 29614185, 1561843722, 318⟩,
    ⟨96, 881, 3, 2216708, 2216711, 440952, 440956, 29681644, 1554186096, 302⟩,
    ⟨96, 883, 3, 2218976, 2218979, 438502, 438506, 29715315, 1550383001, 294⟩,
    ⟨96, 887, 3, 2223495, 2223498, 433622, 433626, 29782545, 1542835560, 279⟩,
    ⟨96, 907, 3, 2245793, 2245796, 409540, 409544, 30116440, 1506124804, 212⟩,
    ⟨96, 911, 3, 2250193, 2250196, 404788, 404792, 30182776, 1498984676, 201⟩,
    ⟨96, 919, 3, 2258936, 2258939, 395345, 395350, 30315012, 1484896388, 179⟩,
    ⟨96, 929, 3, 2269759, 2269762, 383657, 383661, 30479501, 1467641949, 155⟩,
    ⟨96, 937, 3, 2278334, 2278337, 374396, 374400, 30610455, 1454112861, 138⟩,
    ⟨96, 941, 3, 2282593, 2282596, 369796, 369800, 30675723, 1447439302, 130⟩,
    ⟨96, 947, 3, 2288949, 2288952, 362931, 362936, 30773365, 1437536663, 119⟩,
    ⟨96, 953, 3, 2295265, 2295268, 356110, 356114, 30870698, 1427764591, 109⟩,
    ⟨96, 961, 3, 2303625, 2303628, 347081, 347085, 31000000, 1414931328, 96⟩,
    ⟨96, 967, 3, 2309849, 2309852, 340359, 340364, 31096623, 1405452054, 88⟩,
    ⟨96, 971, 3, 2313977, 2313980, 335901, 335905, 31160872, 1399200492, 82⟩]

/-- The principal sum at 96 on (829, 971] is at most the rational sum of
the checked logarithm and weight products. Only the left interval includes a shared endpoint. -/
public theorem uniform_segment96_8 :
    principalSegment 96 829 971 ≤ ((1711913654403 / 5000000000000000 : ℚ) : ℝ) := by
  exact
    principal_segment_of_keys (by decide) (by decide) rows (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel)

end PseudoPrime.PrimeTestBounds.MillerRabin
