/-
Copyright (c) 2026 Mizar. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mizar
-/

module

public import PseudoPrime.PrimeTestBounds.MillerRabin.UniformPrincipalUpperRows
import all PseudoPrime.PrimeTestBounds.MillerRabin.UniformPrincipalUpperRows

/-! # Principal upper bound at 82 on (691, 829] -/

namespace PseudoPrime.PrimeTestBounds.MillerRabin

/-- Logarithm, coordinate, root and exponential inputs for the local weight check. -/
private def rows : List (UpperRow 1000000 100000000) :=
  [⟨82, 701, 3, 2145787, 2145790, 517546, 517551, 26476404, 1677905010, 697⟩,
    ⟨82, 709, 3, 2157135, 2157138, 505290, 505295, 26627053, 1657466112, 622⟩,
    ⟨82, 719, 3, 2171141, 2171144, 490164, 490168, 26814175, 1632583937, 539⟩,
    ⟨82, 727, 3, 2182206, 2182209, 478214, 478218, 26962937, 1613190664, 480⟩,
    ⟨82, 729, 3, 2184953, 2184956, 475247, 475251, 27000000, 1608411422, 466⟩,
    ⟨82, 733, 3, 2190425, 2190428, 469337, 469341, 27073972, 1598933745, 439⟩,
    ⟨82, 739, 3, 2198577, 2198580, 460533, 460537, 27184554, 1584918518, 401⟩,
    ⟨82, 743, 3, 2203975, 2203978, 454703, 454707, 27258026, 1575705326, 378⟩,
    ⟨82, 751, 3, 2214685, 2214688, 443136, 443141, 27404379, 1557584145, 334⟩,
    ⟨82, 757, 3, 2222643, 2222646, 434542, 434546, 27513632, 1544255623, 304⟩,
    ⟨82, 761, 3, 2227913, 2227916, 428850, 428854, 27586228, 1535490690, 286⟩,
    ⟨82, 769, 3, 2238370, 2238373, 417557, 417561, 27730849, 1518247938, 252⟩,
    ⟨82, 773, 3, 2243558, 2243561, 411954, 411958, 27802877, 1509764981, 236⟩,
    ⟨82, 787, 3, 2261508, 2261511, 392568, 392572, 28053520, 1480778552, 188⟩,
    ⟨82, 797, 3, 2274134, 2274137, 378932, 378936, 28231188, 1460723699, 158⟩,
    ⟨82, 809, 3, 2289078, 2289081, 362792, 362796, 28442925, 1437336858, 129⟩,
    ⟨82, 811, 3, 2291547, 2291550, 360126, 360130, 28478061, 1433510020, 124⟩,
    ⟨82, 821, 3, 2303802, 2303805, 346890, 346894, 28653097, 1414661100, 104⟩,
    ⟨82, 823, 3, 2306235, 2306238, 344262, 344267, 28687976, 1410948252, 100⟩,
    ⟨82, 827, 3, 2311084, 2311087, 339026, 339030, 28757607, 1403579834, 93⟩,
    ⟨82, 829, 3, 2313499, 2313502, 336417, 336422, 28792360, 1399922666, 90⟩]

/-- The principal sum at 82 on (691, 829] is at most the rational sum of
the checked logarithm and weight products. Only the left interval includes a shared endpoint. -/
public theorem uniform_segment82_7 :
    principalSegment 82 691 829 ≤ ((4985544594293 / 12500000000000000 : ℚ) : ℝ) := by
  exact
    principal_segment_of_keys (by decide) (by decide) rows (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel)

end PseudoPrime.PrimeTestBounds.MillerRabin
