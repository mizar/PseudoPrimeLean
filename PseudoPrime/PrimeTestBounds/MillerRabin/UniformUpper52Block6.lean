/-
Copyright (c) 2026 Mizar. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mizar
-/

module

public import PseudoPrime.PrimeTestBounds.MillerRabin.UniformPrincipalUpperRows
import all PseudoPrime.PrimeTestBounds.MillerRabin.UniformPrincipalUpperRows

/-! # Principal upper bound at 52 on (571, 691] -/

namespace PseudoPrime.PrimeTestBounds.MillerRabin

/-- Logarithm, coordinate, root and exponential inputs for the local weight check. -/
private def rows : List (UpperRow 1000000 100000000) :=
  [⟨52, 577, 3, 2406597, 2406600, 235872, 235876, 24020824, 1266012248, 21⟩,
    ⟨52, 587, 3, 2423780, 2423783, 217314, 217318, 24228082, 1242734256, 14⟩,
    ⟨52, 593, 4, 2433949, 2433952, 206331, 206336, 24351591, 1229159986, 11⟩,
    ⟨52, 599, 4, 2444016, 2444019, 195459, 195463, 24474476, 1215868940, 8⟩,
    ⟨52, 601, 4, 2447350, 2447353, 191858, 191862, 24515301, 1211498469, 8⟩,
    ⟨52, 607, 4, 2457284, 2457287, 181130, 181134, 24637369, 1198570981, 6⟩,
    ⟨52, 613, 4, 2467120, 2467123, 170507, 170511, 24758836, 1185905950, 5⟩,
    ⟨52, 617, 4, 2473624, 2473627, 163482, 163487, 24839484, 1177604156, 4⟩,
    ⟨52, 619, 4, 2476860, 2476863, 159987, 159992, 24879710, 1173495613, 3⟩,
    ⟨52, 625, 4, 2486506, 2486509, 149570, 149574, 25000000, 1161334758, 3⟩,
    ⟨52, 631, 4, 2496061, 2496064, 139250, 139255, 25119713, 1149411415, 2⟩,
    ⟨52, 641, 4, 2511784, 2511787, 122270, 122274, 25317977, 1130059174, 1⟩,
    ⟨52, 643, 4, 2514900, 2514903, 118904, 118908, 25357444, 1126261789, 1⟩,
    ⟨52, 647, 4, 2521101, 2521104, 112207, 112211, 25436194, 1118744414, 1⟩,
    ⟨52, 653, 4, 2530332, 2530335, 102238, 102242, 25553864, 1107647058, 1⟩,
    ⟨52, 659, 4, 2539478, 2539481, 92360, 92364, 25670995, 1096759580, 1⟩,
    ⟨52, 661, 4, 2542509, 2542512, 89087, 89091, 25709920, 1093175755, 1⟩,
    ⟨52, 673, 4, 2560500, 2560503, 69656, 69660, 25942243, 1072139299, 1⟩,
    ⟨52, 677, 4, 2566426, 2566429, 63256, 63260, 26019223, 1065299519, 1⟩,
    ⟨52, 683, 4, 2575250, 2575253, 53726, 53730, 26134268, 1055195437, 1⟩,
    ⟨52, 691, 4, 2586895, 2586898, 41150, 41154, 26286878, 1042008393, 1⟩]

/-- The principal sum at 52 on (571, 691] is at most the rational sum of
the checked logarithm and weight products. Only the left interval includes a shared endpoint. -/
public theorem uniform_segment52_6 :
    principalSegment 52 571 691 ≤ ((593564367143 / 100000000000000000 : ℚ) : ℝ) := by
  exact
    principal_segment_of_keys (by decide) (by decide) rows (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel)

end PseudoPrime.PrimeTestBounds.MillerRabin
