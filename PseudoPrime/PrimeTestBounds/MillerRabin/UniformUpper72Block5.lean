/-
Copyright (c) 2026 Mizar. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mizar
-/

module

public import PseudoPrime.PrimeTestBounds.MillerRabin.UniformPrincipalUpperRows
import all PseudoPrime.PrimeTestBounds.MillerRabin.UniformPrincipalUpperRows

/-! # Principal upper bound at 72 on (443, 571] -/

namespace PseudoPrime.PrimeTestBounds.MillerRabin

/-- Logarithm, coordinate, root and exponential inputs for the local weight check. -/
private def rows : List (UpperRow 1000000 100000000) :=
  [⟨72, 449, 3, 1830355, 1830358, 858213, 858217, 21189620, 2358941489, 7762⟩,
    ⟨72, 457, 3, 1848016, 1848019, 839139, 839143, 21377558, 2314373436, 7009⟩,
    ⟨72, 461, 3, 1856730, 1856733, 829728, 829732, 21470910, 2292695036, 6658⟩,
    ⟨72, 463, 3, 1861059, 1861062, 825053, 825057, 21517434, 2282001705, 6489⟩,
    ⟨72, 467, 3, 1869662, 1869665, 815761, 815766, 21610182, 2260895554, 6162⟩,
    ⟨72, 479, 3, 1895033, 1895036, 788361, 788365, 21886068, 2199788014, 5272⟩,
    ⟨72, 487, 3, 1911597, 1911600, 770472, 770476, 22068076, 2160785899, 4746⟩,
    ⟨72, 491, 3, 1919777, 1919780, 761637, 761641, 22158519, 2141779440, 4501⟩,
    ⟨72, 499, 3, 1935938, 1935941, 744183, 744187, 22338307, 2104721167, 4046⟩,
    ⟨72, 503, 3, 1943923, 1943926, 735559, 735564, 22427661, 2086648097, 3835⟩,
    ⟨72, 509, 3, 1955780, 1955783, 722754, 722758, 22561028, 2060098911, 3537⟩,
    ⟨72, 512, 3, 1961657, 1961660, 716407, 716411, 22627416, 2047064870, 3396⟩,
    ⟨72, 521, 3, 1979082, 1979085, 697588, 697592, 22825424, 2008901383, 3003⟩,
    ⟨72, 523, 3, 1982914, 1982917, 693449, 693453, 22869193, 2000603727, 2921⟩,
    ⟨72, 529, 3, 1994321, 1994324, 681130, 681134, 23000000, 1976109468, 2689⟩,
    ⟨72, 541, 3, 2016752, 2016755, 656904, 656908, 23259406, 1928811475, 2273⟩,
    ⟨72, 547, 3, 2027781, 2027784, 644993, 644997, 23388031, 1905973684, 2087⟩,
    ⟨72, 557, 3, 2045898, 2045901, 625426, 625431, 23600847, 1869041994, 1808⟩,
    ⟨72, 563, 3, 2056612, 2056615, 613855, 613860, 23727621, 1847539949, 1657⟩,
    ⟨72, 569, 3, 2067213, 2067216, 602406, 602410, 23853720, 1826508091, 1518⟩,
    ⟨72, 571, 3, 2070722, 2070725, 598617, 598621, 23895606, 1819600547, 1474⟩]

/-- The principal sum at 72 on (443, 571] is at most the rational sum of
the checked logarithm and weight products. Only the left interval includes a shared endpoint. -/
public theorem uniform_segment72_5 :
    principalSegment 72 443 571 ≤ ((12148269255929 / 2500000000000000 : ℚ) : ℝ) := by
  exact
    principal_segment_of_keys (by decide) (by decide) rows (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel)

end PseudoPrime.PrimeTestBounds.MillerRabin
