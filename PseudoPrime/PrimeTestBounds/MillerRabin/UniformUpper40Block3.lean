/-
Copyright (c) 2026 Mizar. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mizar
-/

module

public import PseudoPrime.PrimeTestBounds.MillerRabin.UniformPrincipalUpperRows
import all PseudoPrime.PrimeTestBounds.MillerRabin.UniformPrincipalUpperRows

/-! # Principal upper bound at 40 on (227, 331] -/

namespace PseudoPrime.PrimeTestBounds.MillerRabin

/-- Logarithm, coordinate, root and exponential inputs for the local weight check. -/
private def rows : List (UpperRow 1000000 100000000) :=
  [⟨40, 229, 3, 1744841, 1744844, 950568, 950572, 15132745, 2587178752, 16520⟩,
    ⟨40, 233, 3, 1762157, 1762160, 931867, 931871, 15264337, 2539245519, 15109⟩,
    ⟨40, 239, 3, 1787583, 1787586, 904407, 904411, 15459624, 2470466495, 13203⟩,
    ⟨40, 241, 3, 1795916, 1795919, 895407, 895411, 15524174, 2448332051, 12620⟩,
    ⟨40, 243, 3, 1804180, 1804183, 886482, 886486, 15588457, 2426577910, 12061⟩,
    ⟨40, 251, 3, 1836572, 1836575, 851499, 851503, 15842979, 2343156606, 10049⟩,
    ⟨40, 256, 3, 1856296, 1856299, 830197, 830201, 16000000, 2293770562, 8955⟩,
    ⟨40, 257, 3, 1860195, 1860198, 825986, 825990, 16031219, 2284131803, 8750⟩,
    ⟨40, 263, 3, 1883273, 1883276, 801061, 801066, 16217274, 2227903474, 7609⟩,
    ⟨40, 269, 3, 1905830, 1905833, 776700, 776704, 16401219, 2174285267, 6606⟩,
    ⟨40, 271, 3, 1913238, 1913241, 768699, 768703, 16462077, 2156958220, 6300⟩,
    ⟨40, 277, 3, 1935137, 1935140, 745048, 745053, 16643316, 2106542540, 5457⟩,
    ⟨40, 281, 3, 1949474, 1949477, 729564, 729569, 16763054, 2074176064, 4954⟩,
    ⟨40, 283, 3, 1956566, 1956569, 721905, 721909, 16822603, 2058350630, 4719⟩,
    ⟨40, 289, 3, 1977546, 1977549, 699247, 699251, 17000000, 2012236917, 4073⟩,
    ⟨40, 293, 3, 1991292, 1991295, 684401, 684405, 17117242, 1982583908, 3688⟩,
    ⟨40, 307, 3, 2037967, 2037970, 633992, 633996, 17521415, 1885120977, 2585⟩,
    ⟨40, 311, 3, 2050912, 2050915, 620011, 620016, 17635192, 1858948486, 2330⟩,
    ⟨40, 313, 3, 2057322, 2057325, 613089, 613093, 17691806, 1846125275, 2211⟩,
    ⟨40, 317, 3, 2070021, 2070024, 599374, 599378, 17804493, 1820978506, 1989⟩,
    ⟨40, 331, 3, 2113237, 2113240, 552700, 552705, 18193405, 1737939119, 1360⟩]

/-- The principal sum at 40 on (227, 331] is at most the rational sum of
the checked logarithm and weight products. Only the left interval includes a shared endpoint. -/
public theorem uniform_segment40_3 :
    principalSegment 40 227 331 ≤ ((145963187381759 / 20000000000000000 : ℚ) : ℝ) := by
  exact
    principal_segment_of_keys (by decide) (by decide) rows (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel)

end PseudoPrime.PrimeTestBounds.MillerRabin
