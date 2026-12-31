/-
Copyright (c) 2026 Mizar. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mizar
-/

module

public import PseudoPrime.PrimeTestBounds.MillerRabin.UniformPrincipalUpperRows
import all PseudoPrime.PrimeTestBounds.MillerRabin.UniformPrincipalUpperRows

/-! # Principal upper bound at 52 on (331, 443] -/

namespace PseudoPrime.PrimeTestBounds.MillerRabin

/-- Logarithm, coordinate, root and exponential inputs for the local weight check. -/
private def rows : List (UpperRow 1000000 100000000) :=
  [⟨52, 337, 3, 1868838, 1868841, 816651, 816655, 18357559, 2262908645, 7287⟩,
    ⟨52, 343, 3, 1886485, 1886488, 797592, 797597, 18520259, 2220188267, 6542⟩,
    ⟨52, 347, 3, 1898080, 1898083, 785070, 785074, 18627936, 2192560410, 6085⟩,
    ⟨52, 349, 3, 1903827, 1903830, 778863, 778867, 18681541, 2178993335, 5868⟩,
    ⟨52, 353, 3, 1915223, 1915226, 766555, 766560, 18788294, 2152338656, 5455⟩,
    ⟨52, 359, 3, 1932077, 1932080, 748353, 748357, 18947295, 2113516182, 4885⟩,
    ⟨52, 361, 3, 1937633, 1937636, 742353, 742357, 19000000, 2100873051, 4707⟩,
    ⟨52, 367, 3, 1954117, 1954120, 724550, 724554, 19157244, 2063802174, 4209⟩,
    ⟨52, 373, 3, 1970333, 1970336, 707037, 707041, 19313207, 2027973457, 3760⟩,
    ⟨52, 379, 3, 1986291, 1986294, 689802, 689806, 19467922, 1993320811, 3354⟩,
    ⟨52, 383, 3, 1996790, 1996793, 678463, 678467, 19570385, 1970846208, 3107⟩,
    ⟨52, 389, 3, 2012334, 2012337, 661676, 661680, 19723082, 1938037760, 2766⟩,
    ⟨52, 397, 3, 2032691, 2032694, 639690, 639694, 19924858, 1895893057, 2364⟩,
    ⟨52, 401, 3, 2042716, 2042719, 628863, 628867, 20024984, 1875476945, 2183⟩,
    ⟨52, 409, 3, 2062470, 2062473, 607529, 607533, 20223748, 1835889301, 1858⟩,
    ⟨52, 419, 3, 2086626, 2086629, 581440, 581444, 20469489, 1788612173, 1513⟩,
    ⟨52, 421, 3, 2091388, 2091391, 576297, 576301, 20518284, 1779436957, 1451⟩,
    ⟨52, 431, 3, 2114863, 2114866, 550944, 550948, 20760539, 1734889976, 1175⟩,
    ⟨52, 433, 3, 2119493, 2119496, 545944, 545948, 20808652, 1726237176, 1126⟩,
    ⟨52, 439, 3, 2133254, 2133257, 531082, 531086, 20952326, 1700771544, 989⟩,
    ⟨52, 443, 3, 2142325, 2142328, 521285, 521289, 21047565, 1684190439, 905⟩]

/-- The principal sum at 52 on (331, 443] is at most the rational sum of
the checked logarithm and weight products. Only the left interval includes a shared endpoint. -/
public theorem uniform_segment52_4 :
    principalSegment 52 331 443 ≤ ((23969190438053 / 6250000000000000 : ℚ) : ℝ) := by
  exact
    principal_segment_of_keys (by decide) (by decide) rows (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel)

end PseudoPrime.PrimeTestBounds.MillerRabin
