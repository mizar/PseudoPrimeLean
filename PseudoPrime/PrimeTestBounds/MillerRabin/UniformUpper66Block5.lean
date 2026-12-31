/-
Copyright (c) 2026 Mizar. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mizar
-/

module

public import PseudoPrime.PrimeTestBounds.MillerRabin.UniformPrincipalUpperRows
import all PseudoPrime.PrimeTestBounds.MillerRabin.UniformPrincipalUpperRows

/-! # Principal upper bound at 66 on (443, 571] -/

namespace PseudoPrime.PrimeTestBounds.MillerRabin

/-- Logarithm, coordinate, root and exponential inputs for the local weight check. -/
private def rows : List (UpperRow 1000000 100000000) :=
  [⟨66, 449, 3, 1917367, 1917370, 764240, 764244, 21189620, 2147361753, 4775⟩,
    ⟨66, 457, 3, 1935027, 1935030, 745167, 745171, 21377558, 2106793233, 4252⟩,
    ⟨66, 461, 3, 1943742, 1943745, 735755, 735759, 21470910, 2087057120, 4010⟩,
    ⟨66, 463, 3, 1948071, 1948074, 731080, 731084, 21517434, 2077322899, 3894⟩,
    ⟨66, 467, 3, 1956673, 1956676, 721789, 721794, 21610182, 2058111876, 3671⟩,
    ⟨66, 479, 3, 1982044, 1982047, 694389, 694393, 21886068, 2002485176, 3070⟩,
    ⟨66, 487, 3, 1998608, 1998611, 676500, 676504, 22068076, 1966981231, 2721⟩,
    ⟨66, 491, 3, 2006788, 2006791, 667665, 667669, 22158519, 1949679494, 2560⟩,
    ⟨66, 499, 3, 2022950, 2022953, 650210, 650214, 22338307, 1915943130, 2263⟩,
    ⟨66, 503, 3, 2030934, 2030937, 641588, 641592, 22427661, 1899494877, 2127⟩,
    ⟨66, 509, 3, 2042792, 2042795, 628781, 628785, 22561028, 1875323161, 1936⟩,
    ⟨66, 512, 3, 2048668, 2048671, 622435, 622439, 22627416, 1863460042, 1847⟩,
    ⟨66, 521, 3, 2066094, 2066097, 603615, 603619, 22825424, 1828717676, 1600⟩,
    ⟨66, 523, 3, 2069925, 2069928, 599477, 599481, 22869193, 1821166075, 1550⟩,
    ⟨66, 529, 3, 2081332, 2081335, 587158, 587162, 23000000, 1798868754, 1406⟩,
    ⟨66, 541, 3, 2103763, 2103766, 562932, 562936, 23259406, 1755813001, 1154⟩,
    ⟨66, 547, 3, 2114793, 2114796, 551020, 551024, 23388031, 1735021833, 1044⟩,
    ⟨66, 557, 3, 2132909, 2132912, 531455, 531459, 23600847, 1701406049, 880⟩,
    ⟨66, 563, 3, 2143623, 2143626, 519883, 519888, 23727621, 1681830859, 794⟩,
    ⟨66, 569, 3, 2154224, 2154227, 508434, 508439, 23853720, 1662685385, 714⟩,
    ⟨66, 571, 3, 2157733, 2157736, 504645, 504649, 23895606, 1656397391, 690⟩]

/-- The principal sum at 66 on (443, 571] is at most the rational sum of
the checked logarithm and weight products. Only the left interval includes a shared endpoint. -/
public theorem uniform_segment66_5 :
    principalSegment 66 443 571 ≤ ((27601268525503 / 10000000000000000 : ℚ) : ℝ) := by
  exact
    principal_segment_of_keys (by decide) (by decide) rows (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel)

end PseudoPrime.PrimeTestBounds.MillerRabin
