/-
Copyright (c) 2026 Mizar. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mizar
-/

module

public import PseudoPrime.PrimeTestBounds.MillerRabin.UniformPrincipalUpperRows
import all PseudoPrime.PrimeTestBounds.MillerRabin.UniformPrincipalUpperRows

/-! # Principal upper bound at 46 on (331, 443] -/

namespace PseudoPrime.PrimeTestBounds.MillerRabin

/-- Logarithm, coordinate, root and exponential inputs for the local weight check. -/
private def rows : List (UpperRow 1000000 100000000) :=
  [⟨46, 337, 3, 1991440, 1991443, 684241, 684245, 18357559, 1982266720, 3435⟩,
    ⟨46, 343, 3, 2009088, 2009091, 665181, 665185, 18520259, 1944842502, 3014⟩,
    ⟨46, 347, 3, 2020682, 2020685, 652660, 652664, 18627936, 1920642944, 2759⟩,
    ⟨46, 349, 3, 2026429, 2026432, 646453, 646457, 18681541, 1908758437, 2639⟩,
    ⟨46, 353, 3, 2037825, 2037828, 634145, 634149, 18788294, 1885409422, 2413⟩,
    ⟨46, 359, 3, 2054679, 2054682, 615943, 615947, 18947295, 1851401645, 2107⟩,
    ⟨46, 361, 3, 2060235, 2060238, 609942, 609947, 19000000, 1840324652, 2013⟩,
    ⟨46, 367, 3, 2076719, 2076722, 592140, 592144, 19157244, 1807853078, 1752⟩,
    ⟨46, 373, 3, 2092936, 2092939, 574625, 574630, 19313207, 1776464224, 1522⟩,
    ⟨46, 379, 3, 2108893, 2108896, 557392, 557396, 19467922, 1746112690, 1320⟩,
    ⟨46, 383, 3, 2119392, 2119395, 546053, 546057, 19570385, 1726425347, 1198⟩,
    ⟨46, 389, 3, 2134936, 2134939, 529265, 529270, 19723082, 1697684047, 1034⟩,
    ⟨46, 397, 3, 2155293, 2155296, 507280, 507284, 19924858, 1660767754, 847⟩,
    ⟨46, 401, 3, 2165319, 2165322, 496452, 496456, 20024984, 1642881968, 764⟩,
    ⟨46, 409, 3, 2185072, 2185075, 475119, 475123, 20223748, 1608205559, 621⟩,
    ⟨46, 419, 3, 2209228, 2209231, 449030, 449034, 20469489, 1566791655, 475⟩,
    ⟨46, 421, 3, 2213990, 2213993, 443887, 443891, 20518284, 1558754332, 450⟩,
    ⟨46, 431, 3, 2237465, 2237468, 418534, 418538, 20760539, 1519731991, 340⟩,
    ⟨46, 433, 3, 2242095, 2242098, 413534, 413538, 20808652, 1512152295, 321⟩,
    ⟨46, 439, 3, 2255857, 2255860, 398671, 398675, 20952326, 1489843376, 269⟩,
    ⟨46, 443, 3, 2264927, 2264930, 388875, 388879, 21047565, 1475320120, 239⟩]

/-- The principal sum at 46 on (331, 443] is at most the rational sum of
the checked logarithm and weight products. Only the left interval includes a shared endpoint. -/
public theorem uniform_segment46_4 :
    principalSegment 46 331 443 ≤ ((7824405131659 / 5000000000000000 : ℚ) : ℝ) := by
  exact
    principal_segment_of_keys (by decide) (by decide) rows (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel)

end PseudoPrime.PrimeTestBounds.MillerRabin
