/-
Copyright (c) 2026 Mizar. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mizar
-/

module

public import PseudoPrime.PrimeTestBounds.MillerRabin.UniformPrincipalUpperRows
import all PseudoPrime.PrimeTestBounds.MillerRabin.UniformPrincipalUpperRows

/-! # Principal upper bound at 52 on (443, 571] -/

namespace PseudoPrime.PrimeTestBounds.MillerRabin

/-- Logarithm, coordinate, root and exponential inputs for the local weight check. -/
private def rows : List (UpperRow 1000000 100000000) :=
  [⟨52, 449, 3, 2155778, 2155781, 506756, 506760, 21189620, 1659897739, 792⟩,
    ⟨52, 457, 3, 2173438, 2173441, 487683, 487687, 21377558, 1628538516, 661⟩,
    ⟨52, 461, 3, 2182153, 2182156, 478271, 478275, 21470910, 1613282618, 603⟩,
    ⟨52, 463, 3, 2186482, 2186485, 473596, 473600, 21517434, 1605758125, 575⟩,
    ⟨52, 467, 3, 2195084, 2195087, 464306, 464310, 21610182, 1590909709, 524⟩,
    ⟨52, 479, 3, 2220455, 2220458, 436905, 436909, 21886068, 1547909014, 392⟩,
    ⟨52, 487, 3, 2237019, 2237022, 419016, 419020, 22068076, 1520464679, 321⟩,
    ⟨52, 491, 3, 2245199, 2245202, 410181, 410186, 22158519, 1507090539, 290⟩,
    ⟨52, 499, 3, 2261361, 2261364, 392726, 392731, 22338307, 1481012531, 236⟩,
    ⟨52, 503, 3, 2269345, 2269348, 384104, 384108, 22427661, 1468298132, 212⟩,
    ⟨52, 509, 3, 2281203, 2281206, 371297, 371301, 22561028, 1449613541, 180⟩,
    ⟨52, 512, 3, 2287079, 2287082, 364951, 364955, 22627416, 1440443421, 166⟩,
    ⟨52, 521, 3, 2304505, 2304508, 346131, 346135, 22825424, 1413587780, 129⟩,
    ⟨52, 523, 3, 2308336, 2308339, 341993, 341998, 22869193, 1407750440, 122⟩,
    ⟨52, 529, 3, 2319743, 2319746, 329674, 329678, 23000000, 1390514742, 102⟩,
    ⟨52, 541, 3, 2342174, 2342177, 305448, 305453, 23259406, 1357232903, 71⟩,
    ⟨52, 547, 3, 2353204, 2353207, 293536, 293540, 23388031, 1341161457, 58⟩,
    ⟨52, 557, 3, 2371320, 2371323, 273971, 273975, 23600847, 1315176657, 42⟩,
    ⟨52, 563, 3, 2382034, 2382037, 262400, 262404, 23727621, 1300046453, 34⟩,
    ⟨52, 569, 3, 2392635, 2392638, 250950, 250955, 23853720, 1285245817, 28⟩,
    ⟨52, 571, 3, 2396144, 2396147, 247161, 247165, 23895606, 1280385235, 26⟩]

/-- The principal sum at 52 on (443, 571] is at most the rational sum of
the checked logarithm and weight products. Only the left interval includes a shared endpoint. -/
public theorem uniform_segment52_5 :
    principalSegment 52 443 571 ≤ ((1033892183077 / 3125000000000000 : ℚ) : ℝ) := by
  exact
    principal_segment_of_keys (by decide) (by decide) rows (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel)

end PseudoPrime.PrimeTestBounds.MillerRabin
