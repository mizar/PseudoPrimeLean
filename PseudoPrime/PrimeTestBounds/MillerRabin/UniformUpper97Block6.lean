/-
Copyright (c) 2026 Mizar. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mizar
-/

module

public import PseudoPrime.PrimeTestBounds.MillerRabin.UniformPrincipalUpperRows
import all PseudoPrime.PrimeTestBounds.MillerRabin.UniformPrincipalUpperRows

/-! # Principal upper bound at 97 on (571, 691] -/

namespace PseudoPrime.PrimeTestBounds.MillerRabin

/-- Logarithm, coordinate, root and exponential inputs for the local weight check. -/
private def rows : List (UpperRow 1000000 100000000) :=
  [⟨97, 577, 3, 1783130, 1783133, 909216, 909220, 24020824, 2482375582, 8684⟩,
    ⟨97, 587, 3, 1800312, 1800315, 890659, 890664, 24228082, 2436734924, 7912⟩,
    ⟨97, 593, 3, 1810482, 1810485, 879676, 879680, 24351591, 2410118695, 7480⟩,
    ⟨97, 599, 3, 1820549, 1820552, 868803, 868808, 24474476, 2384055425, 7070⟩,
    ⟨97, 601, 3, 1823882, 1823885, 865204, 865208, 24515301, 2375490628, 6938⟩,
    ⟨97, 607, 3, 1833816, 1833819, 854475, 854479, 24637369, 2350140228, 6556⟩,
    ⟨97, 613, 3, 1843652, 1843655, 843852, 843856, 24758836, 2325306823, 6194⟩,
    ⟨97, 617, 3, 1850157, 1850160, 836827, 836831, 24839484, 2309028786, 5963⟩,
    ⟨97, 619, 3, 1853393, 1853396, 833332, 833336, 24879710, 2300972816, 5851⟩,
    ⟨97, 625, 3, 1863039, 1863042, 822914, 822918, 25000000, 2277125716, 5525⟩,
    ⟨97, 631, 3, 1872593, 1872596, 812596, 812600, 25119713, 2253751130, 5216⟩,
    ⟨97, 641, 3, 1888317, 1888320, 795614, 795618, 25317977, 2215801074, 4736⟩,
    ⟨97, 643, 3, 1891432, 1891435, 792250, 792254, 25357444, 2208359644, 4645⟩,
    ⟨97, 647, 3, 1897634, 1897637, 785552, 785556, 25436194, 2193617478, 4468⟩,
    ⟨97, 653, 3, 1906865, 1906868, 775582, 775586, 25553864, 2171855774, 4214⟩,
    ⟨97, 659, 3, 1916011, 1916014, 765704, 765709, 25670995, 2150507795, 3974⟩,
    ⟨97, 661, 3, 1919041, 1919044, 762432, 762436, 25709920, 2143482832, 3896⟩,
    ⟨97, 673, 3, 1937033, 1937036, 743001, 743005, 25942243, 2102234860, 3461⟩,
    ⟨97, 677, 3, 1942959, 1942962, 736601, 736605, 26019223, 2088823517, 3326⟩,
    ⟨97, 683, 3, 1951782, 1951785, 727072, 727076, 26134268, 2069013652, 3132⟩,
    ⟨97, 691, 3, 1963427, 1963430, 714495, 714499, 26286878, 2043154622, 2890⟩]

/-- The principal sum at 97 on (571, 691] is at most the rational sum of
the checked logarithm and weight products. Only the left interval includes a shared endpoint. -/
public theorem uniform_segment97_6 :
    principalSegment 97 571 691 ≤ ((694754091731077 / 100000000000000000 : ℚ) : ℝ) := by
  exact
    principal_segment_of_keys (by decide) (by decide) rows (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel)

end PseudoPrime.PrimeTestBounds.MillerRabin
