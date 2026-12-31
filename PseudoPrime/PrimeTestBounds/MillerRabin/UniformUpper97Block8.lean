/-
Copyright (c) 2026 Mizar. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mizar
-/

module

public import PseudoPrime.PrimeTestBounds.MillerRabin.UniformPrincipalUpperRows
import all PseudoPrime.PrimeTestBounds.MillerRabin.UniformPrincipalUpperRows

/-! # Principal upper bound at 97 on (829, 971] -/

namespace PseudoPrime.PrimeTestBounds.MillerRabin

/-- Logarithm, coordinate, root and exponential inputs for the local weight check. -/
private def rows : List (UpperRow 1000000 100000000) :=
  [⟨97, 839, 3, 2157498, 2157501, 504898, 504903, 28965496, 1656816512, 570⟩,
    ⟨97, 841, 3, 2159879, 2159882, 502327, 502331, 29000000, 1652562309, 557⟩,
    ⟨97, 853, 3, 2174047, 2174050, 487026, 487030, 29206163, 1627468919, 481⟩,
    ⟨97, 857, 3, 2178725, 2178728, 481973, 481977, 29274562, 1619266061, 458⟩,
    ⟨97, 859, 3, 2181056, 2181059, 479456, 479460, 29308701, 1615195493, 447⟩,
    ⟨97, 863, 3, 2185702, 2185705, 474438, 474442, 29376861, 1607110743, 425⟩,
    ⟨97, 877, 3, 2201795, 2201798, 457058, 457062, 29614185, 1579420483, 356⟩,
    ⟨97, 881, 3, 2206345, 2206348, 452144, 452148, 29681644, 1571678250, 338⟩,
    ⟨97, 883, 3, 2208613, 2208616, 449694, 449698, 29715315, 1567832352, 329⟩,
    ⟨97, 887, 3, 2213133, 2213136, 444813, 444817, 29782545, 1560198405, 313⟩,
    ⟨97, 907, 3, 2235430, 2235433, 420732, 420736, 30116440, 1523076034, 240⟩,
    ⟨97, 911, 3, 2239830, 2239833, 415980, 415984, 30182776, 1515855549, 227⟩,
    ⟨97, 919, 3, 2248574, 2248577, 406536, 406541, 30315012, 1501607193, 204⟩,
    ⟨97, 929, 3, 2259396, 2259399, 394849, 394853, 30479501, 1484160061, 177⟩,
    ⟨97, 937, 3, 2267971, 2267974, 385588, 385592, 30610455, 1470478705, 158⟩,
    ⟨97, 941, 3, 2272231, 2272234, 380987, 380991, 30675723, 1463728574, 149⟩,
    ⟨97, 947, 3, 2278587, 2278590, 374122, 374127, 30773365, 1453714488, 137⟩,
    ⟨97, 953, 3, 2284902, 2284905, 367302, 367306, 30870698, 1443833887, 125⟩,
    ⟨97, 961, 3, 2293262, 2293265, 358273, 358278, 31000000, 1430856188, 111⟩,
    ⟨97, 967, 3, 2299486, 2299489, 351551, 351556, 31096623, 1421270225, 102⟩,
    ⟨97, 971, 3, 2303614, 2303617, 347093, 347097, 31160872, 1414948306, 96⟩]

/-- The principal sum at 97 on (829, 971] is at most the rational sum of
the checked logarithm and weight products. Only the left interval includes a shared endpoint. -/
public theorem uniform_segment97_8 :
    principalSegment 97 829 971 ≤ ((38429195728037 / 100000000000000000 : ℚ) : ℝ) := by
  exact
    principal_segment_of_keys (by decide) (by decide) rows (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel)

end PseudoPrime.PrimeTestBounds.MillerRabin
