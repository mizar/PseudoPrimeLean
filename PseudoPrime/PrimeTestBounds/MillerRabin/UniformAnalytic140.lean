/-
Copyright (c) 2026 Mizar. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mizar
-/

module

import PseudoPrime.PrimeTestBounds.MillerRabin.NuPsiSupply6539
public import PseudoPrime.PrimeTestBounds.MillerRabin.UniformGapScalar
public import PseudoPrime.PrimeTestBounds.MillerRabin.UniformRadiusBound

/-! # The uniform analytic extension from log 130 to log 140 -/

namespace PseudoPrime.PrimeTestBounds.MillerRabin

/-- The rational checks give a lower bound on the base gap at the left radius. -/
private theorem left_gap :
    (31456093 / 25000000 : ℝ) ≤
      uniformAnalyticGap (81 / 100) (52704627669473 / 25000000000000)
        (6166441437328339 / 100000000000000) := by
  have h :=
    uniform_gap_at_le (η := 81 / 100) (τ := 52704627669473 / 25000000000000) (g :=
      31456093 / 25000000) (r := 6166441437328339 / 100000000000000) (j := 12) (l :=
      824341403 / 100000000) (P := 13599571963 / 100000000000000) (S := 1048262051 / 125000000000)
      (T := 13349117573 / 12500000000000) (by norm_num only)
      (by norm_num only [Rat.cast_div, Rat.cast_ofNat])
      (by norm_num only [Rat.cast_div, Rat.cast_ofNat]) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel)
      (by
        norm_num only [uniformGapEndpoint, Rat.cast_div, Rat.cast_ofNat, quarterMomentPolynomial,
          Analysis.logPowerTailPoly])
  simpa only [Rat.cast_div, Rat.cast_ofNat] using h

/-- The rational checks give a lower bound on the base gap at the right radius. -/
private theorem right_gap :
    (27081589 / 25000000 : ℝ) ≤
      uniformAnalyticGap (81 / 100) (52704627669473 / 25000000000000)
        (6640783086353597 / 100000000000000) := by
  have h :=
    uniform_gap_at_le (η := 81 / 100) (τ := 52704627669473 / 25000000000000) (g :=
      27081589 / 25000000) (r := 6640783086353597 / 100000000000000) (j := 12) (l :=
      419581499 / 50000000) (P := 11587942283 / 100000000000000) (S :=
      769530111121 / 100000000000000) (T := 94431300489 / 100000000000000) (by norm_num only)
      (by norm_num only [Rat.cast_div, Rat.cast_ofNat])
      (by norm_num only [Rat.cast_div, Rat.cast_ofNat]) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel)
      (by
        norm_num only [uniformGapEndpoint, Rat.cast_div, Rat.cast_ofNat, quarterMomentPolynomial,
          Analysis.logPowerTailPoly])
  simpa only [Rat.cast_div, Rat.cast_ofNat] using h

/-- The positive gap extends the uniform Korselt bound through log 140.
The Chebyshev estimate covers the squared radii, and concavity covers the whole band. -/
public theorem uniform_bound_130_to_140 : BoundOn UniformKorseltTriple (9 / 40) 130 140 := by
  have cell :
    UniformRadiusBound (52704627669473 / 25000000000000) (6166441437328339 / 100000000000000)
      (6640783086353597 / 100000000000000) := by
    apply
      UniformRadiusBound.of_gap (η := 81 / 100) (by norm_num only) (by norm_num only)
        (by norm_num only)
    · intro x hx
      exact
        psi81_before6539
          ((by norm_num only : (17 : ℝ) ≤ (6166441437328339 / 100000000000000) ^ 2).trans hx.1)
          (hx.2.trans_lt (by norm_num only))
    · intro x hx
      have h :=
        uniform_gap_ge_on (g := (27081589 / 25000000 : ℝ)) (by norm_num only) (by norm_num only)
          (by norm_num only) (by norm_num only)
          ((by norm_num only : (27081589 / 25000000 : ℝ) ≤ 31456093 / 25000000).trans left_gap)
          right_gap hx
      exact (by norm_num only : (0 : ℝ) < 27081589 / 25000000).trans_le h
  exact
    cell.to_bound (by norm_num only [Rat.cast_div, Rat.cast_ofNat])
      (by norm_num only [Rat.cast_ofNat]) (by norm_num only) (by norm_num only) (by norm_num only)
      (by norm_num only [Rat.cast_div, Rat.cast_ofNat])
      (by norm_num only [Rat.cast_div, Rat.cast_ofNat])
      (by norm_num only [Rat.cast_div, Rat.cast_ofNat])

end PseudoPrime.PrimeTestBounds.MillerRabin
