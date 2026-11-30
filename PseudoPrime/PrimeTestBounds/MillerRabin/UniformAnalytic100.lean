/-
Copyright (c) 2026 Mizar. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mizar
-/

module

import PseudoPrime.PrimeTestBounds.MillerRabin.NuPsiSupply2657
public import PseudoPrime.PrimeTestBounds.MillerRabin.UniformGapScalar
public import PseudoPrime.PrimeTestBounds.MillerRabin.UniformRadiusBound

/-! # The uniform analytic extension from log 90 to log 100 -/

namespace PseudoPrime.PrimeTestBounds.MillerRabin

/-- The rational checks give a lower bound on the base gap at the left radius. -/
private theorem left_gap :
    (130743741 / 100000000 : ℝ) ≤
      uniformAnalyticGap (81 / 100) (213200716355611 / 100000000000000)
        (2110687091920543 / 50000000000000) := by
  have h :=
    uniform_gap_at_le (η := 81 / 100) (τ := 213200716355611 / 100000000000000) (g :=
      130743741 / 100000000) (r := 2110687091920543 / 50000000000000) (j := 11) (l :=
      374274581 / 50000000) (P := 3854159623 / 12500000000000) (S := 325396998657 / 25000000000000)
      (T := 200330285173 / 100000000000000) (by norm_num only)
      (by norm_num only [Rat.cast_div, Rat.cast_ofNat])
      (by norm_num only [Rat.cast_div, Rat.cast_ofNat]) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel)
      (by
        norm_num only [uniformGapEndpoint, Rat.cast_div, Rat.cast_ofNat, quarterMomentPolynomial,
          Analysis.logPowerTailPoly])
  simpa only [Rat.cast_div, Rat.cast_ofNat] using h

/-- The rational checks give a lower bound on the base gap at the right radius. -/
private theorem right_gap :
    (119989027 / 100000000 : ℝ) ≤
      uniformAnalyticGap (81 / 100) (213200716355611 / 100000000000000)
        (469041575982343 / 10000000000000) := by
  have h :=
    uniform_gap_at_le (η := 81 / 100) (τ := 213200716355611 / 100000000000000) (g :=
      119989027 / 100000000) (r := 469041575982343 / 10000000000000) (j := 11) (l :=
      153924253 / 20000000) (P := 24557463359 / 100000000000000) (S :=
      1151847131557 / 100000000000000) (T := 42046435437 / 25000000000000) (by norm_num only)
      (by norm_num only [Rat.cast_div, Rat.cast_ofNat])
      (by norm_num only [Rat.cast_div, Rat.cast_ofNat]) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel)
      (by
        norm_num only [uniformGapEndpoint, Rat.cast_div, Rat.cast_ofNat, quarterMomentPolynomial,
          Analysis.logPowerTailPoly])
  simpa only [Rat.cast_div, Rat.cast_ofNat] using h

/-- The positive gap extends the uniform Korselt bound through log 100.
The Chebyshev estimate covers the squared radii, and concavity covers the whole band. -/
public theorem uniform_bound_90_to_100 : BoundOn UniformKorseltTriple (11 / 50) 90 100 := by
  have cell :
    UniformRadiusBound (213200716355611 / 100000000000000) (2110687091920543 / 50000000000000)
      (469041575982343 / 10000000000000) := by
    apply
      UniformRadiusBound.of_gap (η := 81 / 100) (by norm_num only) (by norm_num only)
        (by norm_num only)
    · intro x hx
      exact
        psi81_before2657
          ((by norm_num only : (17 : ℝ) ≤ (2110687091920543 / 50000000000000) ^ 2).trans hx.1)
          (hx.2.trans_lt (by norm_num only))
    · intro x hx
      have h :=
        uniform_gap_ge_on (g := (119989027 / 100000000 : ℝ)) (by norm_num only) (by norm_num only)
          (by norm_num only) (by norm_num only)
          ((by norm_num only : (119989027 / 100000000 : ℝ) ≤ 130743741 / 100000000).trans left_gap)
          right_gap hx
      exact (by norm_num only : (0 : ℝ) < 119989027 / 100000000).trans_le h
  exact
    cell.to_bound (by norm_num only [Rat.cast_div, Rat.cast_ofNat])
      (by norm_num only [Rat.cast_ofNat]) (by norm_num only) (by norm_num only) (by norm_num only)
      (by norm_num only [Rat.cast_div, Rat.cast_ofNat])
      (by norm_num only [Rat.cast_div, Rat.cast_ofNat])
      (by norm_num only [Rat.cast_div, Rat.cast_ofNat])

end PseudoPrime.PrimeTestBounds.MillerRabin
