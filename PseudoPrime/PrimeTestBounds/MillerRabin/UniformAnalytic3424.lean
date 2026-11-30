/-
Copyright (c) 2026 Mizar. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mizar
-/

module

import PseudoPrime.PrimeTestBounds.MillerRabin.UniformCredit24Ext
import PseudoPrime.PrimeTestBounds.MillerRabin.UniformGapScalar
import PseudoPrime.PrimeTestBounds.MillerRabin.UniformPsiSupply31539
public import PseudoPrime.PrimeTestBounds.MillerRabin.UniformRadiusBound

/-! # A four-fifths Chebyshev cell for coefficient 0.24 -/

namespace PseudoPrime.PrimeTestBounds.MillerRabin

/-- Certified base gap at the left endpoint of the four-fifths cell. -/
private theorem left_gap :
    (-1622721 / 10000000 : ℝ) ≤
      uniformAnalyticGap (4 / 5) (51031036307983 / 25000000000000)
        (8377254920318469 / 50000000000000) := by
  have h :=
    uniform_gap_at_le (η := 4 / 5) (τ := 51031036307983 / 25000000000000) (g := -1622721 / 10000000)
      (r := 8377254920318469 / 50000000000000) (j := 15) (l := 1024250513 / 100000000) (P :=
      784956291 / 50000000000000) (S := 263031157897 / 100000000000000) (T :=
      10160412443 / 50000000000000) (by norm_num only)
      (by norm_num only [Rat.cast_div, Rat.cast_ofNat])
      (by norm_num only [Rat.cast_div, Rat.cast_ofNat]) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel)
      (by
        norm_num only [uniformGapEndpoint, Rat.cast_div, Rat.cast_ofNat, quarterMomentPolynomial,
          Analysis.logPowerTailPoly])
  simpa only [Rat.cast_div, Rat.cast_ofNat] using h

/-- Certified base gap at the right endpoint of the four-fifths cell. -/
private theorem right_gap :
    (-2120967 / 12500000 : ℝ) ≤
      uniformAnalyticGap (4 / 5) (51031036307983 / 25000000000000)
        (4193526439644801 / 25000000000000) := by
  have h :=
    uniform_gap_at_le (η := 4 / 5) (τ := 51031036307983 / 25000000000000) (g := -2120967 / 12500000)
      (r := 4193526439644801 / 25000000000000) (j := 15) (l := 512242147 / 50000000) (P :=
      391488451 / 25000000000000) (S := 32834343391 / 12500000000000) (T :=
      20281432873 / 100000000000000) (by norm_num only)
      (by norm_num only [Rat.cast_div, Rat.cast_ofNat])
      (by norm_num only [Rat.cast_div, Rat.cast_ofNat]) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel)
      (by
        norm_num only [uniformGapEndpoint, Rat.cast_div, Rat.cast_ofNat, quarterMomentPolynomial,
          Analysis.logPowerTailPoly])
  simpa only [Rat.cast_div, Rat.cast_ofNat] using h

/-- The four-fifths Chebyshev estimate and the Gamma and reflected
contributions give the uniform bound from log 342 to log 342.4. -/
public theorem uniform_bound_342_to_3424 :
    BoundOn UniformKorseltTriple (6 / 25) 342 (1712 / 5) := by
  have cell :
    UniformRadiusBound (51031036307983 / 25000000000000) (8377254920318469 / 50000000000000)
      (4193526439644801 / 25000000000000) := by
    apply
      UniformRadiusBound.of_credit (η := 4 / 5) (C := 17048769 / 100000000) (by norm_num only)
        (by norm_num only) (by norm_num only)
    · intro x hx
      exact
        psi80_before31539
          ((by norm_num only : (3500 : ℝ) ≤ (8377254920318469 / 50000000000000) ^ 2).trans hx.1)
          (hx.2.trans_lt (by norm_num only))
    · exact fun _ hr ↦ uniform_credit_24_ext hr
    · intro x hx
      have h :=
        uniform_gap_ge_on (g := (-2120967 / 12500000 : ℝ)) (by norm_num only) (by norm_num only)
          (by norm_num only) (by norm_num only)
          ((by norm_num only : (-2120967 / 12500000 : ℝ) ≤ -1622721 / 10000000).trans left_gap)
          right_gap hx
      linarith only [h]
  exact
    cell.to_bound (by norm_num only [Rat.cast_div, Rat.cast_ofNat])
      (by norm_num only [Rat.cast_ofNat]) (by norm_num only) (by norm_num only) (by norm_num only)
      (by norm_num only [Rat.cast_div, Rat.cast_ofNat])
      (by norm_num only [Rat.cast_div, Rat.cast_ofNat])
      (by norm_num only [Rat.cast_div, Rat.cast_ofNat])

end PseudoPrime.PrimeTestBounds.MillerRabin
