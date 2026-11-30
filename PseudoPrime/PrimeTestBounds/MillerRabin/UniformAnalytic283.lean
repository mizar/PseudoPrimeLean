/-
Copyright (c) 2026 Mizar. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mizar
-/

module

import PseudoPrime.PrimeTestBounds.MillerRabin.UniformCredit235Ext
import PseudoPrime.PrimeTestBounds.MillerRabin.UniformGapScalar
import PseudoPrime.PrimeTestBounds.MillerRabin.UniformPsiSupply21539
public import PseudoPrime.PrimeTestBounds.MillerRabin.UniformRadiusBound

/-! # A four-fifths Chebyshev cell for coefficient 0.235 -/

namespace PseudoPrime.PrimeTestBounds.MillerRabin

/-- Certified base gap at the left endpoint of the four-fifths cell. -/
private theorem left_gap :
    (-1371613 / 10000000 : ℝ) ≤
      uniformAnalyticGap (4 / 5) (206284249251759 / 100000000000000)
        (13573503600765721 / 100000000000000) := by
  have h :=
    uniform_gap_at_le (η := 4 / 5) (τ := 206284249251759 / 100000000000000) (g :=
      -1371613 / 10000000) (r := 13573503600765721 / 100000000000000) (j := 14) (l :=
      196428189 / 20000000) (P := 494783669 / 20000000000000) (S := 20987337227 / 6250000000000)
      (T := 28822479721 / 100000000000000) (by norm_num only)
      (by norm_num only [Rat.cast_div, Rat.cast_ofNat])
      (by norm_num only [Rat.cast_div, Rat.cast_ofNat]) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel)
      (by
        norm_num only [uniformGapEndpoint, Rat.cast_div, Rat.cast_ofNat, quarterMomentPolynomial,
          Analysis.logPowerTailPoly])
  simpa only [Rat.cast_div, Rat.cast_ofNat] using h

/-- Certified base gap at the right endpoint of the four-fifths cell. -/
private theorem right_gap :
    (-19931457 / 100000000 : ℝ) ≤
      uniformAnalyticGap (4 / 5) (206284249251759 / 100000000000000)
        (3429733499122053 / 25000000000000) := by
  have h :=
    uniform_gap_at_le (η := 4 / 5) (τ := 206284249251759 / 100000000000000) (g :=
      -19931457 / 100000000) (r := 3429733499122053 / 25000000000000) (j := 14) (l :=
      246068101 / 25000000) (P := 151101239 / 6250000000000) (S := 331671667847 / 100000000000000)
      (T := 14158530989 / 50000000000000) (by norm_num only)
      (by norm_num only [Rat.cast_div, Rat.cast_ofNat])
      (by norm_num only [Rat.cast_div, Rat.cast_ofNat]) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel)
      (by
        norm_num only [uniformGapEndpoint, Rat.cast_div, Rat.cast_ofNat, quarterMomentPolynomial,
          Analysis.logPowerTailPoly])
  simpa only [Rat.cast_div, Rat.cast_ofNat] using h

/-- The four-fifths Chebyshev estimate and the Gamma and reflected
contributions give the uniform bound from log 280 to log 283. -/
public theorem uniform_bound_280_to_283 : BoundOn UniformKorseltTriple (47 / 200) 280 283 := by
  have cell :
    UniformRadiusBound (206284249251759 / 100000000000000) (13573503600765721 / 100000000000000)
      (3429733499122053 / 25000000000000) := by
    apply
      UniformRadiusBound.of_credit (η := 4 / 5) (C := 321459 / 1562500) (by norm_num only)
        (by norm_num only) (by norm_num only)
    · intro x hx
      exact
        psi80_before21539
          ((by norm_num only : (3500 : ℝ) ≤ (13573503600765721 / 100000000000000) ^ 2).trans hx.1)
          (hx.2.trans_lt (by norm_num only))
    · exact fun _ hr ↦ uniform_credit_235_ext hr
    · intro x hx
      have h :=
        uniform_gap_ge_on (g := (-19931457 / 100000000 : ℝ)) (by norm_num only) (by norm_num only)
          (by norm_num only) (by norm_num only)
          ((by norm_num only : (-19931457 / 100000000 : ℝ) ≤ -1371613 / 10000000).trans left_gap)
          right_gap hx
      linarith only [h]
  exact
    cell.to_bound (by norm_num only [Rat.cast_div, Rat.cast_ofNat])
      (by norm_num only [Rat.cast_ofNat]) (by norm_num only) (by norm_num only) (by norm_num only)
      (by norm_num only [Rat.cast_div, Rat.cast_ofNat])
      (by norm_num only [Rat.cast_div, Rat.cast_ofNat])
      (by norm_num only [Rat.cast_div, Rat.cast_ofNat])

end PseudoPrime.PrimeTestBounds.MillerRabin
