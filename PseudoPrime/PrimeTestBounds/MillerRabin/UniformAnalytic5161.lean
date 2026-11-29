/-
Copyright (c) 2026 Mizar. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mizar
-/

module

import PseudoPrime.AnalyticNumberTheory.Cert.Chebyshev.Joint.Psi70Window
import PseudoPrime.PrimeTestBounds.MillerRabin.UniformCredit249Ext
import PseudoPrime.PrimeTestBounds.MillerRabin.UniformGapScalar
public import PseudoPrime.PrimeTestBounds.MillerRabin.UniformRadiusBound

/-! # A seven-tenths Chebyshev cell for coefficient 0.249 -/

namespace PseudoPrime.PrimeTestBounds.MillerRabin

/-- Certified base gap at the left endpoint of the seven-tenths cell. -/
private theorem left_gap :
    (-85719 / 1250000 : ℝ) ≤
      uniformAnalyticGap (7 / 10) (200401204014051 / 100000000000000)
        (25598648597142779 / 100000000000000) := by
  have h :=
    uniform_gap_at_le (η := 7 / 10) (τ := 200401204014051 / 100000000000000) (g := -85719 / 1250000)
      (r := 25598648597142779 / 100000000000000) (j := 16) (l := 277256233 / 25000000) (P :=
      314210867 / 50000000000000) (S := 16086747131 / 10000000000000) (T :=
      2010896469 / 20000000000000) (by norm_num only)
      (by norm_num only [Rat.cast_div, Rat.cast_ofNat])
      (by norm_num only [Rat.cast_div, Rat.cast_ofNat]) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel)
      (by
        norm_num only [uniformGapEndpoint, Rat.cast_div, Rat.cast_ofNat, quarterMomentPolynomial,
          Analysis.logPowerTailPoly])
  simpa only [Rat.cast_div, Rat.cast_ofNat] using h

/-- Certified base gap at the right endpoint of the seven-tenths cell. -/
private theorem right_gap :
    (-11206841 / 100000000 : ℝ) ≤
      uniformAnalyticGap (7 / 10) (200401204014051 / 100000000000000)
        (12876669143260613 / 50000000000000) := by
  have h :=
    uniform_gap_at_le (η := 7 / 10) (τ := 200401204014051 / 100000000000000) (g :=
      -11206841 / 100000000) (r := 12876669143260613 / 50000000000000) (j := 17) (l :=
      69389367 / 6250000) (P := 310148421 / 50000000000000) (S := 159747143887 / 100000000000000)
      (T := 49772143 / 500000000000) (by norm_num only)
      (by norm_num only [Rat.cast_div, Rat.cast_ofNat])
      (by norm_num only [Rat.cast_div, Rat.cast_ofNat]) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel)
      (by
        norm_num only [uniformGapEndpoint, Rat.cast_div, Rat.cast_ofNat, quarterMomentPolynomial,
          Analysis.logPowerTailPoly])
  simpa only [Rat.cast_div, Rat.cast_ofNat] using h

/-- The seven-tenths Chebyshev estimate and the Gamma and reflected
contributions give the uniform bound from log 513 to log 516.1. -/
public theorem uniform_bound_513_to_5161 :
    BoundOn UniformKorseltTriple (249 / 1000) 513 (5161 / 10) := by
  have cell :
    UniformRadiusBound (200401204014051 / 100000000000000) (25598648597142779 / 100000000000000)
      (12876669143260613 / 50000000000000) := by
    apply
      UniformRadiusBound.of_credit (η := 7 / 10) (C := 11331064 / 100000000) (by norm_num only)
        (by norm_num only) (by norm_num only)
    · intro x hx
      exact
        AnalyticNumberTheory.Cert.Chebyshev.Joint.psi70_window
          ((by norm_num only : (51539 : ℝ) ≤ (25598648597142779 / 100000000000000) ^ 2).trans hx.1)
          (hx.2.trans_lt (by norm_num only))
    · exact fun _ hr ↦ uniform_credit_249_ext hr
    · intro x hx
      have h :=
        uniform_gap_ge_on (g := (-11206841 / 100000000 : ℝ)) (by norm_num only) (by norm_num only)
          (by norm_num only) (by norm_num only)
          ((by norm_num only : (-11206841 / 100000000 : ℝ) ≤ -85719 / 1250000).trans left_gap)
          right_gap hx
      linarith only [h]
  exact
    cell.to_bound (by norm_num only [Rat.cast_div, Rat.cast_ofNat])
      (by norm_num only [Rat.cast_ofNat]) (by norm_num only) (by norm_num only) (by norm_num only)
      (by norm_num only [Rat.cast_div, Rat.cast_ofNat])
      (by norm_num only [Rat.cast_div, Rat.cast_ofNat])
      (by norm_num only [Rat.cast_div, Rat.cast_ofNat])

end PseudoPrime.PrimeTestBounds.MillerRabin
