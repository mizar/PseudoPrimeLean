/-
Copyright (c) 2026 Mizar. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mizar
-/

module

import PseudoPrime.PrimeTestBounds.MillerRabin.UniformCredit245Ext
import PseudoPrime.PrimeTestBounds.MillerRabin.UniformGapScalar
import PseudoPrime.PrimeTestBounds.MillerRabin.UniformPsiSupply46539
public import PseudoPrime.PrimeTestBounds.MillerRabin.UniformRadiusBound

/-! # A four-fifths Chebyshev cell for coefficient 0.245 -/

namespace PseudoPrime.PrimeTestBounds.MillerRabin

/-- Certified base gap at the left endpoint of the four-fifths cell. -/
private theorem left_gap :
    (-520611 / 4000000 : ℝ) ≤
      uniformAnalyticGap (4 / 5) (202030508910443 / 100000000000000)
        (2617178973866709 / 12500000000000) := by
  have h :=
    uniform_gap_at_le (η := 4 / 5) (τ := 202030508910443 / 100000000000000) (g := -520611 / 4000000)
      (r := 2617178973866709 / 12500000000000) (j := 16) (l := 106882473 / 10000000) (P :=
      38803011 / 4000000000000) (S := 50777212233 / 25000000000000) (T :=
      3509192147 / 25000000000000) (by norm_num only)
      (by norm_num only [Rat.cast_div, Rat.cast_ofNat])
      (by norm_num only [Rat.cast_div, Rat.cast_ofNat]) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel)
      (by
        norm_num only [uniformGapEndpoint, Rat.cast_div, Rat.cast_ofNat, quarterMomentPolynomial,
          Analysis.logPowerTailPoly])
  simpa only [Rat.cast_div, Rat.cast_ofNat] using h

/-- Certified base gap at the right endpoint of the four-fifths cell. -/
private theorem right_gap :
    (-13658519 / 100000000 : ℝ) ≤
      uniformAnalyticGap (4 / 5) (202030508910443 / 100000000000000)
        (1309826923800431 / 6250000000000) := by
  have h :=
    uniform_gap_at_le (η := 4 / 5) (τ := 202030508910443 / 100000000000000) (g :=
      -13658519 / 100000000) (r := 1309826923800431 / 6250000000000) (j := 16) (l :=
      534506883 / 50000000) (P := 968096801 / 100000000000000) (S := 202886280719 / 100000000000000)
      (T := 875922637 / 6250000000000) (by norm_num only)
      (by norm_num only [Rat.cast_div, Rat.cast_ofNat])
      (by norm_num only [Rat.cast_div, Rat.cast_ofNat]) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel)
      (by
        norm_num only [uniformGapEndpoint, Rat.cast_div, Rat.cast_ofNat, quarterMomentPolynomial,
          Analysis.logPowerTailPoly])
  simpa only [Rat.cast_div, Rat.cast_ofNat] using h

/-- The four-fifths Chebyshev estimate and the Gamma and reflected
contributions give the uniform bound from log 423 to log 423.4. -/
public theorem uniform_bound_423_to_4234 :
    BoundOn UniformKorseltTriple (49 / 200) 423 (2117 / 5) := by
  have cell :
    UniformRadiusBound (202030508910443 / 100000000000000) (2617178973866709 / 12500000000000)
      (1309826923800431 / 6250000000000) := by
    apply
      UniformRadiusBound.of_credit (η := 4 / 5) (C := 6901563 / 50000000) (by norm_num only)
        (by norm_num only) (by norm_num only)
    · intro x hx
      exact
        psi80_before46539
          ((by norm_num only : (3500 : ℝ) ≤ (2617178973866709 / 12500000000000) ^ 2).trans hx.1)
          (hx.2.trans_lt (by norm_num only))
    · exact fun _ hr ↦ uniform_credit_245_ext hr
    · intro x hx
      have h :=
        uniform_gap_ge_on (g := (-13658519 / 100000000 : ℝ)) (by norm_num only) (by norm_num only)
          (by norm_num only) (by norm_num only)
          ((by norm_num only : (-13658519 / 100000000 : ℝ) ≤ -520611 / 4000000).trans left_gap)
          right_gap hx
      linarith only [h]
  exact
    cell.to_bound (by norm_num only [Rat.cast_div, Rat.cast_ofNat])
      (by norm_num only [Rat.cast_ofNat]) (by norm_num only) (by norm_num only) (by norm_num only)
      (by norm_num only [Rat.cast_div, Rat.cast_ofNat])
      (by norm_num only [Rat.cast_div, Rat.cast_ofNat])
      (by norm_num only [Rat.cast_div, Rat.cast_ofNat])

end PseudoPrime.PrimeTestBounds.MillerRabin
