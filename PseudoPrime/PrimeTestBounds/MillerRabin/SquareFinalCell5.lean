/-
Copyright (c) 2026 Mizar. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mizar
-/

module

import PseudoPrime.Analysis.LogTaylorBounds
import PseudoPrime.AnalyticNumberTheory.Arithmetic.TruncatedEulerCertificates3
public import PseudoPrime.PrimeTestBounds.MillerRabin.SquareRadiusFinalInputs

/-! # Square-recovery radius box from 279.3 to 279.7 -/

namespace PseudoPrime.PrimeTestBounds.MillerRabin

/-- The certified logarithm and powers for the radius interval [279.3, 279.7]. -/
private theorem radius_box :
    SquareRadiusBox (2793 / 10) (2797 / 10) (1126743521 / 100000000) (162681 / 31250000000)
      (363494399 / 250000000000) (435003 / 5000000000) := by
  constructor
  · have h :=
      (Analysis.rationalLogIntervalCheck_sound (N := 7823209 / 100) (j := 16) (n := 32) (lo := 0)
          (hi := 1126743521 / 100000000) (by decide +kernel)).2
    norm_num only [Rat.cast_div, Rat.cast_ofNat] at h ⊢
    exact h
  · have h :=
      (AnalyticNumberTheory.Arithmetic.rationalPowerIntervalCheck_sound (b := 7800849 / 100) (p :=
          27) (d := 25) (lo := 0) (hi := 162681 / 31250000000) (by decide +kernel)).2
    norm_num only [Rat.cast_div, Rat.cast_ofNat] at h ⊢
    exact h
  · have h :=
      (AnalyticNumberTheory.Arithmetic.rationalPowerIntervalCheck_sound (b := 7800849 / 100) (p :=
          29) (d := 50) (lo := 0) (hi := 363494399 / 250000000000) (by decide +kernel)).2
    norm_num only [Rat.cast_div, Rat.cast_ofNat] at h ⊢
    exact h
  · have h :=
      (AnalyticNumberTheory.Arithmetic.rationalPowerIntervalCheck_sound (b := 7800849 / 100) (p :=
          83) (d := 100) (lo := 0) (hi := 435003 / 5000000000) (by decide +kernel)).2
    norm_num only [Rat.cast_div, Rat.cast_ofNat] at h ⊢
    exact h

/-- The checked budget in this radius box for the conductor slope of coefficient 0.24995. -/
public theorem square_final_24995_cell5 :
    UniformRadiusBound (100000000 / 49994999) (2793 / 10) (2797 / 10) := by
  apply radius_box.bound_final (by norm_num only) (by norm_num only) (by norm_num only)
  norm_num only [squareCellBudgetWithCredit, squareCellBudget, quarterMomentPolynomial,
    quarterEulerClosedUpper, quarterMomentClosedUpper, Analysis.logPowerTailPoly]

end PseudoPrime.PrimeTestBounds.MillerRabin
