/-
Copyright (c) 2026 Mizar. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mizar
-/

module

import PseudoPrime.Analysis.LogTaylorBounds
import PseudoPrime.AnalyticNumberTheory.Arithmetic.TruncatedEulerCertificates3
public import PseudoPrime.PrimeTestBounds.MillerRabin.SquareRadiusFinalInputs

/-! # Square-recovery radius box from 279.7 to 280 -/

namespace PseudoPrime.PrimeTestBounds.MillerRabin

/-- The certified logarithm and powers for the radius interval [279.7, 280]. -/
private theorem radius_box :
    SquareRadiusBox (2797 / 10) (280) (563478961 / 50000000) (207589 / 40000000000)
      (18144573 / 12500000000) (86794161 / 1000000000000) := by
  constructor
  · have h :=
      (Analysis.rationalLogIntervalCheck_sound (N := 78400) (j := 16) (n := 32) (lo := 0) (hi :=
          563478961 / 50000000) (by decide +kernel)).2
    norm_num only [Rat.cast_div, Rat.cast_ofNat] at h ⊢
    exact h
  · have h :=
      (AnalyticNumberTheory.Arithmetic.rationalPowerIntervalCheck_sound (b := 7823209 / 100) (p :=
          27) (d := 25) (lo := 0) (hi := 207589 / 40000000000) (by decide +kernel)).2
    norm_num only [Rat.cast_div, Rat.cast_ofNat] at h ⊢
    exact h
  · have h :=
      (AnalyticNumberTheory.Arithmetic.rationalPowerIntervalCheck_sound (b := 7823209 / 100) (p :=
          29) (d := 50) (lo := 0) (hi := 18144573 / 12500000000) (by decide +kernel)).2
    norm_num only [Rat.cast_div, Rat.cast_ofNat] at h ⊢
    exact h
  · have h :=
      (AnalyticNumberTheory.Arithmetic.rationalPowerIntervalCheck_sound (b := 7823209 / 100) (p :=
          83) (d := 100) (lo := 0) (hi := 86794161 / 1000000000000) (by decide +kernel)).2
    norm_num only [Rat.cast_div, Rat.cast_ofNat] at h ⊢
    exact h

/-- The checked budget in this radius box for the conductor slope of coefficient 0.24995. -/
public theorem square_final_24995_cell6 :
    UniformRadiusBound (100000000 / 49994999) (2797 / 10) (280) := by
  apply radius_box.bound_final (by norm_num only) (by norm_num only) (by norm_num only)
  norm_num only [squareCellBudgetWithCredit, squareCellBudget, quarterMomentPolynomial,
    quarterEulerClosedUpper, quarterMomentClosedUpper, Analysis.logPowerTailPoly]

end PseudoPrime.PrimeTestBounds.MillerRabin
