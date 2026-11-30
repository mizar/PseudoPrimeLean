/-
Copyright (c) 2026 Mizar. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mizar
-/

module

import PseudoPrime.Analysis.LogTaylorBounds
import PseudoPrime.AnalyticNumberTheory.Arithmetic.TruncatedEulerCertificates3
public import PseudoPrime.PrimeTestBounds.MillerRabin.SquareRadiusFinalInputs

/-! # Square-recovery radius box from 279 to 279.2 -/

namespace PseudoPrime.PrimeTestBounds.MillerRabin

/-- The certified logarithm and powers for the radius interval [279, 279.2]. -/
private theorem radius_box :
    SquareRadiusBox (279) (1396 / 5) (45055427 / 4000000) (5217891 / 1000000000000)
      (363947829 / 250000000000) (87155947 / 1000000000000) := by
  constructor
  · have h :=
      (Analysis.rationalLogIntervalCheck_sound (N := 1948816 / 25) (j := 16) (n := 32) (lo := 0)
          (hi := 45055427 / 4000000) (by decide +kernel)).2
    norm_num only [Rat.cast_div, Rat.cast_ofNat] at h ⊢
    exact h
  · have h :=
      (AnalyticNumberTheory.Arithmetic.rationalPowerIntervalCheck_sound (b := 77841) (p := 27) (d :=
          25) (lo := 0) (hi := 5217891 / 1000000000000) (by decide +kernel)).2
    norm_num only [Rat.cast_div, Rat.cast_ofNat] at h ⊢
    exact h
  · have h :=
      (AnalyticNumberTheory.Arithmetic.rationalPowerIntervalCheck_sound (b := 77841) (p := 29) (d :=
          50) (lo := 0) (hi := 363947829 / 250000000000) (by decide +kernel)).2
    norm_num only [Rat.cast_div, Rat.cast_ofNat] at h ⊢
    exact h
  · have h :=
      (AnalyticNumberTheory.Arithmetic.rationalPowerIntervalCheck_sound (b := 77841) (p := 83) (d :=
          100) (lo := 0) (hi := 87155947 / 1000000000000) (by decide +kernel)).2
    norm_num only [Rat.cast_div, Rat.cast_ofNat] at h ⊢
    exact h

/-- The checked budget in this radius box for the conductor slope of coefficient 0.2499. -/
public theorem square_final_2499_cell3 :
    UniformRadiusBound (50000000 / 24994999) (279) (1396 / 5) := by
  apply radius_box.bound_final (by norm_num only) (by norm_num only) (by norm_num only)
  norm_num only [squareCellBudgetWithCredit, squareCellBudget, quarterMomentPolynomial,
    quarterEulerClosedUpper, quarterMomentClosedUpper, Analysis.logPowerTailPoly]

/-- The checked budget in this radius box for the conductor slope of coefficient 0.24995. -/
public theorem square_final_24995_cell3 :
    UniformRadiusBound (100000000 / 49994999) (279) (1396 / 5) := by
  apply radius_box.bound_final (by norm_num only) (by norm_num only) (by norm_num only)
  norm_num only [squareCellBudgetWithCredit, squareCellBudget, quarterMomentPolynomial,
    quarterEulerClosedUpper, quarterMomentClosedUpper, Analysis.logPowerTailPoly]

end PseudoPrime.PrimeTestBounds.MillerRabin
