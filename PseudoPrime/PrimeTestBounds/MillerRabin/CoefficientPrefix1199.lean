/-
Copyright (c) 2026 Mizar. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mizar
-/

module

public import PseudoPrime.PrimeTestBounds.MillerRabin.CoefficientFactorDispatch
import PseudoPrime.PrimeTestBounds.MillerRabin.SemiPrefix1199
import PseudoPrime.PrimeTestBounds.MillerRabin.SemiPrefix1392
import PseudoPrime.PrimeTestBounds.MillerRabin.SemiPrefix1640
import PseudoPrime.PrimeTestBounds.MillerRabin.SquarePrefixTwenty
import PseudoPrime.PrimeTestBounds.MillerRabin.FourLowCoefficient
import PseudoPrime.PrimeTestBounds.MillerRabin.ThreeLowCoefficient
import PseudoPrime.PrimeTestBounds.MillerRabin.UniformLowCoefficient

/-! # The first common interval at coefficient four twenty-fifths -/

namespace PseudoPrime.PrimeTestBounds.MillerRabin

/-- For an odd composite with logarithm in [8, 11.99], a prime Miller–Rabin
rejecting base is at most four twenty-fifths times the squared logarithm.
The five factor bounds are restricted to their common interval. -/
public theorem bound_eight_to_1199 : BoundOn (fun _ ↦ True) (4 / 25) 8 (1199 / 100) := by
  exact
    BoundOn.all_types semi_bound_eight_to_1199
      (square_bound_eight_to_twenty.restrict le_rfl (by norm_num only))
      (four_bound_eight_to_twenty.restrict le_rfl (by norm_num only))
      (three_nonuniform_8_to20.restrict le_rfl (by norm_num only))
      (uniform_bound_8_to_1524.restrict le_rfl (by norm_num only))

/-- For an odd composite with logarithm in [8, 13.92], the four-cell semiprime
prefix and the other four factor bounds give a rejecting prime at coefficient 0.16. -/
public theorem bound_eight_to_1392 : BoundOn (fun _ ↦ True) (4 / 25) 8 (348 / 25) := by
  exact
    BoundOn.all_types semi_bound_eight_to_1392
      (square_bound_eight_to_twenty.restrict le_rfl (by norm_num only))
      (four_bound_eight_to_twenty.restrict le_rfl (by norm_num only))
      (three_nonuniform_8_to20.restrict le_rfl (by norm_num only))
      (uniform_bound_8_to_1524.restrict le_rfl (by norm_num only))

/-- For an odd composite with logarithm in [8, 15.24], the seven-cell semiprime
prefix and the other four factor bounds give a rejecting prime at coefficient 0.16. -/
public theorem bound_eight_to_1524 : BoundOn (fun _ ↦ True) (4 / 25) 8 (381 / 25) := by
  exact
    BoundOn.all_types (semi_bound_eight_to_1640.restrict le_rfl (by norm_num only))
      (square_bound_eight_to_twenty.restrict le_rfl (by norm_num only))
      (four_bound_eight_to_twenty.restrict le_rfl (by norm_num only))
      (three_nonuniform_8_to20.restrict le_rfl (by norm_num only)) uniform_bound_8_to_1524

end PseudoPrime.PrimeTestBounds.MillerRabin
