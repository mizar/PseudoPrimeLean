/-
Copyright (c) 2026 Mizar. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mizar
-/

module

public import PseudoPrime.PrimeTestBounds.MillerRabin.CoefficientFactorDispatch
import PseudoPrime.PrimeTestBounds.MillerRabin.SemiPrefix1953
import PseudoPrime.PrimeTestBounds.MillerRabin.SquarePrefixTwenty
import PseudoPrime.PrimeTestBounds.MillerRabin.FourLowCoefficient
import PseudoPrime.PrimeTestBounds.MillerRabin.ThreeLowCoefficient
import PseudoPrime.PrimeTestBounds.MillerRabin.UniformCell40

/-! # All five factor classes through logarithm 16.395 -/

namespace PseudoPrime.PrimeTestBounds.MillerRabin

/-- Under GRH, odd composites with logarithm between 8 and 16.395 have a
rejecting prime bounded by 0.16 times the squared logarithm.
Restrict the four nonuniform factor bounds to the uniform prefix. -/
public theorem bound_eight_to_16395 : BoundOn (fun _ ↦ True) (4 / 25) 8 (3279 / 200) := by
  exact
    BoundOn.all_types (semi_bound_eight_to_1953.restrict le_rfl (by norm_num only))
      (square_bound_eight_to_twenty.restrict le_rfl (by norm_num only))
      (four_bound_eight_to_twenty.restrict le_rfl (by norm_num only))
      (three_nonuniform_8_to20.restrict le_rfl (by norm_num only)) uniform_bound_8_to_16395

end PseudoPrime.PrimeTestBounds.MillerRabin
