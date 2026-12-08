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
import PseudoPrime.PrimeTestBounds.MillerRabin.UniformCell46
import PseudoPrime.PrimeTestBounds.MillerRabin.UniformCell52

/-! # All five factor classes through logarithm 18.21 -/

namespace PseudoPrime.PrimeTestBounds.MillerRabin

/-- Under GRH, odd composites with logarithm between 8 and 18.21 have a
rejecting prime bounded by 0.16 times the squared logarithm.
Restrict the four nonuniform factor bounds to the uniform prefix. -/
public theorem bound_eight_to_1821 : BoundOn (fun _ ↦ True) (4 / 25) 8 (1821 / 100) := by
  exact
    BoundOn.all_types (semi_bound_eight_to_1953.restrict le_rfl (by norm_num only))
      (square_bound_eight_to_twenty.restrict le_rfl (by norm_num only))
      (four_bound_eight_to_twenty.restrict le_rfl (by norm_num only))
      (three_nonuniform_8_to20.restrict le_rfl (by norm_num only))
      ((uniform_bound_8_to_16395.join uniform_bound_16395_to_1715 le_rfl).join
        uniform_bound_1715_to_1821 le_rfl)

end PseudoPrime.PrimeTestBounds.MillerRabin
